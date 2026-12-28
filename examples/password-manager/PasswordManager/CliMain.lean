import Cli
import PasswordManager

/-!
# `vault_cli` executable

Command-line client for `vault_server` built on `Cli` v4.37.0, persisting session tokens in an
owner-only (`0600`) local token file across invocations.
-/

open Cli PasswordManager PolyFunServer.Seal PolyFunServer.Http

private def optFlag? {α : Type} [ParseableType α] (p : Parsed) (name : String) :
    Except String (Option α) :=
  match p.flag? name with
  | none => .ok none
  | some f =>
    match f.as? α with
    | some v => .ok (some v)
    | none => .error s!"invalid value for --{name}"

private def flagOr {α : Type} [ParseableType α] (p : Parsed) (name : String) (dflt : α) :
    Except String α :=
  (·.getD dflt) <$> optFlag? p name

private def reqArg {α : Type} [ParseableType α] (p : Parsed) (name : String) : Except String α :=
  match p.positionalArg? name >>= (·.as? α) with
  | some v => .ok v
  | none => .error s!"missing or invalid argument <{name}>"

private def loadClientCfg (p : Parsed) : IO (Except String (VaultClient × System.FilePath)) := do
  let parsed := do
    let port ← flagOr p "port" 8080
    if port == 0 || port > 65535 then
      throw s!"--port must be between 1 and 65535 (got {port})"
    let tokenFile ← flagOr p "token-file" ".vault-session"
    pure (VaultClient.loopback (UInt16.ofNat port), System.FilePath.mk tokenFile)
  pure parsed

private def saveSession (path : System.FilePath) (uid : String) (tok? : Option KeyedToken) :
    IO Bool := do
  let some tok := tok? | return true
  let tag := PolyFunServer.Schema.base64UrlEncode (← IO.getRandomBytes 8)
  let tmpPath : System.FilePath := s!"{path.toString}.tmp.{tag}"
  try
    IO.FS.writeFile tmpPath ""
    IO.setAccessRights tmpPath { user := { read := true, write := true } }
    IO.FS.writeFile tmpPath s!"{uid}\n{tok.toText}\n"
    IO.FS.rename tmpPath path
    pure true
  catch err =>
    try
      if ← tmpPath.pathExists then IO.FS.removeFile tmpPath
    catch _ => pure ()
    IO.eprintln s!"failed to save session file {path}: {err}"
    pure false

private def loadSession (path : System.FilePath) : IO (Except String (String × KeyedToken)) := do
  if !(← path.pathExists) then
    return .error s!"no session file found at {path}; run `login` first"
  try
    match (← IO.FS.readFile path).splitOn "\n" with
    | uid :: tokText :: _ =>
      match KeyedToken.ofTextBounded tokText.trimAscii.toString with
      | .ok tok => pure (.ok (uid.trimAscii.toString, tok))
      | .error e => pure (.error s!"corrupted token in {path}: {reprStr e}")
    | _ => pure (.error s!"invalid session file format at {path}")
  catch err =>
    pure (.error s!"failed to read session file {path}: {err}")

private def withClient (p : Parsed) (f : VaultClient → System.FilePath → IO UInt32) :
    IO UInt32 := do
  match ← loadClientCfg p with
  | .error msg => IO.eprintln s!"vault_cli: {msg}"; return 2
  | .ok (client, tf) => f client tf

private def withSession (p : Parsed)
    (f : VaultClient → System.FilePath → String → KeyedToken → IO UInt32) : IO UInt32 :=
  withClient p fun client tf ↦ do
    match ← loadSession tf with
    | .error msg => IO.eprintln msg; return 1
    | .ok (uid, tok) => f client tf uid tok

private def printEntry (e : VaultEntry) : IO Unit :=
  IO.println s!"#{e.id} [v{e.version}] {e.title} ({e.username}) = {e.ciphertext}"

private def runHealth (p : Parsed) : IO UInt32 :=
  withClient p fun client _ ↦ do
    match ← client.health with
    | .ok txt => IO.println txt.text; return 0
    | .error e => IO.eprintln s!"error: {reprStr e}"; return 1

private def runMfaCode (p : Parsed) : IO UInt32 := do
  let .ok secret := reqArg (α := String) p "secret" | IO.eprintln "missing <secret>"; return 2
  IO.println (deriveMfaCode secret ((← systemSecondsClock) / 30))
  return 0

private def runRegister (p : Parsed) : IO UInt32 :=
  withClient p fun client _ ↦ do
    let parsed := do
      pure (← reqArg (α := String) p "user", ← reqArg p "password", ← reqArg p "mfaSecret")
    let .ok (user, pass, mfaSecret) := parsed | IO.eprintln "invalid arguments"; return 2
    match ← client.register ⟨user, pass, mfaSecret⟩ with
    | .ok (.ok resp) => IO.println s!"registered {resp.userId}"; return 0
    | .ok (.error err) => IO.eprintln s!"vault error: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runLogin (p : Parsed) : IO UInt32 :=
  withClient p fun client tf ↦ do
    let .ok (user, pass) := (do pure (← reqArg (α := String) p "user", ← reqArg p "password"))
      | IO.eprintln "invalid arguments"; return 2
    match ← client.login ⟨user, pass⟩ with
    | .ok (.ok resp, tok?) =>
      if !(← saveSession tf resp.userId tok?) then return 1
      IO.println s!"password verified for {resp.userId}; run `mfa <code>` next"
      return 0
    | .ok (.error err, _) => IO.eprintln s!"login failed: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runMfa (p : Parsed) : IO UInt32 :=
  withSession p fun client tf uid tok ↦ do
    let .ok code := reqArg (α := String) p "code" | IO.eprintln "missing <code>"; return 2
    match ← client.verifyMfa tok uid ⟨code⟩ with
    | .ok (.ok resp, tok?) =>
      if !(← saveSession tf resp.userId tok?) then return 1
      IO.println s!"authenticated as {resp.userId}"; return 0
    | .ok (.error err, tok?) =>
      let _ ← saveSession tf uid tok?
      IO.eprintln s!"mfa failed: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runList (p : Parsed) : IO UInt32 :=
  withSession p fun client _ uid tok ↦ do
    match ← client.listEntries tok uid with
    | .ok ⟨entries, _⟩ =>
      for e in entries do printEntry e
      return 0
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runAdd (p : Parsed) : IO UInt32 :=
  withSession p fun client _ uid tok ↦ do
    let parsed := do
      pure (← reqArg (α := String) p "title", ← reqArg p "username", ← reqArg p "ciphertext")
    let .ok (title, username, ct) := parsed | IO.eprintln "invalid arguments"; return 2
    match ← client.createEntry tok uid ⟨title, username, ct⟩ with
    | .ok (.ok ⟨entry, _⟩) => printEntry entry; return 0
    | .ok (.error err) => IO.eprintln s!"vault error: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runGet (p : Parsed) : IO UInt32 :=
  withSession p fun client _ uid tok ↦ do
    let .ok entryId := reqArg (α := Nat) p "id" | IO.eprintln "invalid <id>"; return 2
    match ← client.getEntry tok uid entryId with
    | .ok (.ok ⟨entry, _⟩) => printEntry entry; return 0
    | .ok (.error err) => IO.eprintln s!"vault error: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runUpdate (p : Parsed) : IO UInt32 :=
  withSession p fun client _ uid tok ↦ do
    let parsed := do
      let id ← reqArg (α := Nat) p "id"
      let ver ← reqArg (α := Nat) p "version"
      let t ← reqArg (α := String) p "title"
      let u ← reqArg (α := String) p "username"
      let c ← reqArg (α := String) p "ciphertext"
      pure (id, ver, t, u, c)
    let .ok (id, ver, title, username, ct) := parsed | IO.eprintln "invalid arguments"; return 2
    match ← client.updateEntry tok uid id ⟨title, username, ct, ver⟩ with
    | .ok (.ok ⟨entry, _⟩) => printEntry entry; return 0
    | .ok (.error err) => IO.eprintln s!"vault error: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runDelete (p : Parsed) : IO UInt32 :=
  withSession p fun client _ uid tok ↦ do
    let .ok entryId := reqArg (α := Nat) p "id" | IO.eprintln "invalid <id>"; return 2
    match ← client.deleteEntry tok uid entryId with
    | .ok (.ok ()) => IO.println s!"deleted #{entryId}"; return 0
    | .ok (.error err) => IO.eprintln s!"vault error: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runLock (p : Parsed) : IO UInt32 :=
  withSession p fun client tf uid tok ↦ do
    match ← client.lock tok uid with
    | .ok tok? =>
      if !(← saveSession tf uid tok?) then return 1
      IO.println "vault locked"; return 0
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runPasswordTransition (label : String) (p : Parsed)
    (call : VaultClient → KeyedToken → String → UnlockReq →
      IO (Except VaultClientError (Except VaultError Unit × Option KeyedToken))) : IO UInt32 :=
  withSession p fun client tf uid tok ↦ do
    let .ok pass := reqArg (α := String) p "password" | IO.eprintln "missing <password>"; return 2
    match ← call client tok uid ⟨pass⟩ with
    | .ok (.ok (), tok?) =>
      if !(← saveSession tf uid tok?) then return 1
      IO.println s!"{label} succeeded"; return 0
    | .ok (.error err, tok?) =>
      let _ ← saveSession tf uid tok?
      IO.eprintln s!"{label} failed: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runExport (p : Parsed) : IO UInt32 :=
  withSession p fun client tf uid tok ↦ do
    match ← client.exportVault tok uid with
    | .ok (⟨ex, _⟩, tok?) =>
      if !(← saveSession tf uid tok?) then return 1
      IO.println s!"export for {ex.owner} ({ex.entries.length} entries):"
      for e in ex.entries do printEntry e
      return 0
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runLogout (p : Parsed) : IO UInt32 :=
  withSession p fun client tf uid tok ↦ do
    match ← client.logout tok uid with
    | .ok tok? =>
      if !(← saveSession tf uid tok?) then return 1
      IO.println "logged out"; return 0
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runUnlock (p : Parsed) : IO UInt32 :=
  runPasswordTransition "unlock" p VaultClient.unlock

private def runStepUp (p : Parsed) : IO UInt32 :=
  runPasswordTransition "step-up" p VaultClient.stepUp

private def withSharedFlags (c : Cmd) : Cmd :=
  let flags : Array Cli.Flag :=
    #[ { longName := "port", description := "Server TCP port (1..65535).", type := Nat }
     , { longName := "token-file", description := "Session token file path.", type := String } ]
  let m := { c.meta with flags := c.meta.flags ++ flags }
  let ext : Extension := defaultValues! #[("port", "8080"), ("token-file", ".vault-session")]
  let ext := c.extension?.map (ext.then ·) |>.getD ext
  Cmd.init m c.run c.subCmds (some ext)

private def healthCmd := withSharedFlags `[Cli| health VIA runHealth; "Check server health." ]
private def mfaCodeCmd := `[Cli|
  "mfa-code" VIA runMfaCode; "Compute current RFC 6238 TOTP-SHA256 code."
  ARGS:
    secret : String; "Shared MFA secret."
]
private def registerCmd := withSharedFlags `[Cli|
  register VIA runRegister; "Register a new vault account."
  ARGS:
    user : String; "Unique username."
    password : String; "Master password."
    mfaSecret : String; "Shared TOTP MFA secret."
]
private def loginCmd := withSharedFlags `[Cli|
  login VIA runLogin; "Verify password and start MFA challenge."
  ARGS:
    user : String; "Account username."
    password : String; "Master password."
]
private def mfaCmd := withSharedFlags `[Cli|
  mfa VIA runMfa; "Complete MFA challenge and obtain active session token."
  ARGS:
    code : String; "6-digit TOTP code."
]
private def listCmd := withSharedFlags `[Cli| list VIA runList; "List vault entries." ]
private def addCmd := withSharedFlags `[Cli|
  add VIA runAdd; "Create a vault entry."
  ARGS:
    title : String; "Entry title."
    username : String; "Account username."
    ciphertext : String; "Client-encrypted secret ciphertext."
]
private def getCmd := withSharedFlags `[Cli|
  get VIA runGet; "Fetch a vault entry by ID."
  ARGS:
    id : Nat; "Entry ID."
]
private def updateCmd := withSharedFlags `[Cli|
  update VIA runUpdate; "Update a vault entry with optimistic locking."
  ARGS:
    id : Nat; "Entry ID."
    version : Nat; "Expected current version."
    title : String; "Updated title."
    username : String; "Updated username."
    ciphertext : String; "Updated ciphertext."
]
private def deleteCmd := withSharedFlags `[Cli|
  delete VIA runDelete; "Delete a vault entry by ID."
  ARGS:
    id : Nat; "Entry ID."
]
private def lockCmd := withSharedFlags `[Cli| lock VIA runLock; "Lock the active session." ]
private def unlockCmd := withSharedFlags `[Cli|
  unlock VIA runUnlock; "Unlock a locked session."
  ARGS:
    password : String; "Master password."
]
private def stepUpCmd := withSharedFlags `[Cli|
  "step-up" VIA runStepUp; "Elevate to a single-use step-up session."
  ARGS:
    password : String; "Master password."
]
private def exportCmd := withSharedFlags `[Cli|
  "export" VIA runExport; "Export vault entries using a single-use step-up token."
]
private def logoutCmd := withSharedFlags `[Cli|
  logout VIA runLogout; "Log out and burn the active session token."
]

private def vaultCliCmd : Cmd := `[Cli|
  vault_cli NOOP; ["0.1.0"]
  "Typed command-line client for vault_server."
  SUBCOMMANDS:
    healthCmd;
    mfaCodeCmd;
    registerCmd;
    loginCmd;
    mfaCmd;
    listCmd;
    addCmd;
    getCmd;
    updateCmd;
    deleteCmd;
    lockCmd;
    unlockCmd;
    stepUpCmd;
    exportCmd;
    logoutCmd
  EXTENSIONS:
    helpSubCommand
]

/-- Entry point for `vault_cli`. -/
def main (args : List String) : IO UInt32 :=
  vaultCliCmd.validate args
