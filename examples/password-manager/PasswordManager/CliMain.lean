import Cli
import PasswordManager

/-!
# `vault_cli` executable

Command-line client for `vault_server` built on `Cli` v4.37.0, persisting session tokens in an
owner-only (`0600`) local token file across invocations.
-/

open Cli PasswordManager PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Http

private def optFlag? {α : Type} [ParseableType α] (p : Parsed) (name : String) :
    Except String (Option α) :=
  (p.flag? name).mapM fun f ↦ (f.as? α).elim (.error s!"invalid value for --{name}") .ok

private def flagOr {α : Type} [ParseableType α] (p : Parsed) (name : String) (dflt : α) :
    Except String α :=
  (·.getD dflt) <$> optFlag? p name

private def reqArg {α : Type} [ParseableType α] (p : Parsed) (name : String) : Except String α :=
  match p.positionalArg? name >>= (·.as? α) with
  | some v => .ok v
  | none => .error s!"missing or invalid argument <{name}>"

private abbrev VaultSessionClient : Type :=
  StoredServiceClient IO KeyedToken AuthClientError PublicRoutes.routes VaultRoutes.routes

private def pairCodec : TokenTextCodec (String × KeyedToken) where
  toText := fun (uid, tok) ↦ s!"{uid}\n{tok.toText}\n"
  ofText raw :=
    match raw.splitOn "\n" with
    | uid :: tokText :: _ =>
      let uid := uid.trimAscii.toString
      if uid.isEmpty then .error "empty user id in session file"
      else match KeyedToken.ofTextBounded tokText.trimAscii.toString with
        | .ok tok => .ok (uid, tok)
        | .error e => .error s!"corrupted token: {reprStr e}"
    | _ => .error "invalid session file format"

private structure CliCtx where
  port : UInt16
  tf : System.FilePath
  pairStore : SessionStore IO (String × KeyedToken)
  uidRef : IO.Ref String
  client : VaultSessionClient

private def loadClientCfg (p : Parsed) : Except String (UInt16 × System.FilePath) := do
  let port ← flagOr p "port" 8080
  if port == 0 || port > 65535 then
    throw s!"--port must be between 1 and 65535 (got {port})"
  let tokenFile ← flagOr p "token-file" ".vault-session"
  pure (UInt16.ofNat port, System.FilePath.mk tokenFile)

private def withClient (p : Parsed) (f : CliCtx → IO UInt32) : IO UInt32 := do
  match loadClientCfg p with
  | .error msg => IO.eprintln s!"vault_cli: {msg}"; return 2
  | .ok (port, tf) =>
    let pairStore := SessionStore.atomicFile tf pairCodec
    let uidRef ← IO.mkRef ""
    let tokStore : SessionStore IO KeyedToken :=
      { load := (·.map Prod.snd) <$> pairStore.load
        save := fun tok ↦ do pairStore.save (← uidRef.get, tok)
        clear := pairStore.clear }
    let client := VaultService.loopbackSessionClient TokenTextCodec.keyedTokenBounded tokStore port
    f { port, tf, pairStore, uidRef, client }

private def withSession (p : Parsed) (f : CliCtx → String → IO UInt32) : IO UInt32 :=
  withClient p fun ctx ↦ do
    let loaded? : Except String (Option (String × KeyedToken)) ←
      try pure (.ok (← ctx.pairStore.load))
      catch err => pure (.error (toString err))
    match loaded? with
    | .error msg => IO.eprintln msg; return 1
    | .ok none => IO.eprintln s!"no session file found at {ctx.tf}; run `login` first"; return 1
    | .ok (some (uid, _)) =>
      ctx.uidRef.set uid
      f ctx uid

private def printEntry (e : VaultEntry) : IO Unit :=
  IO.println s!"#{e.id} [v{e.version}] {e.title} ({e.username}) = {e.ciphertext}"

private def runHealth (p : Parsed) : IO UInt32 :=
  withClient p fun ctx ↦ do
    match ← ctx.client.pub.health with
    | .ok txt => IO.println txt.text; return 0
    | .error e => IO.eprintln s!"error: {reprStr e}"; return 1

private def runMfaCode (p : Parsed) : IO UInt32 := do
  let .ok secret := reqArg (α := String) p "secret" | IO.eprintln "missing <secret>"; return 2
  IO.println (deriveMfaCode secret ((← systemSecondsClock) / 30))
  return 0

private def handleVaultResp {α : Type}
    (res : Except AuthClientError (Except VaultError α))
    (onOk : α → IO Unit) : IO UInt32 :=
  match res with
  | .ok (.ok v) => do onOk v; return 0
  | .ok (.error err) => do IO.eprintln s!"vault error: {reprStr err}"; return 1
  | .error e => do IO.eprintln s!"client error: {reprStr e}"; return 1

private def runRegister (p : Parsed) : IO UInt32 :=
  withClient p fun ctx ↦ do
    let parsed := do
      pure (← reqArg (α := String) p "user", ← reqArg p "password", ← reqArg p "mfaSecret")
    let .ok (user, pass, mfaSecret) := parsed | IO.eprintln "invalid arguments"; return 2
    handleVaultResp (← ctx.client.pub.register ⟨user, pass, mfaSecret⟩)
      fun resp ↦ IO.println s!"registered {resp.userId}"

private def runLogin (p : Parsed) : IO UInt32 :=
  withClient p fun ctx ↦ do
    let .ok (user, pass) := (do pure (← reqArg (α := String) p "user", ← reqArg p "password"))
      | IO.eprintln "invalid arguments"; return 2
    let mem ← SessionStore.memory (Tok := KeyedToken) none
    let loginCli :=
      VaultService.loopbackSessionClient TokenTextCodec.keyedTokenBounded mem ctx.port
    match ← loginCli.session.auth.login ⟨user, pass⟩ with
    | .ok (.ok resp) =>
      let some tok ← mem.load
        | IO.eprintln "client error: login succeeded without session token"; return 1
      try
        ctx.pairStore.save (resp.userId, tok)
      catch err =>
        IO.eprintln s!"failed to save session file {ctx.tf}: {err}"; return 1
      IO.println s!"password verified for {resp.userId}; run `mfa <code>` next"; return 0
    | .ok (.error err) => IO.eprintln s!"login failed: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runMfa (p : Parsed) : IO UInt32 :=
  withSession p fun ctx _ ↦ do
    let .ok code := reqArg (α := String) p "code" | IO.eprintln "missing <code>"; return 2
    match ← ctx.client.session.auth.mfa ⟨code⟩ with
    | .ok (.ok resp) => IO.println s!"authenticated as {resp.userId}"; return 0
    | .ok (.error err) => IO.eprintln s!"mfa failed: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runList (p : Parsed) : IO UInt32 :=
  withSession p fun ctx uid ↦ do
    match ← ctx.client.session.entries.list uid with
    | .ok ⟨entries, _⟩ =>
      for e in entries do printEntry e
      return 0
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runAdd (p : Parsed) : IO UInt32 :=
  withSession p fun ctx uid ↦ do
    let parsed := do
      pure (← reqArg (α := String) p "title", ← reqArg p "username", ← reqArg p "ciphertext")
    let .ok (title, username, ct) := parsed | IO.eprintln "invalid arguments"; return 2
    handleVaultResp (← ctx.client.session.entries.create uid ⟨title, username, ct⟩)
      fun ⟨entry, _⟩ ↦ printEntry entry

private def runGet (p : Parsed) : IO UInt32 :=
  withSession p fun ctx uid ↦ do
    let .ok entryId := reqArg (α := Nat) p "id" | IO.eprintln "invalid <id>"; return 2
    handleVaultResp (← ctx.client.session.entries.get uid entryId)
      fun ⟨entry, _⟩ ↦ printEntry entry

private def runUpdate (p : Parsed) : IO UInt32 :=
  withSession p fun ctx uid ↦ do
    let parsed := do
      pure (← reqArg (α := Nat) p "id", ← reqArg (α := Nat) p "version",
        ← reqArg (α := String) p "title", ← reqArg (α := String) p "username",
        ← reqArg (α := String) p "ciphertext")
    let .ok (id, ver, title, username, ct) := parsed | IO.eprintln "invalid arguments"; return 2
    handleVaultResp (← ctx.client.session.entries.update uid id ⟨title, username, ct, ver⟩)
      fun ⟨entry, _⟩ ↦ printEntry entry

private def runDelete (p : Parsed) : IO UInt32 :=
  withSession p fun ctx _ ↦ do
    let .ok entryId := reqArg (α := Nat) p "id" | IO.eprintln "invalid <id>"; return 2
    handleVaultResp (← ctx.client.session.entries.delete entryId)
      fun () ↦ IO.println s!"deleted #{entryId}"

private def runLock (p : Parsed) : IO UInt32 :=
  withSession p fun ctx _ ↦ do
    match ← ctx.client.session.lifecycle.lock with
    | .ok () => IO.println "vault locked"; return 0
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runPasswordTransition (label : String) (p : Parsed)
    (call : VaultSessionClient → UnlockReq → IO (Except AuthClientError (Except VaultError Unit))) :
    IO UInt32 :=
  withSession p fun ctx _ ↦ do
    let .ok pass := reqArg (α := String) p "password" | IO.eprintln "missing <password>"; return 2
    match ← call ctx.client ⟨pass⟩ with
    | .ok (.ok ()) => IO.println s!"{label} succeeded"; return 0
    | .ok (.error err) => IO.eprintln s!"{label} failed: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runExport (p : Parsed) : IO UInt32 :=
  withSession p fun ctx uid ↦ do
    match ← ctx.client.session.lifecycle.exportVault uid with
    | .ok ⟨ex, _⟩ =>
      IO.println s!"export for {ex.owner} ({ex.entries.length} entries):"
      for e in ex.entries do printEntry e
      return 0
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runLogout (p : Parsed) : IO UInt32 :=
  withSession p fun ctx _ ↦ do
    match ← ctx.client.session.auth.logout with
    | .ok () =>
      try ctx.pairStore.clear
      catch err => IO.eprintln s!"failed to remove session file {ctx.tf}: {err}"; return 1
      IO.println "logged out"; return 0
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1

private def runUnlock (p : Parsed) : IO UInt32 :=
  runPasswordTransition "unlock" p (·.session.lifecycle.unlock)

private def runStepUp (p : Parsed) : IO UInt32 :=
  runPasswordTransition "step-up" p (·.session.lifecycle.stepUp)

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
