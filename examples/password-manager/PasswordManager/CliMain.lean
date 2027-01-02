import Cli
import PasswordManager
/-! # `vault_cli` executable built on `Cli` v4.37.0 with `0600` atomic token storage. -/
open Cli PasswordManager PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth
open PolyFunServer.Http
private def optFlag? {α : Type} [ParseableType α] (p : Parsed) (name : String) :
    Except String (Option α) :=
  (p.flag? name).mapM fun f ↦ (f.as? α).elim (.error s!"invalid value for --{name}") .ok
private def flagOr {α : Type} [ParseableType α] (p : Parsed) (name : String) (d : α) :
    Except String α := (·.getD d) <$> optFlag? p name
private def reqArg {α : Type} [ParseableType α] (p : Parsed) (name : String) : Except String α :=
  (p.positionalArg? name >>= (·.as? α)).elim (.error s!"missing or invalid <{name}>") .ok
private def reqBnd {lo hi : Nat} (p : Parsed) (name : String) :
    Except String (BoundedString lo hi) := do
  let s ← reqArg (α := String) p name
  (BoundedString.ofString? s).elim (.error s!"<{name}> length must be {lo}..{hi}") .ok
private abbrev VaultStoredClient : Type := VaultService.StoredClient KeyedToken
private structure CliCtx where
  port : UInt16
  tf : System.FilePath
  pairJar : TokenJar IO (String × KeyedToken)
  uidRef : IO.Ref String
  client : VaultStoredClient
private local instance pairCodec : TokenTextCodec (String × KeyedToken) where
  toText := fun (uid, tok) ↦
    if isValidTokenString uid maxUsernameBytes then s!"{uid}\n{tok.toText}" else ""
  ofText raw := match raw.splitOn "\n" with
    | [uid, tokText] =>
      if !isValidTokenString uid maxUsernameBytes then
        .error "invalid user id in session file"
      else (KeyedToken.ofText tokText).mapError (s!"corrupted: {reprStr ·}")
        |>.map (uid, ·)
    | _ => .error "invalid session file format"
private def withClient (p : Parsed) (f : CliCtx → IO UInt32) : IO UInt32 := do
  let parsed := do
    let port ← flagOr p "port" 8080
    if port == 0 || port > 65535 then throw s!"--port must be 1..65535 (got {port})"
    pure (UInt16.ofNat port, System.FilePath.mk (← flagOr p "token-file" ".vault-session"))
  match parsed with
  | .error msg => IO.eprintln s!"vault_cli: {msg}"; return 2
  | .ok (port, tf) =>
    let pairJar : TokenJar IO (String × KeyedToken) := TokenJar.atomicFile tf
    let uidRef ← IO.mkRef ""
    let tokJar : TokenJar IO KeyedToken :=
      { load := (·.map Prod.snd) <$> pairJar.load
        save := fun tok ↦ do pairJar.save (← uidRef.get, tok)
        clear := pairJar.clear }
    try f { port, tf, pairJar, uidRef
            client := VaultService.loopbackStoredClient tokJar port }
    catch err => do IO.eprintln s!"vault_cli: {err}"; return 1
private def withSession (p : Parsed) (f : CliCtx → String → IO UInt32) : IO UInt32 :=
  withClient p fun ctx ↦ do
    match ← ctx.pairJar.load with
    | none => IO.eprintln s!"no session file found at {ctx.tf}; run `login` first"; return 1
    | some (uid, _) => ctx.uidRef.set uid; f ctx uid
private def printEntry (e : VaultEntry) : IO Unit :=
  IO.println s!"#{e.id} [v{e.version}] {e.title} ({e.username}) = {e.ciphertext}"
private def handleRes {α : Type} (label : String) (res : Except AuthClientError α)
    (onOk : α → IO Unit) : IO UInt32 := match res with
  | .ok v => do onOk v; return 0
  | .error e => do IO.eprintln s!"{label}: {reprStr e}"; return 1
private def handleVault {α : Type} (res : Except AuthClientError (Except VaultError α))
    (onOk : α → IO Unit) (label : String := "vault error") : IO UInt32 :=
  match res with
  | .ok (.ok v) => do onOk v; return 0
  | .ok (.error err) => do IO.eprintln s!"{label}: {reprStr err}"; return 1
  | .error e => do IO.eprintln s!"client error: {reprStr e}"; return 1
private def withParsed {α : Type} (parsed : Except String α) (f : α → IO UInt32) : IO UInt32 :=
  match parsed with | .ok v => f v | .error msg => do IO.eprintln msg; return 2
private def runHealth (p : Parsed) : IO UInt32 :=
  withClient p fun ctx ↦ do handleRes "error" (← ctx.client.health) (IO.println ·.text)
private def runMfaCode (p : Parsed) : IO UInt32 :=
  withParsed (reqArg (α := String) p "secret") fun s ↦ do
    IO.println (deriveMfaCode s ((← systemSecondsClock) / 30)); return 0
private def runRegister (p : Parsed) : IO UInt32 :=
  withClient p fun ctx ↦ withParsed
    (do pure (← reqBnd p "user", ← reqBnd p "password", ← reqBnd p "mfaSecret"))
    fun (u, pw, mfa) ↦ do
      handleVault (← ctx.client.register ⟨u, pw, mfa⟩) fun r ↦ IO.println s!"registered {r.userId}"
private def runLogin (p : Parsed) : IO UInt32 :=
  withClient p fun ctx ↦ withParsed
    (do pure (← reqBnd p "user", ← reqBnd p "password")) fun (u, pw) ↦ do
      let mem ← TokenJar.memory (Tok := KeyedToken) none
      let cli := VaultService.loopbackStoredClient mem ctx.port
      match ← cli.auth.login ⟨u, pw⟩ with
      | .ok (.ok resp) =>
        let some tok ← mem.load
          | IO.eprintln "client error: login succeeded without session token"; return 1
        if !isValidTokenString resp.userId maxUsernameBytes then
          IO.eprintln "client error: invalid user id returned by server"; return 1
        ctx.pairJar.save (resp.userId, tok)
        IO.println s!"password verified for {resp.userId}; run `mfa <code>` next"; return 0
      | .ok (.error err) => IO.eprintln s!"login failed: {reprStr err}"; return 1
      | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
private def runMfa (p : Parsed) : IO UInt32 :=
  withSession p fun ctx _ ↦ withParsed (reqBnd p "code") fun code ↦ do
    handleVault (← ctx.client.auth.mfa ⟨code⟩)
      (fun r ↦ IO.println s!"authenticated as {r.userId}") "mfa failed"
private def runList (p : Parsed) : IO UInt32 :=
  withSession p fun ctx uid ↦ do
    handleRes "client error" (← ctx.client.entries.list uid) fun ⟨es, _⟩ ↦ es.forM printEntry
private def runAdd (p : Parsed) : IO UInt32 :=
  withSession p fun ctx uid ↦ withParsed
    (do pure (← reqBnd p "title", ← reqBnd p "username", ← reqBnd p "ciphertext"))
    fun (t, u, ct) ↦ do handleVault (← ctx.client.entries.create uid ⟨t, u, ct⟩) (printEntry ·.val)
private def runGet (p : Parsed) : IO UInt32 :=
  withSession p fun ctx uid ↦ withParsed (reqArg (α := Nat) p "id") fun id ↦ do
    handleVault (← ctx.client.entries.get uid id) (printEntry ·.val)
private def runUpdate (p : Parsed) : IO UInt32 :=
  withSession p fun ctx uid ↦ withParsed
    (do pure (← reqArg p "id", ← reqArg p "version", ← reqBnd p "title", ← reqBnd p "username",
      ← reqBnd p "ciphertext")) fun (id, ver, t, u, ct) ↦ do
      handleVault (← ctx.client.entries.update uid id ⟨t, u, ct, ver⟩) (printEntry ·.val)
private def runDelete (p : Parsed) : IO UInt32 :=
  withSession p fun ctx _ ↦ withParsed (reqArg (α := Nat) p "id") fun id ↦ do
    handleVault (← ctx.client.entries.delete id) fun () ↦ IO.println s!"deleted #{id}"
private def runLock (p : Parsed) : IO UInt32 :=
  withSession p fun ctx _ ↦ do
    handleRes "client error" (← ctx.client.lifecycle.lock) fun () ↦ IO.println "vault locked"
private def runPwTrans (lbl : String) (p : Parsed)
    (call : VaultStoredClient → UnlockReq → IO (Except AuthClientError (Except VaultError Unit))) :
    IO UInt32 :=
  withSession p fun ctx _ ↦ withParsed (reqBnd p "password") fun pw ↦ do
    handleVault (← call ctx.client ⟨pw⟩) (fun () ↦ IO.println s!"{lbl} succeeded") s!"{lbl} failed"
private def runExport (p : Parsed) : IO UInt32 :=
  withSession p fun ctx uid ↦ do
    handleRes "client error" (← ctx.client.lifecycle.exportVault uid) fun ⟨ex, _⟩ ↦ do
      IO.println s!"export for {ex.owner} ({ex.entries.length} entries):"
      ex.entries.forM printEntry
private def runLogout (p : Parsed) : IO UInt32 :=
  withSession p fun ctx _ ↦ do
    let mem ← TokenJar.memory (Tok := KeyedToken) ((← ctx.pairJar.load).map Prod.snd)
    let cli := VaultService.loopbackStoredClient mem ctx.port
    match ← cli.auth.logout with
    | .ok () => ctx.pairJar.clear; IO.println "logged out"; return 0
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
private def withSharedFlags (c : Cmd) : Cmd :=
  let flags : Array Cli.Flag :=
    #[{ longName := "port", description := "Server TCP port (1..65535).", type := Nat },
      { longName := "token-file", description := "Session token file path.", type := String }]
  let ext : Extension := defaultValues! #[("port", "8080"), ("token-file", ".vault-session")]
  Cmd.init { c.meta with flags := c.meta.flags ++ flags } c.run c.subCmds
    (some (c.extension?.map (ext.then ·) |>.getD ext))
private def healthCmd := withSharedFlags `[Cli| health VIA runHealth; "Check server health." ]
private def mfaCodeCmd := `[Cli|
  "mfa-code" VIA runMfaCode; "Compute current RFC 6238 TOTP-SHA256 code."
  ARGS: secret : String; "Shared MFA secret." ]
private def registerCmd := withSharedFlags `[Cli|
  register VIA runRegister; "Register a new vault account."
  ARGS: user : String; "User." password : String; "Pass." mfaSecret : String; "MFA secret." ]
private def loginCmd := withSharedFlags `[Cli|
  login VIA runLogin; "Verify password and start MFA challenge."
  ARGS: user : String; "Account username." password : String; "Master password." ]
private def mfaCmd := withSharedFlags `[Cli|
  mfa VIA runMfa; "Complete MFA challenge and obtain active session token."
  ARGS: code : String; "6-digit TOTP code." ]
private def listCmd := withSharedFlags `[Cli| list VIA runList; "List vault entries." ]
private def addCmd := withSharedFlags `[Cli|
  add VIA runAdd; "Create a vault entry."
  ARGS: title : String; "Title." username : String; "Username." ciphertext : String; "Ciphertext." ]
private def getCmd := withSharedFlags `[Cli|
  get VIA runGet; "Fetch a vault entry by ID." ARGS: id : Nat; "Entry ID." ]
private def updateCmd := withSharedFlags `[Cli|
  update VIA runUpdate; "Update a vault entry with optimistic locking."
  ARGS: id : Nat; "ID." version : Nat; "Version." title : String; "Title."
        username : String; "Username." ciphertext : String; "Ciphertext." ]
private def deleteCmd := withSharedFlags `[Cli|
  delete VIA runDelete; "Delete a vault entry by ID." ARGS: id : Nat; "Entry ID." ]
private def lockCmd := withSharedFlags `[Cli| lock VIA runLock; "Lock the active session." ]
private def runUnlock (p : Parsed) := runPwTrans "unlock" p (·.lifecycle.unlock)
private def unlockCmd := withSharedFlags `[Cli|
  unlock VIA runUnlock; "Unlock a locked session." ARGS: password : String; "Master password." ]
private def runStepUp (p : Parsed) := runPwTrans "step-up" p (·.lifecycle.stepUp)
private def stepUpCmd := withSharedFlags `[Cli|
  "step-up" VIA runStepUp; "Elevate to step-up session." ARGS: password : String; "Password." ]
private def exportCmd := withSharedFlags `[Cli|
  "export" VIA runExport; "Export vault entries using a single-use step-up token." ]
private def logoutCmd := withSharedFlags `[Cli|
  logout VIA runLogout; "Log out and burn the active session token." ]
private def vaultCliCmd : Cmd := `[Cli|
  vault_cli NOOP; ["0.1.0"] "Typed command-line client for vault_server."
  SUBCOMMANDS: healthCmd; mfaCodeCmd; registerCmd; loginCmd; mfaCmd; listCmd; addCmd; getCmd;
    updateCmd; deleteCmd; lockCmd; unlockCmd; stepUpCmd; exportCmd; logoutCmd
  EXTENSIONS: helpSubCommand ]
/-- Entry point for `vault_cli`. -/
def main (args : List String) : IO UInt32 := vaultCliCmd.validate args
