import PasswordManager

/-!
# `vault_cli` executable

Command-line client for `vault_server`, persisting the current session token and user ID in an
owner-readable (`0600`) local token file across invocations.

Usage:
```
vault_cli [--port PORT] [--token-file PATH] <command> [args...]
```

Commands:
* `health`
* `register <user> <password> <mfaSecret>`
* `login <user> <password>`
* `mfa <code>` (or `mfa-code <mfaSecret>` to compute the current 6-digit code)
* `list`
* `add <title> <username> <ciphertext>`
* `get <id>`
* `update <id> <version> <title> <username> <ciphertext>`
* `delete <id>`
* `lock`
* `unlock <password>`
* `step-up <password>`
* `export`
* `logout`
-/

open PasswordManager PolyFunServer.Seal PolyFunServer.Http

private structure CliConfig where
  port : UInt16 := 8080
  tokenFile : System.FilePath := ".vault-session"

private def parseFlags : List String → CliConfig → Except String (CliConfig × List String)
  | ["--port"], _ => .error "missing value for --port"
  | "--port" :: v :: rest, cfg =>
    match v.toNat? with
    | some p =>
      if 1 ≤ p && p ≤ 65535 then parseFlags rest { cfg with port := UInt16.ofNat p }
      else .error s!"--port must be between 1 and 65535 (got {v})"
    | none => .error s!"invalid --port: {v}"
  | ["--token-file"], _ => .error "missing value for --token-file"
  | "--token-file" :: v :: rest, cfg => parseFlags rest { cfg with tokenFile := v }
  | rest, cfg => .ok (cfg, rest)

private def saveSession (path : System.FilePath) (uid : String) (tok? : Option KeyedToken) :
    IO (Except String Unit) := do
  match tok? with
  | none => pure (.ok ())
  | some tok =>
    try
      -- Create/truncate empty file and restrict to 0600 before writing the bearer token.
      IO.FS.writeFile path ""
      IO.setAccessRights path { user := { read := true, write := true } }
      IO.FS.writeFile path s!"{uid}\n{tok.toText}\n"
      pure (.ok ())
    catch err =>
      pure (.error s!"failed to save session file {path}: {err}")

private def loadSession (path : System.FilePath) : IO (Except String (String × KeyedToken)) := do
  if !(← path.pathExists) then
    return .error s!"no session file found at {path}; run `login` first"
  try
    let contents ← IO.FS.readFile path
    match contents.splitOn "\n" with
    | uid :: tokText :: _ =>
      match KeyedToken.ofTextBounded tokText.trimAscii.toString with
      | .ok tok => pure (.ok (uid.trimAscii.toString, tok))
      | .error e => pure (.error s!"corrupted token in {path}: {reprStr e}")
    | _ => pure (.error s!"invalid session file format at {path}")
  catch err =>
    pure (.error s!"failed to read session file {path}: {err}")

private def saveOrWarn (path : System.FilePath) (uid : String) (tok? : Option KeyedToken) :
    IO Bool := do
  match ← saveSession path uid tok? with
  | .ok () => pure true
  | .error msg => IO.eprintln msg; pure false

private def printEntry (e : VaultEntry) : IO Unit :=
  IO.println s!"#{e.id} [v{e.version}] {e.title} ({e.username}) = {e.ciphertext}"

private def runCommand (cfg : CliConfig) (cmd : List String) : IO UInt32 := do
  let client := VaultClient.loopback cfg.port
  match cmd with
  | ["health"] =>
    match ← client.health with
    | .ok txt => IO.println txt.text; return 0
    | .error e => IO.eprintln s!"error: {reprStr e}"; return 1
  | ["mfa-code", secret] =>
    let now ← systemSecondsClock
    IO.println (deriveMfaCode secret (now / 30))
    return 0
  | ["register", user, pass, mfaSecret] =>
    match ← client.register ⟨user, pass, mfaSecret⟩ with
    | .ok (.ok resp) => IO.println s!"registered {resp.userId}"; return 0
    | .ok (.error err) => IO.eprintln s!"vault error: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["login", user, pass] =>
    match ← client.login ⟨user, pass⟩ with
    | .ok (.ok resp, tok?) =>
      if !(← saveOrWarn cfg.tokenFile resp.userId tok?) then return 1
      IO.println s!"password verified for {resp.userId}; run `mfa <code>` next"
      return 0
    | .ok (.error err, _) => IO.eprintln s!"login failed: {reprStr err}"; return 1
    | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["mfa", code] =>
    match ← loadSession cfg.tokenFile with
    | .error msg => IO.eprintln msg; return 1
    | .ok (uid, tok) =>
      match ← client.verifyMfa tok uid ⟨code⟩ with
      | .ok (.ok resp, tok?) =>
        if !(← saveOrWarn cfg.tokenFile resp.userId tok?) then return 1
        IO.println s!"authenticated as {resp.userId}"
        return 0
      | .ok (.error err, tok?) =>
        let _ ← saveOrWarn cfg.tokenFile uid tok?
        IO.eprintln s!"mfa failed: {reprStr err}"
        return 1
      | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["list"] =>
    match ← loadSession cfg.tokenFile with
    | .error msg => IO.eprintln msg; return 1
    | .ok (uid, tok) =>
      match ← client.listEntries tok uid with
      | .ok ⟨entries, _⟩ =>
        for e in entries do printEntry e
        return 0
      | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["add", title, username, ciphertext] =>
    match ← loadSession cfg.tokenFile with
    | .error msg => IO.eprintln msg; return 1
    | .ok (uid, tok) =>
      match ← client.createEntry tok uid ⟨title, username, ciphertext⟩ with
      | .ok (.ok ⟨entry, _⟩) => printEntry entry; return 0
      | .ok (.error err) => IO.eprintln s!"vault error: {reprStr err}"; return 1
      | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["get", idStr] =>
    match idStr.toNat? with
    | none => IO.eprintln s!"invalid id: {idStr}"; return 2
    | some entryId =>
      match ← loadSession cfg.tokenFile with
      | .error msg => IO.eprintln msg; return 1
      | .ok (uid, tok) =>
        match ← client.getEntry tok uid entryId with
        | .ok (.ok ⟨entry, _⟩) => printEntry entry; return 0
        | .ok (.error err) => IO.eprintln s!"vault error: {reprStr err}"; return 1
        | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["update", idStr, verStr, title, username, ciphertext] =>
    match idStr.toNat?, verStr.toNat? with
    | some entryId, some ver =>
      match ← loadSession cfg.tokenFile with
      | .error msg => IO.eprintln msg; return 1
      | .ok (uid, tok) =>
        match ← client.updateEntry tok uid entryId ⟨title, username, ciphertext, ver⟩ with
        | .ok (.ok ⟨entry, _⟩) => printEntry entry; return 0
        | .ok (.error err) => IO.eprintln s!"vault error: {reprStr err}"; return 1
        | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
    | _, _ => IO.eprintln "invalid id or version"; return 2
  | ["delete", idStr] =>
    match idStr.toNat? with
    | none => IO.eprintln s!"invalid id: {idStr}"; return 2
    | some entryId =>
      match ← loadSession cfg.tokenFile with
      | .error msg => IO.eprintln msg; return 1
      | .ok (uid, tok) =>
        match ← client.deleteEntry tok uid entryId with
        | .ok (.ok ()) => IO.println s!"deleted #{entryId}"; return 0
        | .ok (.error err) => IO.eprintln s!"vault error: {reprStr err}"; return 1
        | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["lock"] =>
    match ← loadSession cfg.tokenFile with
    | .error msg => IO.eprintln msg; return 1
    | .ok (uid, tok) =>
      match ← client.lock tok uid with
      | .ok tok? =>
        if !(← saveOrWarn cfg.tokenFile uid tok?) then return 1
        IO.println "vault locked"
        return 0
      | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["unlock", pass] =>
    match ← loadSession cfg.tokenFile with
    | .error msg => IO.eprintln msg; return 1
    | .ok (uid, tok) =>
      match ← client.unlock tok uid ⟨pass⟩ with
      | .ok (.ok (), tok?) =>
        if !(← saveOrWarn cfg.tokenFile uid tok?) then return 1
        IO.println "vault unlocked"
        return 0
      | .ok (.error err, tok?) =>
        let _ ← saveOrWarn cfg.tokenFile uid tok?
        IO.eprintln s!"unlock failed: {reprStr err}"
        return 1
      | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["step-up", pass] =>
    match ← loadSession cfg.tokenFile with
    | .error msg => IO.eprintln msg; return 1
    | .ok (uid, tok) =>
      match ← client.stepUp tok uid ⟨pass⟩ with
      | .ok (.ok (), tok?) =>
        if !(← saveOrWarn cfg.tokenFile uid tok?) then return 1
        IO.println "step-up granted"
        return 0
      | .ok (.error err, tok?) =>
        let _ ← saveOrWarn cfg.tokenFile uid tok?
        IO.eprintln s!"step-up failed: {reprStr err}"
        return 1
      | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["export"] =>
    match ← loadSession cfg.tokenFile with
    | .error msg => IO.eprintln msg; return 1
    | .ok (uid, tok) =>
      match ← client.exportVault tok uid with
      | .ok (⟨ex, _⟩, tok?) =>
        if !(← saveOrWarn cfg.tokenFile uid tok?) then return 1
        IO.println s!"export for {ex.owner} ({ex.entries.length} entries):"
        for e in ex.entries do printEntry e
        return 0
      | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | ["logout"] =>
    match ← loadSession cfg.tokenFile with
    | .error msg => IO.eprintln msg; return 1
    | .ok (uid, tok) =>
      match ← client.logout tok uid with
      | .ok tok? =>
        if !(← saveOrWarn cfg.tokenFile uid tok?) then return 1
        IO.println "logged out"
        return 0
      | .error e => IO.eprintln s!"client error: {reprStr e}"; return 1
  | _ =>
    IO.eprintln "usage: vault_cli [--port PORT] [--token-file PATH] <command> [args...]"
    return 2

/-- Entry point for `vault_cli`. -/
def main (args : List String) : IO UInt32 := do
  match parseFlags args {} with
  | .error msg => IO.eprintln s!"vault_cli: {msg}"; return 2
  | .ok (cfg, cmd) => runCommand cfg cmd
