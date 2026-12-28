import LSpec
import PasswordManager

/-!
# Live CLI subprocess end-to-end tests for `vault_server` and `vault_cli`

Spawns the real compiled `vault_server` binary on an ephemeral localhost port backed by an
isolated temporary SQLite database, polls `/health` with a bounded 10ms libuv timer (zero
sleeps), and drives the full `vault_cli` lifecycle via subprocesses with `try ... finally`
process and file cleanup.
-/

namespace PasswordManagerTest.CliE2E

open LSpec PasswordManager PolyFunServer.Http

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length ≥ 2

private def cleanupFiles (dbPath tokFile : System.FilePath) : IO Unit := do
  for suffix in ["", "-wal", "-shm"] do
    let p : System.FilePath := s!"{dbPath}{suffix}"
    try if ← p.pathExists then IO.FS.removeFile p catch _ => pure ()
  try if ← tokFile.pathExists then IO.FS.removeFile tokFile catch _ => pure ()

private def reserveEphemeralPort : IO UInt16 := do
  let sock ← (Std.Async.TCP.Socket.Server.mk : IO Std.Async.TCP.Socket.Server)
  try
    sock.bind (mkSocketAddress (.v4 (.ofParts 127 0 0 1)) 0)
    sock.listen 1
    return (← sock.getSockName).port
  finally
    try (sock.close : IO Unit) catch _ => pure ()

private def sleepTimerMs (ms : UInt64) : IO Unit := do
  let timer ← Std.Internal.UV.Timer.mk ms false
  try
    let prom ← timer.next
    let _ ← IO.wait prom.result?
  finally
    try timer.stop catch _ => pure ()

private def waitForHealth {cfg : IO.Process.StdioConfig}
    (child : IO.Process.Child cfg) (port : UInt16) (maxPolls : Nat := 500) : IO Unit := do
  let probeCfg : ClientConfig :=
    { ClientConfig.loopback port with
      connectTimeoutMs := some 250, readTimeoutMs := some 500, requestTimeoutMs := some 500 }
  for i in [0:maxPolls] do
    if let some code ← child.tryWait then
      throw (IO.userError s!"vault_server exited prematurely with code {code}")
    match ← sendHttpRequest probeCfg ⟨.get, ["health"], [], [], .empty, none⟩ with
    | .ok resp => if resp.status.toCode == 200 then return ()
    | .error _ => pure ()
    if i + 1 < maxPolls then sleepTimerMs 10
  if let some code ← child.tryWait then
    throw (IO.userError s!"vault_server exited prematurely with code {code}")
  throw (IO.userError s!"vault_server did not become healthy on port {port}")

private def locateBins : IO (System.FilePath × System.FilePath) := do
  let dir ← IO.appDir
  let srv := dir / "vault_server"
  let cli := dir / "vault_cli"
  if !(← srv.pathExists) then
    throw (IO.userError s!"missing binary {srv}; run lake build first")
  if !(← cli.pathExists) then
    throw (IO.userError s!"missing binary {cli}; run lake build first")
  pure (srv, cli)

private def runCli (cli : System.FilePath) (args : Array String)
    (expectOk : Bool := true) (mustContain? : Option String := none) : IO String := do
  let out ← IO.Process.output { cmd := cli.toString, args }
  if expectOk && out.exitCode != 0 then
    throw (IO.userError s!"vault_cli {args} failed ({out.exitCode}): {out.stderr}{out.stdout}")
  if !expectOk && out.exitCode == 0 then
    throw (IO.userError s!"vault_cli {args} unexpectedly succeeded: {out.stdout}")
  if let some needle := mustContain? then
    let stream := if expectOk then out.stdout else out.stderr
    if !hasSubstr stream needle then
      throw (IO.userError s!"vault_cli {args} output missing '{needle}': {stream}")
  pure out.stdout.trimAscii.toString

private def exerciseVaultCliLifecycle (cli : System.FilePath) (port : UInt16)
    (tokFile : System.FilePath) : IO Unit := do
  let common : Array String := #["--port", toString port, "--token-file", tokFile.toString]
  let _ ← runCli cli (#["health"] ++ common) (mustContain? := some "ok")
  let _ ← runCli cli (#["register", "alice", "alice-pass!", "cli-mfa-secret"] ++ common)
  let _ ← runCli cli (#["login", "alice", "alice-pass!"] ++ common)
  let code ← runCli cli #["mfa-code", "cli-mfa-secret"]
  if code.length != 6 || !code.toList.all Char.isDigit then
    throw (IO.userError s!"expected 6-digit mfa-code, got '{code}'")
  let _ ← runCli cli (#["mfa", code] ++ common) (mustContain? := some "authenticated as alice")
  let _ ← runCli cli (#["add", "github", "alice@gh", "enc:v1"] ++ common)
    (mustContain? := some "#1 [v1] github")
  let _ ← runCli cli (#["list"] ++ common) (mustContain? := some "github")
  let _ ← runCli cli (#["update", "1", "1", "github", "alice@gh", "enc:v2"] ++ common)
    (mustContain? := some "[v2]")
  let _ ← runCli cli (#["lock"] ++ common)
  let _ ← runCli cli (#["list"] ++ common) (expectOk := false)
    (mustContain? := some "forbidden")
  let _ ← runCli cli (#["unlock", "alice-pass!"] ++ common)
  let _ ← runCli cli (#["step-up", "alice-pass!"] ++ common)
  let _ ← runCli cli (#["export"] ++ common) (mustContain? := some "enc:v2")
  let _ ← runCli cli (#["delete", "1"] ++ common)
  let _ ← runCli cli (#["logout"] ++ common)

private def verifyCliSubprocessFlow : IO Unit := do
  let (srvBin, cliBin) ← locateBins
  let bad ← IO.Process.output
    { cmd := srvBin.toString, args := #["--secret", "short"]
      env := #[("VAULT_SIGNING_SECRET", none)] }
  if bad.exitCode != 2 then
    throw (IO.userError s!"expected vault_server --secret short exit 2, got {bad.exitCode}")
  let port ← reserveEphemeralPort
  let tag := PolyFunServer.Schema.base64UrlEncode (← IO.getRandomBytes 8)
  let dbPath : System.FilePath := s!"/tmp/polyfun-pm-cli-e2e-{tag}.db"
  let tokFile : System.FilePath := s!"/tmp/polyfun-pm-cli-e2e-{tag}.token"
  let child ← IO.Process.spawn
    { cmd := srvBin.toString
      args := #["--port", toString port, "--db", dbPath.toString, "--key-id", "k1"]
      env := #[("VAULT_SIGNING_SECRET", some "cli-e2e-signing-secret-32-bytes!")]
      stdin := .null, stdout := .null, stderr := .null }
  try
    waitForHealth child port
    exerciseVaultCliLifecycle cliBin port tokFile
  finally
    try child.kill catch _ => pure ()
    try let _ ← child.wait catch _ => pure ()
    cleanupFiles dbPath tokFile

/-- `LSpec` live subprocess CLI end-to-end test suite for `PasswordManager`. -/
def spec : Spec :=
  describe "CLI subprocess E2E" do
    it "rejects invalid config and completes full vault_cli lifecycle against vault_server" do
      match ← liftM (m := IO) verifyCliSubprocessFlow.toBaseIO with
      | .ok () => pure ()
      | .error err => fail (toString err)

end PasswordManagerTest.CliE2E
