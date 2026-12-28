import LSpec
import BiscuitDocs

/-!
# Live CLI subprocess end-to-end tests for `docshare_server` and `docshare_cli`

Spawns the real compiled `docshare_server` binary in both issuer and `--verifier-only` modes on
ephemeral localhost ports backed by a shared temporary SQLite database, polls `/health` with a
bounded 10ms libuv timer (zero sleeps), and exercises online + offline `docshare_cli` commands
including attenuation, sealing, inspection, and cascading revocation across servers.
-/

namespace BiscuitDocsTest.CliE2E

open LSpec PolyFunServer.Http

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length ≥ 2

private def cleanupPaths (paths : List System.FilePath) : IO Unit := do
  for path in paths do
    try if ← path.pathExists then IO.FS.removeFile path catch _ => pure ()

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
    (child : IO.Process.Child cfg) (name : String) (port : UInt16)
    (maxPolls : Nat := 500) : IO Unit := do
  let probeCfg : ClientConfig :=
    { ClientConfig.loopback port with
      connectTimeoutMs := some 250, readTimeoutMs := some 500, requestTimeoutMs := some 500 }
  for i in [0:maxPolls] do
    if let some code ← child.tryWait then
      throw (IO.userError s!"{name} exited prematurely with code {code}")
    match ← sendHttpRequest probeCfg ⟨.get, ["health"], [], [], .empty, none⟩ with
    | .ok resp => if resp.status.toCode == 200 then return ()
    | .error _ => pure ()
    if i + 1 < maxPolls then sleepTimerMs 10
  if let some code ← child.tryWait then
    throw (IO.userError s!"{name} exited prematurely with code {code}")
  throw (IO.userError s!"{name} did not become healthy on port {port}")

private def locateBins : IO (System.FilePath × System.FilePath) := do
  let dir ← IO.appDir
  let srv := dir / "docshare_server"
  let cli := dir / "docshare_cli"
  if !(← srv.pathExists) then
    throw (IO.userError s!"missing binary {srv}; run lake build first")
  if !(← cli.pathExists) then
    throw (IO.userError s!"missing binary {cli}; run lake build first")
  pure (srv, cli)

private def runCli (cli : System.FilePath) (args : Array String)
    (expectOk : Bool := true) (mustContain? : Option String := none) : IO String := do
  let out ← IO.Process.output { cmd := cli.toString, args }
  if expectOk && out.exitCode != 0 then
    throw (IO.userError s!"docshare_cli {args} failed ({out.exitCode}): {out.stderr}{out.stdout}")
  if !expectOk && out.exitCode == 0 then
    throw (IO.userError s!"docshare_cli {args} unexpectedly succeeded: {out.stdout}")
  if let some needle := mustContain? then
    let stream := if expectOk then out.stdout else out.stderr
    if !hasSubstr stream needle then
      throw (IO.userError s!"docshare_cli {args} output missing '{needle}': {stream}")
  pure out.stdout.trimAscii.toString

private def verifyServerFlags (srvBin : System.FilePath) : IO Unit := do
  let routes ← IO.Process.output { cmd := srvBin.toString, args := #["--print-routes"] }
  if routes.exitCode != 0 || !hasSubstr routes.stdout "/auth/delegate" then
    throw (IO.userError s!"--print-routes failed ({routes.exitCode}): {routes.stdout}")
  let mmd ← IO.Process.output { cmd := srvBin.toString, args := #["--print-mermaid"] }
  if mmd.exitCode != 0 || !hasSubstr mmd.stdout "stateDiagram-v2" then
    throw (IO.userError s!"--print-mermaid failed ({mmd.exitCode}): {mmd.stdout}")
  let bad ← IO.Process.output
    { cmd := srvBin.toString, args := #["--verifier-only"]
      env := #[("DOCSHARE_SECRET_KEY", none)] }
  if bad.exitCode != 2 then
    throw (IO.userError s!"expected --verifier-only missing key exit 2, got {bad.exitCode}")

private def exerciseOfflineAndOnline (cli : System.FilePath) (portMain : UInt16)
    (tmpPk tmpTok tmpChild tmpRo tmpDoc tmpSealed : System.FilePath) : IO String := do
  let base : Array String := #["--port", toString portMain, "--token-file", tmpTok.toString]
  let _ ← runCli cli (#["health"] ++ base) (mustContain? := some "ok")
  let _ ← runCli cli (#["public-keys", "--save", tmpPk.toString] ++ base)
  let pkFlags : Array String := #["--pubkey-file", tmpPk.toString]
  let _ ← runCli cli (#["register", "alice", "alice-pass!"] ++ base)
  let _ ← runCli cli (#["login", "alice", "alice-pass!"] ++ base)
  let _ ← runCli cli (#["create", "Spec", "v1 body"] ++ base ++ pkFlags)
    (mustContain? := some "created #1")
  let _ ← runCli cli (#["get", "1"] ++ base ++ pkFlags) (mustContain? := some "v1 body")
  let _ ← runCli cli (#["delegate", tmpChild.toString] ++ base ++ pkFlags)
  let _ ← runCli cli (#["attenuate-readonly", tmpChild.toString, tmpRo.toString] ++ pkFlags)
  let _ ← runCli cli (#["attenuate-doc", "1", tmpRo.toString, tmpDoc.toString] ++ pkFlags)
  let _ ← runCli cli (#["seal", tmpDoc.toString, tmpSealed.toString] ++ pkFlags)
  let _ ← runCli cli (#["inspect", tmpSealed.toString] ++ pkFlags)
    (mustContain? := some "sealed    : true")
  let sealedBase : Array String :=
    #["--port", toString portMain, "--token-file", tmpSealed.toString] ++ pkFlags
  let _ ← runCli cli (#["get", "1"] ++ sealedBase) (mustContain? := some "v1 body")
  let _ ← runCli cli (#["create", "Blocked", "nope"] ++ sealedBase) (expectOk := false)
    (mustContain? := some "forbidden")
  let firstKeyLine := ((← IO.FS.readFile tmpPk).splitOn "\n").headD "" |>.trimAscii.toString
  if firstKeyLine.isEmpty then throw (IO.userError "saved public key file is empty")
  pure firstKeyLine

private def verifyVerifierAndRevocation (srvBin cli : System.FilePath) (portMain : UInt16)
    (dbPath tmpPk tmpTok tmpChild tmpSealed : System.FilePath)
    (activePkSpec : String) : IO Unit := do
  let portVer ← reserveEphemeralPort
  let verChild ← IO.Process.spawn
    { cmd := srvBin.toString
      args := #["--verifier-only", "--port", toString portVer,
                "--db", dbPath.toString, "--public-key", activePkSpec]
      env := #[("DOCSHARE_SECRET_KEY", none)]
      stdin := .null, stdout := .null, stderr := .null }
  try
    waitForHealth verChild "docshare_server (verifier)" portVer
    let pkFlags : Array String := #["--pubkey-file", tmpPk.toString]
    let verSealed := #["--port", toString portVer, "--token-file", tmpSealed.toString] ++ pkFlags
    let verPrimary := #["--port", toString portMain, "--token-file", tmpChild.toString] ++ pkFlags
    let verAlice := #["--port", toString portVer, "--token-file", tmpTok.toString] ++ pkFlags
    let _ ← runCli cli (#["get", "1"] ++ verSealed) (mustContain? := some "v1 body")
    let _ ← runCli cli (#["logout"] ++ verPrimary)
    let _ ← runCli cli (#["get", "1"] ++ verSealed) (expectOk := false)
      (mustContain? := some "replayed")
    let _ ← runCli cli (#["get", "1"] ++ verAlice) (mustContain? := some "v1 body")
  finally
    try verChild.kill catch _ => pure ()
    try let _ ← verChild.wait catch _ => pure ()

private def verifyCliSubprocessFlow : IO Unit := do
  let (srvBin, cliBin) ← locateBins
  verifyServerFlags srvBin
  let portMain ← reserveEphemeralPort
  let tag := PolyFunServer.Schema.base64UrlEncode (← IO.getRandomBytes 8)
  let base := s!"/tmp/polyfun-docs-cli-e2e-{tag}"
  let dbPath : System.FilePath := s!"{base}.db"
  let tmpPk : System.FilePath := s!"{base}.pub"
  let tmpTok : System.FilePath := s!"{base}.tok"
  let tmpChild : System.FilePath := s!"{base}.child"
  let tmpRo : System.FilePath := s!"{base}.ro"
  let tmpDoc : System.FilePath := s!"{base}.doc"
  let tmpSealed : System.FilePath := s!"{base}.sealed"
  let srvChild ← IO.Process.spawn
    { cmd := srvBin.toString
      args := #["--port", toString portMain, "--db", dbPath.toString, "--ephemeral-key"]
      env := #[("DOCSHARE_SECRET_KEY", none)]
      stdin := .null, stdout := .null, stderr := .null }
  try
    waitForHealth srvChild "docshare_server" portMain
    let pkSpec ← exerciseOfflineAndOnline cliBin portMain
      tmpPk tmpTok tmpChild tmpRo tmpDoc tmpSealed
    verifyVerifierAndRevocation srvBin cliBin portMain dbPath tmpPk tmpTok tmpChild tmpSealed pkSpec
  finally
    try srvChild.kill catch _ => pure ()
    try let _ ← srvChild.wait catch _ => pure ()
    cleanupPaths [dbPath, s!"{dbPath}-wal", s!"{dbPath}-shm",
      tmpPk, tmpTok, tmpChild, tmpRo, tmpDoc, tmpSealed]

/-- `LSpec` live subprocess CLI end-to-end test suite for `BiscuitDocs`. -/
def spec : Spec :=
  describe "CLI subprocess E2E" do
    it "completes online/offline docshare_cli, verifier-only, and cascading revocation flows" do
      match ← liftM (m := IO) verifyCliSubprocessFlow.toBaseIO with
      | .ok () => pure ()
      | .error err => fail (toString err)

end BiscuitDocsTest.CliE2E
