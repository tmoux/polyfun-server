import BiscuitDocs

/-!
# `docshare_cli` executable

Interactive CLI demonstrating both:
* **Online workspace commands**: `health`, `public-keys`, `register`, `login`, `delegate`,
  `logout`, `list`, `create`, `get`, `update`, `delete`.
* **Offline Biscuit commands** (zero network calls, public-key-only):
  `attenuate-readonly`, `attenuate-doc`, `attenuate-expires`, `attenuate-datalog`, `seal`,
  `inspect`.
-/

open PolyFunServer.Schema PolyFunServer.Biscuit BiscuitDocs

/-- Parsed CLI options for `docshare_cli`. -/
private structure CliOpts where
  host : String := "127.0.0.1"
  port : UInt16 := 8090
  tokenFile : System.FilePath := ".docshare.token"
  pubkeySpec? : Option String := none
  pubkeyFile? : Option System.FilePath := none

/-- Parse leading flags before the positional subcommand. -/
private def parseFlags : List String → CliOpts → Except String (CliOpts × List String)
  | "--host" :: v :: rest, o => parseFlags rest { o with host := v }
  | "--port" :: v :: rest, o =>
    match v.toNat? with
    | some p =>
      if p ≥ 1 && p ≤ 65535 then parseFlags rest { o with port := UInt16.ofNat p }
      else .error s!"port out of range (1..65535): {v}"
    | none => .error s!"invalid port: {v}"
  | "--token-file" :: v :: rest, o => parseFlags rest { o with tokenFile := v }
  | "--pubkey" :: v :: rest, o => parseFlags rest { o with pubkeySpec? := some v }
  | "--pubkey-file" :: v :: rest, o => parseFlags rest { o with pubkeyFile? := some v }
  | rest, o => .ok (o, rest)

/-- Build a `DocShareClient` from CLI options. -/
private def mkClient (o : CliOpts) : IO DocShareClient := do
  match parseIPv4 o.host with
  | .ok ip =>
    pure { http := { host := ip, port := o.port, hostHeader := some s!"{o.host}:{o.port}" } }
  | .error e => throw (IO.userError e)

/-- Load a `BiscuitToken` from `path`. -/
private def loadToken (path : System.FilePath) : IO BiscuitToken := do
  let txt := (← IO.FS.readFile path).trimAscii.toString
  match BiscuitToken.ofText txt with
  | .ok tok => pure tok
  | .error e => throw (IO.userError s!"invalid token in {path}: {reprStr e}")

/-- Save a `BiscuitToken` to `path` atomically with owner-only (`0600`) permissions
applied before token bytes are written. -/
private def saveToken (path : System.FilePath) (tok : BiscuitToken) : IO Unit := do
  let tmpPath : System.FilePath := s!"{path.toString}.tmp.{(← IO.monoNanosNow)}"
  IO.FS.writeFile tmpPath ""
  IO.setAccessRights tmpPath { user := { read := true, write := true } }
  IO.FS.writeFile tmpPath tok.toText
  IO.FS.rename tmpPath path

/-- Load a `BiscuitPublicKeyRing` from `--pubkey`, `--pubkey-file`, or fail with guidance. -/
private def loadPubKeyRing (o : CliOpts) : IO BiscuitPublicKeyRing := do
  if o.pubkeySpec?.isSome && o.pubkeyFile?.isSome then
    throw (IO.userError "pass only one of --pubkey or --pubkey-file, not both")
  if let some spec := o.pubkeySpec? then
    match parsePublicKeySpec spec with
    | .ok (kid, pk) => return BiscuitPublicKeyRing.single pk kid
    | .error e => throw (IO.userError e)
  if let some path := o.pubkeyFile? then
    let lines := (← IO.FS.readFile path).splitOn "\n"
      |>.map (·.trimAscii.toString)
      |>.filter (!·.isEmpty)
    match lines with
    | [] => throw (IO.userError s!"public key file is empty: {path}")
    | activeLine :: retiredLines =>
      let (actKid, actPk) ← match parsePublicKeySpec activeLine with
        | .ok p => pure p
        | .error e => throw (IO.userError e)
      let retired ← match retiredLines.mapM parsePublicKeySpec with
        | .ok rs => pure rs
        | .error e => throw (IO.userError e)
      match checkDistinctKeyIds actKid (retired.map Prod.fst) with
      | .ok () => return ⟨actKid, actPk, retired⟩
      | .error e => throw (IO.userError e)
  throw (IO.userError "offline command requires --pubkey <id>:<b64url> or --pubkey-file <path>")

/-- Load `(tok, uid, role)` from `o.tokenFile` using `pkRing` (verifying offline). -/
private def loadSession (o : CliOpts) : IO (BiscuitToken × String × Role) := do
  let tok ← loadToken o.tokenFile
  let pkRing ← match o.pubkeySpec?.isSome || o.pubkeyFile?.isSome with
    | true => loadPubKeyRing o
    | false =>
      IO.eprintln ("WARNING: no --pubkey/--pubkey-file supplied; fetching unpinned public key " ++
        "over plaintext HTTP.")
      let c ← mkClient o
      match ← c.fetchPublicKeys with
      | .error e => throw (IO.userError s!"failed to fetch public keys: {reprStr e}")
      | .ok resp =>
        match ofPublicKeyRingResp resp with
        | .ok kr => pure kr
        | .error e => throw (IO.userError e)
  match inspectBiscuitToken pkRing tok with
  | .error e => throw (IO.userError s!"failed to inspect token: {e}")
  | .ok info =>
    match info.claims.state with
    | .active uid role => pure (tok, uid, role)
    | other => throw (IO.userError s!"token is not in active state: {reprStr other}")

/-- Print CLI usage guide. -/
private def printUsage : IO Unit :=
  IO.println <| String.intercalate "\n"
    [ "Usage: docshare_cli [flags] <command> [args...]"
    , "Flags:"
    , "  --host HOST            Server host (default: 127.0.0.1)"
    , "  --port PORT            Server port (default: 8090)"
    , "  --token-file PATH      Token file path (default: .docshare.token)"
    , "  --pubkey SPEC          Public key '<id>:<b64url>' for offline commands"
    , "  --pubkey-file PATH     File with active key line and optional retired lines"
    , "Online commands:"
    , "  health"
    , "  public-keys [--save PATH]"
    , "  register <username> <password>"
    , "  login <username> <password>"
    , "  delegate <out-token-file>"
    , "  logout"
    , "  list"
    , "  create <title> <body>"
    , "  get <doc-id>"
    , "  update <doc-id> <expected-version> <title> <body>"
    , "  delete <doc-id>"
    , "Offline Biscuit commands (zero network calls, public-key-only):"
    , "  attenuate-readonly <in-token> <out-token>"
    , "  attenuate-doc <doc-id> <in-token> <out-token>"
    , "  attenuate-expires <unix-deadline> <in-token> <out-token>"
    , "  attenuate-datalog <datalog-code> <in-token> <out-token>"
    , "  seal <in-token> <out-token>"
    , "  inspect <token-file>" ]

/-- Entrypoint for `docshare_cli`. -/
def main (args : List String) : IO UInt32 := do
  let (o, cmd) ← match parseFlags args {} with
    | .ok pair => pure pair
    | .error e =>
      IO.eprintln e
      return 1
  match cmd with
  | [] | ["help"] | ["--help"] =>
    printUsage
    return 0
  | ["health"] =>
    let c ← mkClient o
    match ← c.health with
    | .ok txt => IO.println txt.text; return 0
    | .error e => IO.eprintln (reprStr e); return 1
  | ["public-keys"] =>
    let c ← mkClient o
    match ← c.fetchPublicKeys with
    | .ok resp =>
      match ofPublicKeyRingResp resp with
      | .error e => IO.eprintln e; return 1
      | .ok kr =>
        IO.println (formatPublicKeySpec kr.activeKid kr.activeKey)
        return 0
    | .error e => IO.eprintln (reprStr e); return 1
  | ["public-keys", "--save", path] =>
    let c ← mkClient o
    match ← c.fetchPublicKeys with
    | .ok resp =>
      match ofPublicKeyRingResp resp with
      | .error e => IO.eprintln e; return 1
      | .ok kr =>
        let activeLine := formatPublicKeySpec kr.activeKid kr.activeKey
        let retiredLines := kr.retiredKeys.map fun (kid, pk) ↦ formatPublicKeySpec kid pk
        let content := String.intercalate "\n" (activeLine :: retiredLines) ++ "\n"
        let tmpPath : System.FilePath := s!"{path}.tmp.{(← IO.monoNanosNow)}"
        IO.FS.writeFile tmpPath content
        IO.FS.rename tmpPath path
        IO.println s!"saved public key ring ({1 + retiredLines.length} key(s)) to {path}"
        return 0
    | .error e => IO.eprintln (reprStr e); return 1
  | ["register", user, pass] =>
    let c ← mkClient o
    match ← c.register ⟨user, pass⟩ with
    | .ok (.ok r) => IO.println s!"registered {r.userId} ({reprStr r.role})"; return 0
    | .ok (.error e) => IO.eprintln s!"register error: {reprStr e}"; return 1
    | .error e => IO.eprintln (reprStr e); return 1
  | ["login", user, pass] =>
    let c ← mkClient o
    match ← c.login ⟨user, pass⟩ with
    | .ok (.ok r, some tok) =>
      saveToken o.tokenFile tok
      IO.println s!"logged in as {r.userId} ({reprStr r.role}); saved token to {o.tokenFile}"
      return 0
    | .ok (.error e, _) => IO.eprintln s!"login error: {reprStr e}"; return 1
    | .ok (.ok _, none) => IO.eprintln "server did not return a session token"; return 1
    | .error e => IO.eprintln (reprStr e); return 1
  | ["delegate", outPath] =>
    let (tok, uid, role) ← loadSession o
    let c ← mkClient o
    match ← c.delegate tok uid role with
    | .ok (r, some child) =>
      saveToken outPath child
      IO.println s!"minted child Biscuit for {r.userId} ({reprStr r.role}) -> {outPath}"
      return 0
    | .ok (_, none) => IO.eprintln "server did not return child token"; return 1
    | .error e => IO.eprintln (reprStr e); return 1
  | ["logout"] =>
    let (tok, uid, role) ← loadSession o
    let c ← mkClient o
    match ← c.logout tok uid role with
    | .ok _ =>
      let removed ←
        try
          IO.FS.removeFile o.tokenFile
          pure true
        catch _ =>
          pure false
      let note := if removed then s!", removed {o.tokenFile}" else ""
      IO.println s!"logged out (token nullifier burned{note})"; return 0
    | .error e => IO.eprintln (reprStr e); return 1
  | ["list"] =>
    let (tok, uid, role) ← loadSession o
    let c ← mkClient o
    match ← c.listDocs tok uid role with
    | .ok ⟨rows, _⟩ =>
      for d in rows do
        IO.println s!"#{d.id} v{d.version} [{d.owner}] {d.title}"
      return 0
    | .error e => IO.eprintln (reprStr e); return 1
  | ["create", title, body] =>
    let (tok, uid, role) ← loadSession o
    let c ← mkClient o
    match ← c.createDoc tok uid role ⟨title, body⟩ with
    | .ok (.ok ⟨d, _⟩) => IO.println s!"created #{d.id} v{d.version}: {d.title}"; return 0
    | .ok (.error e) => IO.eprintln s!"create error: {reprStr e}"; return 1
    | .error e => IO.eprintln (reprStr e); return 1
  | ["get", idStr] =>
    let some docId := idStr.toNat? | IO.eprintln s!"invalid doc-id: {idStr}"; return 1
    let (tok, uid, role) ← loadSession o
    let c ← mkClient o
    match ← c.getDoc tok uid role docId with
    | .ok (.ok ⟨d, _⟩) =>
      IO.println s!"#{d.id} v{d.version} [{d.owner}] {d.title}\n{d.body}"
      return 0
    | .ok (.error e) => IO.eprintln s!"get error: {reprStr e}"; return 1
    | .error e => IO.eprintln (reprStr e); return 1
  | ["update", idStr, verStr, title, body] =>
    let some docId := idStr.toNat? | IO.eprintln s!"invalid doc-id: {idStr}"; return 1
    let some expVer := verStr.toNat? | IO.eprintln s!"invalid version: {verStr}"; return 1
    let (tok, uid, role) ← loadSession o
    let c ← mkClient o
    match ← c.updateDoc tok uid role docId ⟨title, body, expVer⟩ with
    | .ok (.ok ⟨d, _⟩) => IO.println s!"updated #{d.id} v{d.version}: {d.title}"; return 0
    | .ok (.error e) => IO.eprintln s!"update error: {reprStr e}"; return 1
    | .error e => IO.eprintln (reprStr e); return 1
  | ["delete", idStr] =>
    let some docId := idStr.toNat? | IO.eprintln s!"invalid doc-id: {idStr}"; return 1
    let (tok, uid, role) ← loadSession o
    let c ← mkClient o
    match ← c.deleteDoc tok uid role docId with
    | .ok (.ok ()) => IO.println s!"deleted #{docId}"; return 0
    | .ok (.error e) => IO.eprintln s!"delete error: {reprStr e}"; return 1
    | .error e => IO.eprintln (reprStr e); return 1
  | ["attenuate-readonly", inPath, outPath] =>
    let pkRing ← loadPubKeyRing o
    let tok ← loadToken inPath
    match ← BiscuitDocs.attenuateReadOnly pkRing tok with
    | .ok tok' =>
      saveToken outPath tok'
      IO.println s!"offline read-only attenuation saved to {outPath}"
      return 0
    | .error e => IO.eprintln e; return 1
  | ["attenuate-doc", idStr, inPath, outPath] =>
    let some docId := idStr.toNat? | IO.eprintln s!"invalid doc-id: {idStr}"; return 1
    let pkRing ← loadPubKeyRing o
    let tok ← loadToken inPath
    match ← attenuateDocId pkRing tok docId with
    | .ok tok' =>
      saveToken outPath tok'
      IO.println s!"offline doc-{docId} attenuation saved to {outPath}"
      return 0
    | .error e => IO.eprintln e; return 1
  | ["attenuate-expires", dlStr, inPath, outPath] =>
    let some dl := dlStr.toNat? | IO.eprintln s!"invalid deadline: {dlStr}"; return 1
    let pkRing ← loadPubKeyRing o
    let tok ← loadToken inPath
    match ← BiscuitDocs.attenuateExpiresAt pkRing tok dl with
    | .ok tok' =>
      saveToken outPath tok'
      IO.println s!"offline expiry attenuation (<= {dl}) saved to {outPath}"
      return 0
    | .error e => IO.eprintln e; return 1
  | ["attenuate-datalog", code, inPath, outPath] =>
    let pkRing ← loadPubKeyRing o
    let tok ← loadToken inPath
    match ← attenuateDatalog pkRing tok code with
    | .ok tok' =>
      saveToken outPath tok'
      IO.println s!"offline custom attenuation saved to {outPath}"
      return 0
    | .error e => IO.eprintln e; return 1
  | ["seal", inPath, outPath] =>
    let pkRing ← loadPubKeyRing o
    let tok ← loadToken inPath
    match ← sealBiscuitToken pkRing tok with
    | .ok tok' =>
      saveToken outPath tok'
      IO.println s!"sealed token saved to {outPath}"
      return 0
    | .error e => IO.eprintln e; return 1
  | ["inspect", path] =>
    let pkRing ← loadPubKeyRing o
    let tok ← loadToken path
    match inspectBiscuitToken pkRing tok with
    | .ok info =>
      IO.println s!"rootKeyId : {reprStr info.rootKeyId}"
      IO.println s!"blocks    : {info.blockCount}"
      IO.println s!"sealed    : {info.isSealed}"
      IO.println s!"state     : {reprStr info.claims.state}"
      IO.println s!"tokenId   : {info.claims.id}"
      IO.println s!"expiresAt : {reprStr info.claims.exp}"
      return 0
    | .error e => IO.eprintln e; return 1
  | _ =>
    IO.eprintln "invalid command or arguments"
    printUsage
    return 1
