import Cli
import BiscuitDocs

/-!
# `docshare_cli` executable

Interactive CLI built on `Cli` v4.37.0 demonstrating both:
* **Online workspace commands**: `health`, `public-keys`, `register`, `login`, `delegate`,
  `logout`, `list`, `create`, `get`, `update`, `delete`.
* **Offline Biscuit commands** (zero network calls, public-key-only):
  `attenuate-readonly`, `attenuate-doc`, `attenuate-expires`, `attenuate-datalog`, `seal`,
  `inspect`.
-/

open Cli PolyFunServer.Schema PolyFunServer.Http PolyFunServer.Biscuit BiscuitDocs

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

private structure CliOpts where
  host : String := "127.0.0.1"
  port : UInt16 := 8090
  tokenFile : System.FilePath := ".docshare.token"
  pubkeySpec? : Option String := none
  pubkeyFile? : Option System.FilePath := none

private def loadOpts (p : Parsed) : Except String CliOpts := do
  let host ← flagOr p "host" "127.0.0.1"
  let portNat ← flagOr p "port" 8090
  if portNat == 0 || portNat > 65535 then
    throw s!"--port must be between 1 and 65535 (got {portNat})"
  let tokenFile ← flagOr p "token-file" ".docshare.token"
  let pubkeySpec? ← optFlag? (α := String) p "pubkey"
  let pubkeyFile? := (← optFlag? (α := String) p "pubkey-file").map System.FilePath.mk
  pure { host, port := UInt16.ofNat portNat, tokenFile, pubkeySpec?, pubkeyFile? }

private def withOpts (p : Parsed) (f : CliOpts → IO UInt32) : IO UInt32 := do
  match loadOpts p with
  | .error e =>
    IO.eprintln s!"docshare_cli: {e}"
    return 2
  | .ok o =>
    try
      f o
    catch err =>
      IO.eprintln s!"docshare_cli: {err}"
      return 1

private def mkClient (o : CliOpts) : IO DocShareClient :=
  match parseHostAddr o.host with
  | .ok ip =>
    let cfg : ClientConfig :=
      { host := ip, port := o.port, hostHeader := some s!"{o.host}:{o.port}" }
    pure { http := HttpClient.ofConfig cfg }
  | .error e => throw (IO.userError e)

private def loadToken (path : System.FilePath) : IO BiscuitToken := do
  let txt := (← IO.FS.readFile path).trimAscii.toString
  match BiscuitToken.ofText txt with
  | .ok tok => pure tok
  | .error e => throw (IO.userError s!"invalid token in {path}: {reprStr e}")

/-- Atomically write `content` to `path` using a random temp suffix and cleanup on failure. -/
private def writeAtomicFile (path : System.FilePath) (content : String)
    (ownerOnly : Bool := false) : IO Unit := do
  let tag := base64UrlEncode (← IO.getRandomBytes 8)
  let tmpPath : System.FilePath := s!"{path.toString}.tmp.{tag}"
  try
    IO.FS.writeFile tmpPath ""
    if ownerOnly then
      IO.setAccessRights tmpPath { user := { read := true, write := true } }
    IO.FS.writeFile tmpPath content
    IO.FS.rename tmpPath path
  catch err =>
    try
      if ← tmpPath.pathExists then IO.FS.removeFile tmpPath
    catch _ => pure ()
    throw err

private def saveToken (path : System.FilePath) (tok : BiscuitToken) : IO Unit :=
  writeAtomicFile path tok.toText (ownerOnly := true)

private def loadPubKeyRing (o : CliOpts) : IO BiscuitPublicKeyRing := do
  if o.pubkeySpec?.isSome && o.pubkeyFile?.isSome then
    throw (IO.userError "pass only one of --pubkey or --pubkey-file, not both")
  if let some spec := o.pubkeySpec? then
    match parsePublicKeySpec spec with
    | .ok (kid, pk) => return BiscuitPublicKeyRing.single pk kid
    | .error e => throw (IO.userError e)
  if let some path := o.pubkeyFile? then
    let lines := (← IO.FS.readFile path).splitOn "\n"
      |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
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

private def loadSession (o : CliOpts) : IO (BiscuitToken × String × Role) := do
  let tok ← loadToken o.tokenFile
  let pkRing ← if o.pubkeySpec?.isSome || o.pubkeyFile?.isSome then
    loadPubKeyRing o
  else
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

private def withOnline (p : Parsed) (f : CliOpts → DocShareClient → IO UInt32) : IO UInt32 :=
  withOpts p fun o ↦ do f o (← mkClient o)

private def withSession (p : Parsed)
    (f : CliOpts → DocShareClient → BiscuitToken → String → Role → IO UInt32) : IO UInt32 :=
  withOpts p fun o ↦ do
    let (tok, uid, role) ← loadSession o
    f o (← mkClient o) tok uid role

private def runHealth (p : Parsed) : IO UInt32 :=
  withOnline p fun _ c ↦ do
    match ← c.health with
    | .ok txt => IO.println txt.text; return 0
    | .error e => IO.eprintln (reprStr e); return 1

private def runPublicKeys (p : Parsed) : IO UInt32 :=
  withOnline p fun _ c ↦ do
    match ← c.fetchPublicKeys with
    | .error e => IO.eprintln (reprStr e); return 1
    | .ok resp =>
      match ofPublicKeyRingResp resp with
      | .error e => IO.eprintln e; return 1
      | .ok kr =>
        let activeLine := formatPublicKeySpec kr.activeKid kr.activeKey
        match optFlag? (α := String) p "save" with
        | .error e => IO.eprintln e; return 2
        | .ok none => IO.println activeLine; return 0
        | .ok (some path) =>
          let retiredLines := kr.retiredKeys.map fun (kid, pk) ↦ formatPublicKeySpec kid pk
          let content := String.intercalate "\n" (activeLine :: retiredLines) ++ "\n"
          writeAtomicFile path content
          IO.println s!"saved public key ring ({1 + retiredLines.length} key(s)) to {path}"
          return 0

private def runRegister (p : Parsed) : IO UInt32 :=
  withOnline p fun _ c ↦ do
    let .ok (u, pw) := (do pure (← reqArg (α := String) p "user", ← reqArg p "password"))
      | IO.eprintln "invalid arguments"; return 2
    match ← c.register ⟨u, pw⟩ with
    | .ok (.ok r) => IO.println s!"registered {r.userId} ({reprStr r.role})"; return 0
    | .ok (.error e) => IO.eprintln s!"register error: {reprStr e}"; return 1
    | .error e => IO.eprintln (reprStr e); return 1

private def runLogin (p : Parsed) : IO UInt32 :=
  withOnline p fun o c ↦ do
    let .ok (u, pw) := (do pure (← reqArg (α := String) p "user", ← reqArg p "password"))
      | IO.eprintln "invalid arguments"; return 2
    match ← c.login ⟨u, pw⟩ with
    | .ok (.ok r, some tok) =>
      saveToken o.tokenFile tok
      IO.println s!"logged in as {r.userId} ({reprStr r.role}); saved token to {o.tokenFile}"
      return 0
    | .ok (.error e, _) => IO.eprintln s!"login error: {reprStr e}"; return 1
    | .ok (.ok _, none) => IO.eprintln "server did not return a session token"; return 1
    | .error e => IO.eprintln (reprStr e); return 1

private def runDelegate (p : Parsed) : IO UInt32 :=
  withSession p fun _ c tok uid role ↦ do
    let .ok outPath := reqArg (α := String) p "outToken"
      | IO.eprintln "missing <outToken>"; return 2
    match ← c.delegate tok uid role with
    | .ok (r, some child) =>
      saveToken outPath child
      IO.println s!"minted child Biscuit for {r.userId} ({reprStr r.role}) -> {outPath}"
      return 0
    | .ok (_, none) => IO.eprintln "server did not return child token"; return 1
    | .error e => IO.eprintln (reprStr e); return 1

private def runLogout (p : Parsed) : IO UInt32 :=
  withSession p fun o c tok uid role ↦ do
    match ← c.logout tok uid role with
    | .ok _ =>
      let removed ← try IO.FS.removeFile o.tokenFile; pure true catch _ => pure false
      let note := if removed then s!", removed {o.tokenFile}" else ""
      IO.println s!"logged out (token nullifier burned{note})"; return 0
    | .error e => IO.eprintln (reprStr e); return 1

private def runList (p : Parsed) : IO UInt32 :=
  withSession p fun _ c tok uid role ↦ do
    match ← c.listDocs tok uid role with
    | .ok ⟨rows, _⟩ =>
      for d in rows do IO.println s!"#{d.id} v{d.version} [{d.owner}] {d.title}"
      return 0
    | .error e => IO.eprintln (reprStr e); return 1

private def runCreate (p : Parsed) : IO UInt32 :=
  withSession p fun _ c tok uid role ↦ do
    let .ok (t, b) := (do pure (← reqArg (α := String) p "title", ← reqArg p "body"))
      | IO.eprintln "invalid arguments"; return 2
    match ← c.createDoc tok uid role ⟨t, b⟩ with
    | .ok (.ok ⟨d, _⟩) => IO.println s!"created #{d.id} v{d.version}: {d.title}"; return 0
    | .ok (.error e) => IO.eprintln s!"create error: {reprStr e}"; return 1
    | .error e => IO.eprintln (reprStr e); return 1

private def runGet (p : Parsed) : IO UInt32 :=
  withSession p fun _ c tok uid role ↦ do
    let .ok docId := reqArg (α := Nat) p "docId" | IO.eprintln "invalid <docId>"; return 2
    match ← c.getDoc tok uid role docId with
    | .ok (.ok ⟨d, _⟩) =>
      IO.println s!"#{d.id} v{d.version} [{d.owner}] {d.title}\n{d.body}"; return 0
    | .ok (.error e) => IO.eprintln s!"get error: {reprStr e}"; return 1
    | .error e => IO.eprintln (reprStr e); return 1

private def runUpdate (p : Parsed) : IO UInt32 :=
  withSession p fun _ c tok uid role ↦ do
    let parsed := do
      pure (← reqArg (α := Nat) p "docId", ← reqArg (α := Nat) p "version",
        ← reqArg (α := String) p "title", ← reqArg (α := String) p "body")
    let .ok (id, ver, title, body) := parsed | IO.eprintln "invalid arguments"; return 2
    match ← c.updateDoc tok uid role id ⟨title, body, ver⟩ with
    | .ok (.ok ⟨d, _⟩) => IO.println s!"updated #{d.id} v{d.version}: {d.title}"; return 0
    | .ok (.error e) => IO.eprintln s!"update error: {reprStr e}"; return 1
    | .error e => IO.eprintln (reprStr e); return 1

private def runDelete (p : Parsed) : IO UInt32 :=
  withSession p fun _ c tok uid role ↦ do
    let .ok docId := reqArg (α := Nat) p "docId" | IO.eprintln "invalid <docId>"; return 2
    match ← c.deleteDoc tok uid role docId with
    | .ok (.ok ()) => IO.println s!"deleted #{docId}"; return 0
    | .ok (.error e) => IO.eprintln s!"delete error: {reprStr e}"; return 1
    | .error e => IO.eprintln (reprStr e); return 1

private def runOfflineTransform (p : Parsed) (label : String)
    (fn : BiscuitPublicKeyRing → BiscuitToken → IO (Except String BiscuitToken)) : IO UInt32 :=
  withOpts p fun o ↦ do
    let .ok (inPath, outPath) :=
      (do pure (← reqArg (α := String) p "inToken", ← reqArg (α := String) p "outToken"))
      | IO.eprintln "invalid arguments"; return 2
    let pkRing ← loadPubKeyRing o
    let tok ← loadToken inPath
    match ← fn pkRing tok with
    | .ok tok' =>
      saveToken outPath tok'
      IO.println s!"{label} saved to {outPath}"; return 0
    | .error e => IO.eprintln e; return 1

private def runAttenuateReadOnly (p : Parsed) : IO UInt32 :=
  runOfflineTransform p "offline read-only attenuation" BiscuitDocs.attenuateReadOnly

private def runAttenuateDoc (p : Parsed) : IO UInt32 := do
  let .ok docId := reqArg (α := Nat) p "docId" | IO.eprintln "invalid <docId>"; return 2
  runOfflineTransform p s!"offline doc-{docId} attenuation"
    (fun pk tok ↦ attenuateDocId pk tok docId)

private def runAttenuateExpires (p : Parsed) : IO UInt32 := do
  let .ok dl := reqArg (α := Nat) p "deadline" | IO.eprintln "invalid <deadline>"; return 2
  runOfflineTransform p s!"offline expiry attenuation (<= {dl})"
    (fun pk tok ↦ BiscuitDocs.attenuateExpiresAt pk tok dl)

private def runAttenuateDatalog (p : Parsed) : IO UInt32 := do
  let .ok code := reqArg (α := String) p "code" | IO.eprintln "missing <code>"; return 2
  runOfflineTransform p "offline custom attenuation" (fun pk tok ↦ attenuateDatalog pk tok code)

private def runSeal (p : Parsed) : IO UInt32 :=
  runOfflineTransform p "sealed token" sealBiscuitToken

private def runInspect (p : Parsed) : IO UInt32 :=
  withOpts p fun o ↦ do
    let .ok path := reqArg (α := String) p "tokenFile"
      | IO.eprintln "missing <tokenFile>"; return 2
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

private def withSharedFlags (c : Cmd) : Cmd :=
  let flags : Array Cli.Flag :=
    #[ { longName := "host", description := "Server host or IP.", type := String }
     , { longName := "port", description := "Server TCP port (1..65535).", type := Nat }
     , { longName := "token-file", description := "Token file path.", type := String }
     , { longName := "pubkey", description := "Public key '<id>:<b64url>'.", type := String }
     , { longName := "pubkey-file", description := "Public key ring file path.", type := String } ]
  let m := { c.meta with flags := c.meta.flags ++ flags }
  let ext : Extension := defaultValues!
    #[("host", "127.0.0.1"), ("port", "8090"), ("token-file", ".docshare.token")]
  let ext := c.extension?.map (ext.then ·) |>.getD ext
  Cmd.init m c.run c.subCmds (some ext)

private def healthCmd := withSharedFlags `[Cli| health VIA runHealth; "Check server health." ]
private def publicKeysCmd := withSharedFlags `[Cli|
  "public-keys" VIA runPublicKeys; "Fetch active and retired Ed25519 public keys."
  FLAGS:
    save : String; "Save public key ring to the given file path."
]
private def registerCmd := withSharedFlags `[Cli|
  register VIA runRegister; "Register a new account."
  ARGS:
    user : String; "Unique username."
    password : String; "Account password."
]
private def loginCmd := withSharedFlags `[Cli|
  login VIA runLogin; "Log in and store session Biscuit."
  ARGS:
    user : String; "Account username."
    password : String; "Account password."
]
private def delegateCmd := withSharedFlags `[Cli|
  delegate VIA runDelegate; "Mint a revocable child Biscuit."
  ARGS:
    outToken : String; "Output token file path."
]
private def logoutCmd := withSharedFlags `[Cli|
  logout VIA runLogout; "Revoke active token and remove local token file."
]
private def listCmd := withSharedFlags `[Cli| list VIA runList; "List document summaries." ]
private def createCmd := withSharedFlags `[Cli|
  create VIA runCreate; "Create a document."
  ARGS:
    title : String; "Document title."
    body : String; "Document body."
]
private def getCmd := withSharedFlags `[Cli|
  get VIA runGet; "Fetch a document by ID."
  ARGS:
    docId : Nat; "Document ID."
]
private def updateCmd := withSharedFlags `[Cli|
  update VIA runUpdate; "Update a document with optimistic locking."
  ARGS:
    docId : Nat; "Document ID."
    version : Nat; "Expected current version."
    title : String; "Updated title."
    body : String; "Updated body."
]
private def deleteCmd := withSharedFlags `[Cli|
  delete VIA runDelete; "Delete a document by ID."
  ARGS:
    docId : Nat; "Document ID."
]
private def attRoCmd := withSharedFlags `[Cli|
  "attenuate-readonly" VIA runAttenuateReadOnly; "Restrict token to read-only operations offline."
  ARGS:
    inToken : String; "Input token file."
    outToken : String; "Output token file."
]
private def attDocCmd := withSharedFlags `[Cli|
  "attenuate-doc" VIA runAttenuateDoc; "Restrict token to a single document ID offline."
  ARGS:
    docId : Nat; "Allowed document ID."
    inToken : String; "Input token file."
    outToken : String; "Output token file."
]
private def attExpCmd := withSharedFlags `[Cli|
  "attenuate-expires" VIA runAttenuateExpires; "Add offline Unix deadline check."
  ARGS:
    deadline : Nat; "Unix timestamp deadline."
    inToken : String; "Input token file."
    outToken : String; "Output token file."
]
private def attDlCmd := withSharedFlags `[Cli|
  "attenuate-datalog" VIA runAttenuateDatalog; "Append custom Datalog check offline."
  ARGS:
    code : String; "Datalog check code."
    inToken : String; "Input token file."
    outToken : String; "Output token file."
]
private def sealCmd := withSharedFlags `[Cli|
  "seal" VIA runSeal; "Seal token against further attenuation offline."
  ARGS:
    inToken : String; "Input token file."
    outToken : String; "Output token file."
]
private def inspectCmd := withSharedFlags `[Cli|
  inspect VIA runInspect; "Verify and inspect a token offline."
  ARGS:
    tokenFile : String; "Token file path."
]

private def docShareCliCmd : Cmd := `[Cli|
  docshare_cli NOOP; ["0.1.0"]
  "Online and offline Biscuit CLI client for docshare_server."
  SUBCOMMANDS:
    healthCmd; publicKeysCmd; registerCmd; loginCmd; delegateCmd; logoutCmd;
    listCmd; createCmd; getCmd; updateCmd; deleteCmd;
    attRoCmd; attDocCmd; attExpCmd; attDlCmd; sealCmd; inspectCmd
  EXTENSIONS:
    helpSubCommand
]

/-- Entrypoint for `docshare_cli`. -/
def main (args : List String) : IO UInt32 :=
  docShareCliCmd.validate args
