import Cli
import BiscuitDocs
/-! # `docshare_cli` executable built on `Cli` v4.37.0 (online + offline Biscuit commands). -/
open Cli PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth
open PolyFunServer.Http PolyFunServer.Biscuit BiscuitDocs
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
private structure CliOpts where
  host : String := "127.0.0.1"
  port : UInt16 := 8090
  tokenFile : System.FilePath := ".docshare.token"
  pubkeySpec? : Option String := none
  pubkeyFile? : Option System.FilePath := none
private def loadOpts (p : Parsed) : Except String CliOpts := do
  let host ← flagOr p "host" "127.0.0.1"
  let portNat ← flagOr p "port" 8090
  if portNat == 0 || portNat > 65535 then throw s!"--port must be 1..65535 (got {portNat})"
  pure { host, port := UInt16.ofNat portNat
         tokenFile := ← flagOr p "token-file" ".docshare.token"
         pubkeySpec? := ← optFlag? p "pubkey"
         pubkeyFile? := (← optFlag? (α := String) p "pubkey-file").map System.FilePath.mk }
private def withOpts (p : Parsed) (f : CliOpts → IO UInt32) : IO UInt32 :=
  match loadOpts p with
  | .error e => do IO.eprintln s!"docshare_cli: {e}"; return 2
  | .ok o => try f o catch err => do IO.eprintln s!"docshare_cli: {err}"; return 1
private def withParsed {α : Type} (r : Except String α) (f : α → IO UInt32) : IO UInt32 :=
  match r with | .ok v => f v | .error msg => do IO.eprintln msg; return 2
private abbrev DocShareSessionClient : Type := DocShareService.SessionClient BiscuitToken
private def tokenStore (path : System.FilePath) : SessionStore IO BiscuitToken :=
  SessionStore.atomicFile path TokenTextCodec.biscuitToken
private def mkClient (o : CliOpts) (store := tokenStore o.tokenFile) : IO DocShareSessionClient :=
  match ClientConfig.parseHostAddr o.host with
  | .ok ip =>
    let cfg : ClientConfig := { host := ip, port := o.port, hostHeader := s!"{o.host}:{o.port}" }
    pure (DocShareService.sessionClient TokenTextCodec.biscuitToken store (HttpClient.ofConfig cfg))
  | .error e => throw (IO.userError e)
private def loadToken (path : System.FilePath) : IO BiscuitToken := do
  match ← (tokenStore path).load with
  | some tok => pure tok | none => throw (IO.userError s!"no token file found at {path}")
private def loadPubKeyRing (o : CliOpts) : IO BiscuitPublicKeyRing := do
  if o.pubkeySpec?.isSome && o.pubkeyFile?.isSome then
    throw (IO.userError "pass only one of --pubkey or --pubkey-file, not both")
  if let some spec := o.pubkeySpec? then
    let (kid, pk) ← IO.ofExcept ((parsePublicKeySpec spec).mapError IO.userError)
    return GenericKeyRing.single kid pk
  if let some path := o.pubkeyFile? then
    let lines := (← IO.FS.readFile path).splitOn "\n"
      |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    match lines with
    | [] => throw (IO.userError s!"public key file is empty: {path}")
    | activeLine :: retiredLines =>
      let (actKid, actPk) ← IO.ofExcept ((parsePublicKeySpec activeLine).mapError IO.userError)
      let retired ← IO.ofExcept ((retiredLines.mapM parsePublicKeySpec).mapError IO.userError)
      IO.ofExcept ((checkDistinctKeyIds actKid (retired.map Prod.fst)).mapError IO.userError)
      return ⟨actKid, actPk, retired⟩
  throw (IO.userError "offline command requires --pubkey <id>:<b64url> or --pubkey-file <path>")
private def loadSessionUid (o : CliOpts) : IO String := do
  let tok ← loadToken o.tokenFile
  let pkRing ← if o.pubkeySpec?.isSome || o.pubkeyFile?.isSome then loadPubKeyRing o else
    IO.eprintln ("WARNING: no --pubkey/--pubkey-file supplied; fetching unpinned public key " ++
      "over plaintext HTTP.")
    match ← (← mkClient o).publicKeys with
    | .error e => throw (IO.userError s!"failed to fetch public keys: {reprStr e}")
    | .ok resp => IO.ofExcept ((ofPublicKeyRingResp resp).mapError IO.userError)
  let info ← IO.ofExcept ((inspectBiscuitToken pkRing tok).mapError
    (fun e ↦ IO.userError s!"failed to inspect token: {e}"))
  match info.claims.state with
  | .active uid _ => pure uid
  | other => throw (IO.userError s!"token is not in active state: {reprStr other}")
private def withOnline (p : Parsed) (f : CliOpts → DocShareSessionClient → IO UInt32) :
    IO UInt32 := withOpts p fun o ↦ do f o (← mkClient o)
private def withSession (p : Parsed) (f : CliOpts → DocShareSessionClient → String → IO UInt32) :
    IO UInt32 := withOpts p fun o ↦ do let uid ← loadSessionUid o; f o (← mkClient o) uid
private def handleRes {α : Type} (r : Except AuthClientError α) (onOk : α → IO Unit) :
    IO UInt32 := match r with
  | .ok v => do onOk v; return 0 | .error e => do IO.eprintln (reprStr e); return 1
private def handleDoc {α : Type} (lbl : String) (r : Except AuthClientError (Except DocError α))
    (onOk : α → IO Unit) : IO UInt32 := match r with
  | .ok (.ok v) => do onOk v; return 0
  | .ok (.error e) => do IO.eprintln s!"{lbl}: {reprStr e}"; return 1
  | .error e => do IO.eprintln (reprStr e); return 1
private def runHealth (p : Parsed) : IO UInt32 :=
  withOnline p fun _ c ↦ do handleRes (← c.health) (IO.println ·.text)
private def runPublicKeys (p : Parsed) : IO UInt32 :=
  withOnline p fun _ c ↦ do
    match ← c.publicKeys with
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
          let retired := kr.retiredKeys.map fun (kid, pk) ↦ formatPublicKeySpec kid pk
          (SessionStore.atomicFile path ⟨id, .ok⟩).save
            (String.intercalate "\n" (activeLine :: retired) ++ "\n")
          IO.println s!"saved public key ring ({1 + retired.length} key(s)) to {path}"; return 0
private def runRegister (p : Parsed) : IO UInt32 :=
  withOnline p fun _ c ↦ withParsed
    (do pure (← reqBnd p "user", ← reqBnd p "password")) fun (u, pw) ↦ do
      handleDoc "register error" (← c.register ⟨u, pw⟩)
        fun r ↦ IO.println s!"registered {r.userId} ({reprStr r.role})"
private def runLogin (p : Parsed) : IO UInt32 :=
  withOpts p fun o ↦ withParsed
    (do pure (← reqBnd p "user", ← reqBnd p "password")) fun (u, pw) ↦ do
      let mem ← SessionStore.memory (Tok := BiscuitToken) none
      let c ← mkClient o mem
      match ← c.auth.login ⟨u, pw⟩ with
      | .ok (.ok r) =>
        let some tok ← mem.load
          | IO.eprintln "client error: login succeeded without session token"; return 1
        (tokenStore o.tokenFile).save tok
        IO.println s!"logged in as {r.userId} ({reprStr r.role}); saved token to {o.tokenFile}"
        return 0
      | .ok (.error e) => IO.eprintln s!"login error: {reprStr e}"; return 1
      | .error e => IO.eprintln (reprStr e); return 1
private def runDelegate (p : Parsed) : IO UInt32 :=
  withSession p fun _ c _ ↦ withParsed (reqArg (α := String) p "outToken") fun outPath ↦ do
    handleRes (← c.auth.delegate) fun (r, child) ↦ do
      (tokenStore outPath).save child
      IO.println s!"minted child Biscuit for {r.userId} ({reprStr r.role}) -> {outPath}"
private def runLogout (p : Parsed) : IO UInt32 :=
  withSession p fun o _ _ ↦ do
    let mem ← SessionStore.memory (Tok := BiscuitToken) (← (tokenStore o.tokenFile).load)
    let cli ← mkClient o mem
    handleRes (← cli.auth.logout) fun () ↦ do
      (tokenStore o.tokenFile).clear
      IO.println s!"logged out (token nullifier burned, removed {o.tokenFile})"
private def runList (p : Parsed) : IO UInt32 :=
  withSession p fun _ c uid ↦ do
    handleRes (← c.docs.list uid) fun ⟨rows, _⟩ ↦
      rows.forM fun d ↦ IO.println s!"#{d.id} v{d.version} [{d.owner}] {d.title}"
private def runCreate (p : Parsed) : IO UInt32 :=
  withSession p fun _ c uid ↦ withParsed
    (do pure (← reqBnd p "title", ← reqBnd p "body")) fun (t, b) ↦ do
      handleDoc "create error" (← c.docs.create uid ⟨t, b⟩)
        fun ⟨d, _⟩ ↦ IO.println s!"created #{d.id} v{d.version}: {d.title}"
private def runGet (p : Parsed) : IO UInt32 :=
  withSession p fun _ c uid ↦ withParsed (reqArg (α := Nat) p "docId") fun id ↦ do
    handleDoc "get error" (← c.docs.get uid id)
      fun ⟨d, _⟩ ↦ IO.println s!"#{d.id} v{d.version} [{d.owner}] {d.title}\n{d.body}"
private def runUpdate (p : Parsed) : IO UInt32 :=
  withSession p fun _ c uid ↦ withParsed
    (do pure (← reqArg p "docId", ← reqArg p "version", ← reqBnd p "title", ← reqBnd p "body"))
    fun (id, ver, t, b) ↦ do
      handleDoc "update error" (← c.docs.update uid id ⟨t, b, ver⟩)
        fun ⟨d, _⟩ ↦ IO.println s!"updated #{d.id} v{d.version}: {d.title}"
private def runDelete (p : Parsed) : IO UInt32 :=
  withSession p fun _ c _ ↦ withParsed (reqArg (α := Nat) p "docId") fun id ↦ do
    handleDoc "delete error" (← c.docs.delete id) fun () ↦ IO.println s!"deleted #{id}"
private def runOffline (p : Parsed) (label : String)
    (fn : BiscuitPublicKeyRing → BiscuitToken → IO (Except String BiscuitToken)) : IO UInt32 :=
  withOpts p fun o ↦ withParsed
    (do pure (← reqArg (α := String) p "inToken", ← reqArg (α := String) p "outToken"))
      fun (inP, outP) ↦ do
      match ← fn (← loadPubKeyRing o) (← loadToken inP) with
      | .ok tok' => (tokenStore outP).save tok'; IO.println s!"{label} saved to {outP}"; return 0
      | .error e => IO.eprintln e; return 1
private def runAttDoc (p : Parsed) : IO UInt32 :=
  withParsed (reqArg (α := Nat) p "docId") fun id ↦
    runOffline p s!"offline doc-{id} attenuation" (fun pk tok ↦ attenuateDocId pk tok id)
private def runAttExp (p : Parsed) : IO UInt32 :=
  withParsed (reqArg (α := Nat) p "deadline") fun dl ↦
    runOffline p s!"offline expiry attenuation (<= {dl})"
      (fun pk tok ↦ BiscuitDocs.attenuateExpiresAt pk tok dl)
private def runAttDl (p : Parsed) : IO UInt32 :=
  withParsed (reqArg (α := String) p "code") fun code ↦
    runOffline p "offline custom attenuation" (fun pk tok ↦ attenuateDatalog pk tok code)
private def runInspect (p : Parsed) : IO UInt32 :=
  withOpts p fun o ↦ withParsed (reqArg (α := String) p "tokenFile") fun path ↦ do
    match inspectBiscuitToken (← loadPubKeyRing o) (← loadToken path) with
    | .ok i =>
      IO.println s!"rootKeyId : {reprStr i.rootKeyId}\nblocks    : {i.blockCount}"
      IO.println s!"sealed    : {i.isSealed}\nstate     : {reprStr i.claims.state}"
      IO.println s!"tokenId   : {i.claims.id}\nexpiresAt : {reprStr i.claims.exp}"; return 0
    | .error e => IO.eprintln e; return 1
private def withSharedFlags (c : Cmd) : Cmd :=
  let flags : Array Cli.Flag :=
    #[{ longName := "host", description := "Server host or IP.", type := String },
      { longName := "port", description := "Server TCP port (1..65535).", type := Nat },
      { longName := "token-file", description := "Token file path.", type := String },
      { longName := "pubkey", description := "Public key '<id>:<b64url>'.", type := String },
      { longName := "pubkey-file", description := "Public key ring file path.", type := String }]
  let ext : Extension := defaultValues!
    #[("host", "127.0.0.1"), ("port", "8090"), ("token-file", ".docshare.token")]
  Cmd.init { c.meta with flags := c.meta.flags ++ flags } c.run c.subCmds
    (some (c.extension?.map (ext.then ·) |>.getD ext))
private def healthCmd := withSharedFlags `[Cli| health VIA runHealth; "Check server health." ]
private def publicKeysCmd := withSharedFlags `[Cli|
  "public-keys" VIA runPublicKeys; "Fetch active and retired Ed25519 public keys."
  FLAGS: save : String; "Save public key ring to the given file path." ]
private def registerCmd := withSharedFlags `[Cli|
  register VIA runRegister; "Register a new account."
  ARGS: user : String; "Unique username." password : String; "Account password." ]
private def loginCmd := withSharedFlags `[Cli|
  login VIA runLogin; "Log in and store session Biscuit."
  ARGS: user : String; "Account username." password : String; "Account password." ]
private def delegateCmd := withSharedFlags `[Cli|
  delegate VIA runDelegate; "Mint a revocable child Biscuit."
  ARGS: outToken : String; "Output token file path." ]
private def logoutCmd := withSharedFlags `[Cli|
  logout VIA runLogout; "Revoke active token and remove local token file." ]
private def listCmd := withSharedFlags `[Cli| list VIA runList; "List document summaries." ]
private def createCmd := withSharedFlags `[Cli|
  create VIA runCreate; "Create a document."
  ARGS: title : String; "Document title." body : String; "Document body." ]
private def getCmd := withSharedFlags `[Cli|
  get VIA runGet; "Fetch a document by ID." ARGS: docId : Nat; "Document ID." ]
private def updateCmd := withSharedFlags `[Cli|
  update VIA runUpdate; "Update a document with optimistic locking."
  ARGS: docId : Nat; "Document ID." version : Nat; "Expected version."
        title : String; "Updated title." body : String; "Updated body." ]
private def deleteCmd := withSharedFlags `[Cli|
  delete VIA runDelete; "Delete a document by ID." ARGS: docId : Nat; "Document ID." ]
private def runAttRo (p : Parsed) :=
  runOffline p "offline read-only attenuation" BiscuitDocs.attenuateReadOnly
private def attRoCmd := withSharedFlags `[Cli|
  "attenuate-readonly" VIA runAttRo; "Restrict token to read-only operations offline."
  ARGS: inToken : String; "Input token file." outToken : String; "Output token file." ]
private def attDocCmd := withSharedFlags `[Cli|
  "attenuate-doc" VIA runAttDoc; "Restrict token to a single document ID offline."
  ARGS: docId : Nat; "Document ID." inToken : String; "Input." outToken : String; "Output." ]
private def attExpCmd := withSharedFlags `[Cli|
  "attenuate-expires" VIA runAttExp; "Add offline Unix deadline check."
  ARGS: deadline : Nat; "Unix deadline." inToken : String; "Input." outToken : String; "Output." ]
private def attDlCmd := withSharedFlags `[Cli|
  "attenuate-datalog" VIA runAttDl; "Append custom Datalog check offline."
  ARGS: code : String; "Datalog code." inToken : String; "Input." outToken : String; "Output." ]
private def runSeal (p : Parsed) := runOffline p "sealed token" sealBiscuitToken
private def sealCmd := withSharedFlags `[Cli|
  "seal" VIA runSeal; "Seal token offline."
  ARGS: inToken : String; "Input token file." outToken : String; "Output token file." ]
private def inspectCmd := withSharedFlags `[Cli|
  inspect VIA runInspect; "Verify and inspect a token offline."
  ARGS: tokenFile : String; "Token file path." ]
private def docShareCliCmd : Cmd := `[Cli|
  docshare_cli NOOP; ["0.1.0"] "Online and offline Biscuit CLI client for docshare_server."
  SUBCOMMANDS: healthCmd; publicKeysCmd; registerCmd; loginCmd; delegateCmd; logoutCmd;
    listCmd; createCmd; getCmd; updateCmd; deleteCmd;
    attRoCmd; attDocCmd; attExpCmd; attDlCmd; sealCmd; inspectCmd
  EXTENSIONS: helpSubCommand ]
/-- Entrypoint for `docshare_cli`. -/
def main (args : List String) : IO UInt32 := docShareCliCmd.validate args
