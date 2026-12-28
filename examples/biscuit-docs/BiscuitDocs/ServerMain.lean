import BiscuitDocs
import PolyFunServer.Api.Introspect

/-!
# `docshare_server` executable

Supports two deployment modes:
* **Full issuer + API mode** (default): holds an Ed25519 `BiscuitKeyRing`, publishes active and
  retired public keys at `GET /auth/public-keys`, issues tokens on `/auth/login` and
  `/auth/delegate`, and serves `/docs/*`.
* **Public-key-only verifier mode** (`--verifier-only`): holds **only** a
  `BiscuitPublicKeyRing` (zero secret key material) and serves `/docs/*` + `/health`.
-/

open PolyFunServer.Api PolyFunServer.Http PolyFunServer.Biscuit BiscuitDocs

/-- Parsed CLI options for `docshare_server`. -/
private structure ServerOpts where
  host : String := "127.0.0.1"
  port : UInt16 := 8090
  dbPath : System.FilePath := "docshare.db"
  keyId : Option UInt32 := some 1
  secretKeySpec? : Option String := none
  retiredPubKeySpecs : List String := []
  publicKeySpec? : Option String := none
  ephemeralKey : Bool := false
  verifierOnly : Bool := false
  printRoutes : Bool := false
  printMermaid : Bool := false
  showHelp : Bool := false
  tokenTtlSeconds : Nat := 3600
  rateLimitPerWindow : Nat := 120
  rateLimitWindowMs : Nat := 60000

private def usageText : String :=
  String.intercalate "\n"
    [ "Usage: docshare_server [options]"
    , "  --host HOST            Bind address (default: 127.0.0.1)"
    , "  --port PORT            TCP port (default: 8090)"
    , "  --db PATH              SQLite database path (default: docshare.db)"
    , "  --key-id N|none        Active Ed25519 rootKeyId (default: 1)"
    , "  --secret-key B64       Base64url 32-byte Ed25519 secret key (or DOCSHARE_SECRET_KEY)"
    , "  --retired-pubkey SPEC  Retired public key '<id>:<b64url>' (repeatable)"
    , "  --ephemeral-key        Generate a fresh Ed25519 key pair (dev only)"
    , "  --verifier-only        Run public-key-only /docs microservice (no secret key)"
    , "  --public-key SPEC      Active public key '<id>:<b64url>' for --verifier-only"
    , "  --ttl SECONDS          Token TTL in seconds (default: 3600)"
    , "  --rate-limit N         Max units per window per IP (default: 120)"
    , "  --window-ms MS         Rate-limit window in ms (default: 60000)"
    , "  --print-routes         Print auto-generated route table and exit"
    , "  --print-mermaid        Print Mermaid state graph and exit"
    , "  --help                 Show this help message and exit" ]

/-- Parse command-line arguments into `ServerOpts`. -/
private def parseArgs : List String → ServerOpts → Except String ServerOpts
  | [], opts => .ok opts
  | "--host" :: v :: rest, opts => parseArgs rest { opts with host := v }
  | "--port" :: v :: rest, opts =>
    match v.toNat? with
    | some p =>
      if p ≤ 65535 then parseArgs rest { opts with port := UInt16.ofNat p }
      else .error s!"port out of range: {v}"
    | none => .error s!"invalid port: {v}"
  | "--db" :: v :: rest, opts => parseArgs rest { opts with dbPath := v }
  | "--key-id" :: v :: rest, opts =>
    match parseKeyIdOpt v with
    | .ok kid => parseArgs rest { opts with keyId := kid }
    | .error e => .error e
  | "--secret-key" :: v :: rest, opts => parseArgs rest { opts with secretKeySpec? := some v }
  | "--retired-pubkey" :: v :: rest, opts =>
    parseArgs rest { opts with retiredPubKeySpecs := opts.retiredPubKeySpecs ++ [v] }
  | "--public-key" :: v :: rest, opts => parseArgs rest { opts with publicKeySpec? := some v }
  | "--ephemeral-key" :: rest, opts => parseArgs rest { opts with ephemeralKey := true }
  | "--verifier-only" :: rest, opts => parseArgs rest { opts with verifierOnly := true }
  | "--print-routes" :: rest, opts => parseArgs rest { opts with printRoutes := true }
  | "--print-mermaid" :: rest, opts => parseArgs rest { opts with printMermaid := true }
  | "--help" :: _, opts => .ok { opts with showHelp := true }
  | "--ttl" :: v :: rest, opts =>
    match v.toNat? with
    | some t => parseArgs rest { opts with tokenTtlSeconds := t }
    | none => .error s!"invalid --ttl: {v}"
  | "--rate-limit" :: v :: rest, opts =>
    match v.toNat? with
    | some n => parseArgs rest { opts with rateLimitPerWindow := n }
    | none => .error s!"invalid --rate-limit: {v}"
  | "--window-ms" :: v :: rest, opts =>
    match v.toNat? with
    | some n => parseArgs rest { opts with rateLimitWindowMs := n }
    | none => .error s!"invalid --window-ms: {v}"
  | [flag], _ =>
    if flag ∈ ["--host", "--port", "--db", "--key-id", "--secret-key",
        "--retired-pubkey", "--public-key", "--ttl", "--rate-limit", "--window-ms"] then
      .error s!"missing value for {flag}"
    else
      .error s!"unknown argument: {flag}"
  | arg :: _, _ => .error s!"unknown argument: {arg}"

/-- Parse retired public key specs. -/
private def parseRetired (specs : List String) :
    Except String (List (Option UInt32 × Biscuit.Crypto.PublicKey)) :=
  specs.mapM parsePublicKeySpec

/-- Build a Mermaid state-transition graph for `docShareApi`. -/
private def docShareMermaid : String :=
  formatMermaidGraph
    [ { fromLabel := "unauth", toLabel := "active(uid,role)", method := .post
        path := "/auth/login", label := some "ok", usage := some .consume }
    , { fromLabel := "active(uid,role)", toLabel := "active(uid,role)", method := .post
        path := "/auth/delegate", label := some "child", usage := some .spawn }
    , { fromLabel := "active(uid,role)", toLabel := "active(uid,role)", method := .get
        path := "/docs", label := none, usage := some .borrow }
    , { fromLabel := "active(uid,role)", toLabel := "active(uid,role)", method := .post
        path := "/docs", label := none, usage := some .borrow }
    , { fromLabel := "active(uid,role)", toLabel := "active(uid,role)", method := .get
        path := "/docs/:id", label := none, usage := some .borrow }
    , { fromLabel := "active(uid,role)", toLabel := "active(uid,role)", method := .put
        path := "/docs/:id", label := none, usage := some .borrow }
    , { fromLabel := "active(uid,role)", toLabel := "active(uid,role)", method := .delete
        path := "/docs/:id", label := none, usage := some .borrow }
    , { fromLabel := "active(uid,role)", toLabel := "closed", method := .post
        path := "/auth/logout", label := none, usage := some .consume } ]

/-- Entrypoint for `docshare_server`. -/
def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error msg =>
      IO.eprintln msg
      return 1
  if opts.showHelp then
    IO.println usageText
    return 0
  if opts.printRoutes then
    IO.println "=== Public API ==="
    IO.println publicApi.formatRouteTable
    IO.println "\n=== Authenticated Workspace API ==="
    IO.println docShareApi.formatRouteTable
    return 0
  if opts.printMermaid then
    IO.println docShareMermaid
    return 0
  let ip ← match parseIPv4 opts.host with
    | .ok a => pure a
    | .error msg =>
      IO.eprintln msg
      return 1
  let retired ← match parseRetired opts.retiredPubKeySpecs with
    | .ok rs => pure rs
    | .error msg =>
      IO.eprintln msg
      return 1
  if opts.verifierOnly then
    let envKey? ← IO.getEnv "DOCSHARE_SECRET_KEY"
    if opts.secretKeySpec?.isSome || envKey?.isSome then
      IO.eprintln "ERROR: --verifier-only must not be combined with secret key configuration."
      return 1
    let some spec := opts.publicKeySpec?
      | IO.eprintln "ERROR: --verifier-only requires --public-key <id>:<b64url>"
        return 1
    let (actKid, actPk) ← match parsePublicKeySpec spec with
      | .ok p => pure p
      | .error msg =>
        IO.eprintln msg
        return 1
    if let .error msg := checkDistinctKeyIds actKid (retired.map Prod.fst) then
      IO.eprintln msg
      return 1
    if opts.host != "127.0.0.1" && opts.host != "localhost" then
      IO.eprintln s!"WARNING: binding plaintext HTTP to non-loopback host '{opts.host}'; use TLS."
    let pkRing : BiscuitPublicKeyRing := ⟨actKid, actPk, retired⟩
    IO.println s!"Starting BiscuitDocs VERIFIER-ONLY server on http://{opts.host}:{opts.port}"
    IO.println s!"Active public key: {formatPublicKeySpec actKid actPk}"
    IO.println docsVerifierApi.formatRouteTable
    serveDocsVerifier
      { http := { host := ip, port := opts.port }
        dbPath := opts.dbPath
        publicKeyRing := pkRing
        tokenTtlSeconds := opts.tokenTtlSeconds
        rateLimitPerWindow := opts.rateLimitPerWindow
        rateLimitWindowMs := opts.rateLimitWindowMs }
    return 0
  if let .error msg := checkDistinctKeyIds opts.keyId (retired.map Prod.fst) then
    IO.eprintln msg
    return 1
  if opts.host != "127.0.0.1" && opts.host != "localhost" then
    IO.eprintln s!"WARNING: binding plaintext HTTP to non-loopback host '{opts.host}'; use TLS."
  let envKey? ← IO.getEnv "DOCSHARE_SECRET_KEY"
  let keyPair ← match opts.secretKeySpec?.orElse (fun _ ↦ envKey?) with
    | some b64 =>
      match decodeSecretKeyB64 b64 with
      | .ok kp => pure kp
      | .error msg =>
        IO.eprintln msg
        return 1
    | none =>
      if opts.ephemeralKey then
        let kp ← genEd25519KeyPair
        IO.eprintln "WARNING: using ephemeral Ed25519 key (tokens invalidated on restart)."
        pure kp
      else
        IO.eprintln ("ERROR: set DOCSHARE_SECRET_KEY, pass --secret-key <b64url>, " ++
          "or pass --ephemeral-key for local dev.")
        return 1
  let keyRing : BiscuitKeyRing := ⟨opts.keyId, keyPair, retired⟩
  IO.println s!"Starting BiscuitDocs server on http://{opts.host}:{opts.port}"
  IO.println s!"Active public key: {formatPublicKeySpec opts.keyId keyPair.publicKey}"
  IO.println "=== Public API ==="
  IO.println publicApi.formatRouteTable
  IO.println "=== Authenticated Workspace API ==="
  IO.println docShareApi.formatRouteTable
  serveDocShare
    { http := { host := ip, port := opts.port }
      dbPath := opts.dbPath
      keyRing := keyRing
      tokenTtlSeconds := opts.tokenTtlSeconds
      rateLimitPerWindow := opts.rateLimitPerWindow
      rateLimitWindowMs := opts.rateLimitWindowMs }
  return 0
