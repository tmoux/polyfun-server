import Cli
import BiscuitDocs
import PolyFunServer.Api.Introspect

/-!
# `docshare_server` executable

Built on `Cli` v4.37.0. Supports two deployment modes:
* **Full issuer + API mode** (default): holds an Ed25519 `BiscuitKeyRing`, publishes active and
  retired public keys at `GET /auth/public-keys`, issues tokens on `/auth/login` and
  `/auth/delegate`, and serves `/docs/*`.
* **Public-key-only verifier mode** (`--verifier-only`): holds **only** a
  `BiscuitPublicKeyRing` (zero secret key material) and serves `/docs/*` + `/health`.
-/

open Cli PolyFunServer.Api PolyFunServer.Http PolyFunServer.Biscuit BiscuitDocs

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

/-- Parsed and validated server options. -/
private structure ServerOpts where
  host : String
  ip : Std.Net.IPAddr
  port : UInt16
  dbPath : System.FilePath
  keyId : Option UInt32
  secretKeySpec? : Option String
  retired : List (Option UInt32 × _root_.Biscuit.Crypto.PublicKey)
  publicKeySpec? : Option String
  ephemeralKey : Bool
  verifierOnly : Bool
  tokenTtlSeconds : Nat
  rateLimitPerWindow : Nat
  rateLimitWindowMs : Nat

private def parseServerOpts (p : Parsed) : Except String ServerOpts := do
  let host ← flagOr p "host" "127.0.0.1"
  let ip ← parseHostAddr host
  let portNat ← flagOr p "port" 8090
  if portNat == 0 || portNat > 65535 then
    throw s!"--port must be between 1 and 65535 (got {portNat})"
  let keyId ← parseKeyIdOpt (← flagOr p "key-id" "1")
  let retiredRaw ← flagOr (α := Array String) p "retired-pubkey" #[]
  let retired ← retiredRaw.toList.mapM parsePublicKeySpec
  let ttl ← flagOr p "ttl" 3600
  if ttl == 0 then throw "--ttl must be positive"
  let rateLimit ← flagOr p "rate-limit" 120
  if rateLimit == 0 then throw "--rate-limit must be positive"
  let windowMs ← flagOr p "window-ms" 60000
  if windowMs == 0 then throw "--window-ms must be positive"
  pure {
    host, ip, port := UInt16.ofNat portNat
    dbPath := ← flagOr p "db" "docshare.db"
    keyId
    secretKeySpec? := ← optFlag? (α := String) p "secret-key"
    retired
    publicKeySpec? := ← optFlag? (α := String) p "public-key"
    ephemeralKey := p.hasFlag "ephemeral-key"
    verifierOnly := p.hasFlag "verifier-only"
    tokenTtlSeconds := ttl
    rateLimitPerWindow := rateLimit
    rateLimitWindowMs := windowMs
  }

/-- Build a Mermaid state-transition graph for `DocShareService.sessionApi`. -/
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

private def warnIfNonLoopback (host : String) : IO Unit := do
  if host != "127.0.0.1" && host != "localhost" && host != "::1" then
    IO.eprintln s!"WARNING: binding plaintext HTTP to non-loopback host '{host}'; use TLS."

private def runVerifierMode (opts : ServerOpts) : IO UInt32 := do
  let envKey? ← IO.getEnv "DOCSHARE_SECRET_KEY"
  if opts.secretKeySpec?.isSome || envKey?.isSome || opts.ephemeralKey then
    IO.eprintln ("ERROR: --verifier-only must not be combined with secret key or " ++
      "--ephemeral-key configuration.")
    return 2
  let some spec := opts.publicKeySpec?
    | IO.eprintln "ERROR: --verifier-only requires --public-key <id>:<b64url>"; return 2
  let (actKid, actPk) ← match parsePublicKeySpec spec with
    | .ok p => pure p
    | .error msg => IO.eprintln msg; return 2
  if let .error msg := checkDistinctKeyIds actKid (opts.retired.map Prod.fst) then
    IO.eprintln msg; return 2
  warnIfNonLoopback opts.host
  let pkRing : BiscuitPublicKeyRing := ⟨actKid, actPk, opts.retired⟩
  IO.println s!"Starting BiscuitDocs VERIFIER-ONLY server on http://{opts.host}:{opts.port}"
  IO.println s!"Active public key: {formatPublicKeySpec actKid actPk}"
  IO.println DocsVerifierService.sessionApi.formatRouteTable
  serveDocsVerifier
    { http := { host := opts.ip, port := opts.port }
      dbPath := opts.dbPath, publicKeyRing := pkRing
      tokenTtlSeconds := opts.tokenTtlSeconds
      rateLimitPerWindow := opts.rateLimitPerWindow
      rateLimitWindowMs := opts.rateLimitWindowMs }
  return 0

private def runIssuerMode (opts : ServerOpts) : IO UInt32 := do
  if let .error msg := checkDistinctKeyIds opts.keyId (opts.retired.map Prod.fst) then
    IO.eprintln msg; return 2
  warnIfNonLoopback opts.host
  let envKey? ← IO.getEnv "DOCSHARE_SECRET_KEY"
  if (opts.secretKeySpec?.isSome || envKey?.isSome) && opts.ephemeralKey then
    IO.eprintln "ERROR: cannot combine --ephemeral-key with --secret-key or DOCSHARE_SECRET_KEY."
    return 2
  let keyPair ← match opts.secretKeySpec?.orElse (fun _ ↦ envKey?) with
    | some b64 =>
      match decodeSecretKeyB64 b64 with
      | .ok kp => pure kp
      | .error msg => IO.eprintln msg; return 2
    | none =>
      if opts.ephemeralKey then
        IO.eprintln "WARNING: using ephemeral Ed25519 key (tokens invalidated on restart)."
        genEd25519KeyPair
      else
        IO.eprintln ("ERROR: set DOCSHARE_SECRET_KEY, pass --secret-key <b64url>, " ++
          "or pass --ephemeral-key for local dev.")
        return 2
  let keyRing : BiscuitKeyRing := ⟨opts.keyId, keyPair, opts.retired⟩
  IO.println s!"Starting BiscuitDocs server on http://{opts.host}:{opts.port}"
  IO.println s!"Active public key: {formatPublicKeySpec opts.keyId keyPair.publicKey}"
  IO.println "=== Public API ==="
  IO.println DocShareService.publicApi.formatRouteTable
  IO.println "=== Authenticated Workspace API ==="
  IO.println DocShareService.sessionApi.formatRouteTable
  serveDocShare
    { http := { host := opts.ip, port := opts.port }
      dbPath := opts.dbPath, keyRing := keyRing
      tokenTtlSeconds := opts.tokenTtlSeconds
      rateLimitPerWindow := opts.rateLimitPerWindow
      rateLimitWindowMs := opts.rateLimitWindowMs }
  return 0

private def runDocShareServer (p : Parsed) : IO UInt32 := do
  if p.hasFlag "print-routes" then
    IO.println "=== Public API ==="
    IO.println DocShareService.publicApi.formatRouteTable
    IO.println "\n=== Authenticated Workspace API ==="
    IO.println DocShareService.sessionApi.formatRouteTable
    return 0
  if p.hasFlag "print-mermaid" then
    IO.println docShareMermaid
    return 0
  let opts ← match parseServerOpts p with
    | .ok o => pure o
    | .error msg => IO.eprintln msg; return 2
  if opts.verifierOnly then runVerifierMode opts else runIssuerMode opts

private def docShareServerCmd : Cmd := `[Cli|
  docshare_server VIA runDocShareServer; ["0.1.0"]
  "Persistent SQLite-backed BiscuitDocs HTTP/1.1 server (issuer or verifier-only)."
  FLAGS:
    host : String; "Bind IP address or 'localhost'."
    port : Nat; "TCP port (1..65535)."
    db : String; "SQLite database path."
    "key-id" : String; "Active Ed25519 rootKeyId (integer or 'none')."
    "secret-key" : String; "Base64url 32-byte Ed25519 secret key (or DOCSHARE_SECRET_KEY)."
    "retired-pubkey" : Array String; "Comma-separated retired public keys '<id>:<b64url>'."
    "public-key" : String; "Active public key '<id>:<b64url>' for --verifier-only."
    "ephemeral-key"; "Generate a fresh Ed25519 key pair (dev only)."
    "verifier-only"; "Run public-key-only /docs microservice (no secret key)."
    ttl : Nat; "Token TTL in seconds."
    "rate-limit" : Nat; "Max rate-limit units per window per client IP."
    "window-ms" : Nat; "Rate-limit window duration in milliseconds."
    "print-routes"; "Print auto-generated route table and exit."
    "print-mermaid"; "Print Mermaid state graph and exit."
  EXTENSIONS:
    helpSubCommand;
    defaultValues! #[("host", "127.0.0.1"), ("port", "8090"), ("db", "docshare.db"),
      ("key-id", "1"), ("ttl", "3600"), ("rate-limit", "120"), ("window-ms", "60000")]
]

/-- Entrypoint for `docshare_server`. -/
def main (args : List String) : IO UInt32 :=
  docShareServerCmd.validate args
