module

public import PolyFun.PFunctor.Handler.Charge
public import PolyFunServer.Core
public import PolyFunServer.Api.WireBridge
public import PolyFunServer.Api.Negotiation
public import PolyFunServer.Http.StdBridge

/-!
# Pure HTTP server middleware

Polynomial-functor middleware over `HttpWire` with kernel-verified charge bounds:

* `ToWireErrorBody`: adapts structured `HttpError` values into wire body types.
* `CorsConfig` / `corsMiddleware`: body-polymorphic CORS handling including `OPTIONS` preflight
  short-circuiting (`204 No Content`), explicit origin allowlists, method validation against
  `allowedMethods`, duplicate-`Origin` rejection, strict `allowCredentials` safety, and
  cache-safe `Vary` updates.
* `SecurityHeadersConfig` / `securityHeadersMiddleware`: body-polymorphic defensive response
  headers built via `Middleware.ofLens` without overwriting handler-supplied headers.
* `TrustedProxyConfig` / `extractTrustedClientIp` / `trustedProxyMiddleware`: body-polymorphic
  right-to-left `X-Forwarded-For` extraction canonicalized with `Std.Net.IPAddr`.
* `maxBodySizeMiddleware`: pure `HttpWire HttpBody` guard returning `413 Payload Too Large`
  when encoded payload bytes exceed `maxBytes`.
* `ResponseCompressor` / `compressionMiddleware`: pluggable pure response compression skipping
  `HEAD` responses, weakening strong `ETag`s when shrinking payloads, honoring `Accept-Encoding`
  quality weights, `Cache-Control: no-transform`, and stripping stale `Content-Length`.
-/

@[expose] public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Core PolyFunServer.Api

/-- Convert an `HttpError` into the body representation used by a middleware stack. -/
class ToWireErrorBody (Body : Type) where
  /-- Render `err` as a wire body payload (e.g. JSON for `HttpBody`, empty for streams). -/
  errorBody : HttpError → Body

instance : ToWireErrorBody HttpBody := ⟨fun err ↦ err.toHttpResponse.body⟩

/-! ## Shared header helpers -/

/-- Append `token` to a `Vary` header value (case-insensitively deduplicated across all existing
`Vary` header lines, ignoring empty segments) or insert a new `vary` header if none exists. -/
def appendVaryHeader (headers : List (String × String)) (token : String) :
    List (String × String) :=
  let tokenLower := asciiToLower token
  let existingVals := lookupHeaderAll headers "vary"
  let parts := existingVals.flatMap fun v ↦
    (v.splitOn ",").filterMap fun p ↦
      let s := p.trimAscii.toString
      if s.isEmpty then none else some s
  if parts.any (fun p ↦ asciiToLower p == tokenLower || p == "*") then headers
  else
    let rest := headers.filter fun (k, _) ↦ normalizeHeaderName k != "vary"
    ("vary", String.intercalate ", " (parts ++ [token])) :: rest

/-- Insert `(name, value)` into `headers` only if `name` is not already present. -/
def addHeaderIfAbsent (headers : List (String × String)) (name value : String) :
    List (String × String) :=
  if (lookupHeader headers name).isSome then headers
  else (normalizeHeaderName name, value) :: headers

/-- Remove all occurrences of header `name` (case-insensitively). -/
def stripHeader (headers : List (String × String)) (name : String) : List (String × String) :=
  let target := normalizeHeaderName name
  headers.filter fun (k, _) ↦ normalizeHeaderName k != target

/-- Weaken any strong `ETag` header (`"abc"` → `W/"abc"`), preserving already-weak tags. -/
def weakenEtagHeaders (headers : List (String × String)) : List (String × String) :=
  headers.map fun (k, v) ↦
    if normalizeHeaderName k == "etag" then
      let trimmed := v.trimAscii.toString
      if trimmed.isEmpty || trimmed.startsWith "W/" then (k, v)
      else (k, "W/" ++ trimmed)
    else (k, v)

/-! ## CORS middleware -/

/-- Configuration for `corsMiddleware`. -/
structure CorsConfig where
  /-- Permitted origin values (e.g. `["https://app.example"]`), or `["*"]` to allow any origin. -/
  allowedOrigins : List String := []
  /-- Whether to emit `Access-Control-Allow-Credentials: true`. When `true`, `*` is never
  emitted as `Access-Control-Allow-Origin`; only concrete matched origins are reflected. -/
  allowCredentials : Bool := false
  /-- Methods permitted and listed in `Access-Control-Allow-Methods` on preflight responses. -/
  allowedMethods : List Std.Http.Method := [.get, .post, .put, .patch, .delete, .options]
  /-- Request headers listed in `Access-Control-Allow-Headers` on preflight responses. -/
  allowedHeaders : List String := ["content-type", "authorization"]
  /-- Response headers exposed via `Access-Control-Expose-Headers`. -/
  exposedHeaders : List String := []
  /-- Optional preflight cache duration (`Access-Control-Max-Age`). -/
  maxAgeSeconds : Option Nat := none
  deriving Repr

/-- Whether CORS responses may vary by request `Origin`. -/
def CorsConfig.variesByOrigin (cfg : CorsConfig) : Bool :=
  cfg.allowCredentials || cfg.allowedOrigins != ["*"]

/-- Return `true` iff `methodName` matches one of `cfg.allowedMethods` (case-insensitively). -/
def CorsConfig.isMethodAllowed (cfg : CorsConfig) (methodName : String) : Bool :=
  let target := asciiToLower methodName.trimAscii.toString
  !target.isEmpty && cfg.allowedMethods.any fun m ↦ asciiToLower (toString m) == target

/-- Determine `Access-Control-Allow-Origin` for `origin`; never returns `some "*"` when
`cfg.allowCredentials = true`. -/
def CorsConfig.resolveOrigin (cfg : CorsConfig) (origin : String) : Option String :=
  if origin == "*" && cfg.allowCredentials then none
  else if cfg.allowedOrigins.contains origin then some origin
  else if cfg.allowedOrigins.contains "*" && !cfg.allowCredentials then some "*"
  else none

/-- Safety invariant: `CorsConfig.resolveOrigin` never emits `"*"` with credentials enabled. -/
theorem CorsConfig.resolveOrigin_no_wildcard_with_credentials (cfg : CorsConfig) (origin : String)
    (hCred : cfg.allowCredentials = true) :
    cfg.resolveOrigin origin ≠ some "*" := by
  unfold resolveOrigin
  by_cases hStar : origin = "*"
  · simp [hStar, hCred]
  · simp only [hCred, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
    split <;> simp_all

/-- Build CORS headers attached to a normal (non-preflight) response for an allowed origin. -/
def CorsConfig.normalHeaders (cfg : CorsConfig) (allowOrigin : String) :
    List (String × String) :=
  let base := [("access-control-allow-origin", allowOrigin)]
  let cred :=
    if cfg.allowCredentials then [("access-control-allow-credentials", "true")] else []
  let expose :=
    if cfg.exposedHeaders.isEmpty then []
    else [("access-control-expose-headers", String.intercalate ", " cfg.exposedHeaders)]
  base ++ cred ++ expose

/-- Strip existing CORS response headers so `corsMiddleware` never emits duplicate values. -/
def stripCorsResponseHeaders (headers : List (String × String)) : List (String × String) :=
  headers.filter fun (k, _) ↦
    let lk := normalizeHeaderName k
    lk != "access-control-allow-origin" &&
      lk != "access-control-allow-credentials" &&
      lk != "access-control-expose-headers"

/-- Build the `204 No Content` response for a valid CORS preflight `OPTIONS` request. -/
def CorsConfig.preflightResponse {Body : Type} [EmptyCollection Body]
    (cfg : CorsConfig) (allowOrigin : String) : HttpResponse Body :=
  let methods := String.intercalate ", " (cfg.allowedMethods.map toString)
  let base := [("access-control-allow-origin", allowOrigin),
               ("access-control-allow-methods", methods)]
  let reqHdrs :=
    if cfg.allowedHeaders.isEmpty then []
    else [("access-control-allow-headers", String.intercalate ", " cfg.allowedHeaders)]
  let cred :=
    if cfg.allowCredentials then [("access-control-allow-credentials", "true")] else []
  let maxAge := match cfg.maxAgeSeconds with
    | none => []
    | some secs => [("access-control-max-age", toString secs)]
  let hdrs := base ++ reqHdrs ++ cred ++ maxAge
  let hdrs := if cfg.variesByOrigin then appendVaryHeader hdrs "Origin" else hdrs
  let hdrs := appendVaryHeader hdrs "Access-Control-Request-Method"
  let hdrs := appendVaryHeader hdrs "Access-Control-Request-Headers"
  { status := .noContent, headers := hdrs, body := ∅ }

/-- Append `Vary: Origin` when `cfg.variesByOrigin` is true. -/
def corsAddOriginVary {Body : Type} (cfg : CorsConfig) (resp : HttpResponse Body) :
    HttpResponse Body :=
  if cfg.variesByOrigin then { resp with headers := appendVaryHeader resp.headers "Origin" }
  else resp

/-- Build a `403 Forbidden` CORS preflight response with full cache-safe `Vary` headers. -/
def corsPreflightError {Body : Type} [ToWireErrorBody Body]
    (cfg : CorsConfig) (msg : String) : HttpResponse Body :=
  let err := HttpError.forbidden msg
  let base : HttpResponse Body :=
    { status := err.status
      headers := err.headers
      body := ToWireErrorBody.errorBody err }
  let resp := corsAddOriginVary cfg base
  let hdrs := appendVaryHeader resp.headers "Access-Control-Request-Method"
  { resp with headers := appendVaryHeader hdrs "Access-Control-Request-Headers" }

/-- Pure CORS decision for a request: `.error resp` short-circuits preflight requests, while
`.ok f` transforms the downstream response. -/
def corsDispatch {Body : Type} [EmptyCollection Body] [ToWireErrorBody Body]
    (cfg : CorsConfig) (req : HttpRequest Body) :
    Except (HttpResponse Body) (HttpResponse Body → HttpResponse Body) :=
  let reqMethods :=
    if req.method == .options then lookupHeaderAll req.headers "access-control-request-method"
    else []
  match reqMethods with
  | _ :: _ :: _ =>
    .error (corsPreflightError cfg "duplicate Access-Control-Request-Method header")
  | _ =>
    let rm? := reqMethods.head?
    let pass := .ok (corsAddOriginVary cfg)
    match lookupHeaderAll req.headers "origin" with
    | [] => pass
    | _ :: _ :: _ =>
      if rm?.isSome then .error (corsPreflightError cfg "duplicate Origin header") else pass
    | [origin] =>
      match cfg.resolveOrigin origin with
      | none =>
        if rm?.isSome then .error (corsPreflightError cfg "CORS origin not allowed") else pass
      | some allowOrigin =>
        match rm? with
        | some m =>
          .error (if cfg.isMethodAllowed m then cfg.preflightResponse allowOrigin
            else corsPreflightError cfg "CORS method not allowed")
        | none =>
          .ok fun resp ↦
            let merged := cfg.normalHeaders allowOrigin ++ stripCorsResponseHeaders resp.headers
            corsAddOriginVary cfg { resp with headers := merged }

/-- Pure body-polymorphic CORS middleware. Short-circuits matching `OPTIONS` preflight requests
with `204` (or `403` for disallowed origins, disallowed or duplicate
`Access-Control-Request-Method`, or duplicate `Origin` headers), and attaches deduplicated CORS
and cache-safe `Vary` headers. -/
@[simps]
def corsMiddleware {Body : Type} [EmptyCollection Body] [ToWireErrorBody Body]
    (cfg : CorsConfig) : Middleware (HttpWire Body) (HttpWire Body) where
  toFun req :=
    match corsDispatch cfg req with
    | .error resp => FreeM.pure resp
    | .ok f => FreeM.liftBind req (fun resp ↦ FreeM.pure (f resp))

/-- `corsMiddleware` invokes the downstream handler at most once per request. -/
theorem corsMiddleware_withinCharge {Body : Type} [EmptyCollection Body]
    [ToWireErrorBody Body] (cfg : CorsConfig) :
    (corsMiddleware (Body := Body) cfg).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req; simp only [corsMiddleware_apply]
  cases corsDispatch cfg req <;> [exact Nat.zero_le _; exact ⟨Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩]

/-! ## Security headers middleware -/

/-- Configuration for `securityHeadersMiddleware`. -/
structure SecurityHeadersConfig where
  /-- `X-Content-Type-Options` header value (`none` omits the header). -/
  contentTypeOptions : Option String := some "nosniff"
  /-- `X-Frame-Options` header value (`none` omits the header). -/
  frameOptions : Option String := some "DENY"
  /-- `Referrer-Policy` header value (`none` omits the header). -/
  referrerPolicy : Option String := some "no-referrer"
  /-- Optional `Strict-Transport-Security` header value. -/
  hsts : Option String := none
  /-- Optional `Content-Security-Policy` header value. -/
  contentSecurityPolicy : Option String := none
  deriving Repr

/-- Apply defensive HTTP security headers without overwriting existing handler headers. -/
def applySecurityHeaders (cfg : SecurityHeadersConfig) (headers : List (String × String)) :
    List (String × String) :=
  [ ("x-content-type-options", cfg.contentTypeOptions)
  , ("x-frame-options", cfg.frameOptions)
  , ("referrer-policy", cfg.referrerPolicy)
  , ("strict-transport-security", cfg.hsts)
  , ("content-security-policy", cfg.contentSecurityPolicy)
  ].foldl (fun h (k, v?) ↦ match v? with | some v => addHeaderIfAbsent h k v | none => h) headers

/-- Body-polymorphic lens underlying `securityHeadersMiddleware`. -/
@[simps]
def securityHeadersLens {Body : Type} (cfg : SecurityHeadersConfig := {}) :
    Lens (HttpWire Body) (HttpWire Body) :=
  Lens.mk id fun _ resp ↦ { resp with headers := applySecurityHeaders cfg resp.headers }

/-- Defensive HTTP security-headers middleware embedded via `Middleware.ofLens`. -/
abbrev securityHeadersMiddleware {Body : Type} (cfg : SecurityHeadersConfig := {}) :
    Middleware (HttpWire Body) (HttpWire Body) :=
  Middleware.ofLens (securityHeadersLens cfg)

/-- `securityHeadersMiddleware` invokes the downstream handler at most once per request. -/
theorem securityHeadersMiddleware_withinCharge {Body : Type}
    (cfg : SecurityHeadersConfig := {}) :
    (securityHeadersMiddleware (Body := Body) cfg).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  Handler.withinCharge_ofLens (securityHeadersLens cfg) (fun _ ↦ 1)

/-! ## Trusted-proxy IP extraction middleware -/

export PolyFunServer.Api (parseIpAddr hasValidPortDigits parseCanonicalHostIp?)

/-- Canonicalize an IP address string via `Std.Net.IPAddr` when valid, falling back to trimmed
ASCII lowercase text. -/
def normalizeIp (s : String) : String :=
  let t := s.trimAscii.toString
  ((parseIpAddr t).map toString).getD (asciiToLower t)

/-- Configuration for `trustedProxyMiddleware`. -/
structure TrustedProxyConfig where
  /-- Exact IP addresses of trusted reverse proxies whose `X-Forwarded-For` headers may be
  consulted. Direct peers not in this list have all forwarding headers ignored. -/
  trustedProxies : List String := []
  /-- Maximum number of `X-Forwarded-For` hops inspected from the right. -/
  maxHops : Nat := 16
  deriving Repr

/-- Extract the effective client IP from `req`, walking `X-Forwarded-For` right-to-left only
when the direct peer IP matches `cfg.trustedProxies` under canonical `Std.Net.IPAddr` equality. -/
def extractTrustedClientIp {Body : Type} (cfg : TrustedProxyConfig)
    (req : HttpRequest Body) : Option String :=
  let trusted := cfg.trustedProxies.map normalizeIp
  match req.remoteAddr.bind parseCanonicalHostIp? with
  | none => none
  | some peerIp =>
    if !trusted.contains peerIp then some peerIp
    else
      let hops := (lookupHeaderAll req.headers "x-forwarded-for").flatMap fun v ↦
        (v.splitOn ",").filterMap parseCanonicalHostIp?
      match (hops.reverse.take cfg.maxHops).find? (fun ip ↦ !trusted.contains ip) with
      | some clientIp => some clientIp
      | none => some peerIp

/-- Body-polymorphic lens underlying `trustedProxyMiddleware`. -/
@[simps]
def trustedProxyLens {Body : Type} (cfg : TrustedProxyConfig) :
    Lens (HttpWire Body) (HttpWire Body) :=
  Lens.mk (fun req ↦
    match extractTrustedClientIp cfg req with
    | some ip => { req with remoteAddr := some ip }
    | none => req) fun _ resp ↦ resp

/-- Rewrite `req.remoteAddr` using `extractTrustedClientIp` via `Middleware.ofLens`. -/
abbrev trustedProxyMiddleware {Body : Type} (cfg : TrustedProxyConfig) :
    Middleware (HttpWire Body) (HttpWire Body) :=
  Middleware.ofLens (trustedProxyLens cfg)

/-- `trustedProxyMiddleware` invokes the downstream handler at most once per request. -/
theorem trustedProxyMiddleware_withinCharge {Body : Type} (cfg : TrustedProxyConfig) :
    (trustedProxyMiddleware (Body := Body) cfg).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  Handler.withinCharge_ofLens (trustedProxyLens cfg) (fun _ ↦ 1)

/-- Direct peers outside `cfg.trustedProxies` always ignore `X-Forwarded-For`. -/
theorem extractTrustedClientIp_untrusted {Body : Type} (cfg : TrustedProxyConfig)
    (req : HttpRequest Body) (peerIp : String)
    (hPeer : req.remoteAddr.bind parseCanonicalHostIp? = some peerIp)
    (hUntrusted : (cfg.trustedProxies.map normalizeIp).contains peerIp = false) :
    extractTrustedClientIp cfg req = some peerIp := by
  unfold extractTrustedClientIp
  rw [hPeer]
  dsimp only
  rw [hUntrusted]
  rfl

/-! ## Request body-size guard middleware -/

/-- Pure middleware rejecting buffered requests whose encoded body exceeds `maxBytes` with
`413 Payload Too Large` without invoking the downstream handler. -/
@[simps]
def maxBodySizeMiddleware (maxBytes : Nat) :
    Middleware (HttpWire HttpBody) (HttpWire HttpBody) where
  toFun req :=
    if (encodeWireBody req.body).1.size > maxBytes then
      FreeM.pure (HttpError.payloadTooLarge
        s!"request body exceeds maximum size of {maxBytes} bytes").toHttpResponse
    else
      FreeM.lift req

/-- `maxBodySizeMiddleware` invokes the downstream handler at most once per request. -/
theorem maxBodySizeMiddleware_withinCharge (maxBytes : Nat) :
    (maxBodySizeMiddleware maxBytes).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req; simp only [maxBodySizeMiddleware_apply]
  split <;> simp

/-! ## Pluggable response compression middleware -/

/-- Pure pluggable response-compression backend (keeps `polyfun-server-http` free of FFI). -/
structure ResponseCompressor where
  /-- Content-Encoding token (e.g. `"gzip"`, `"br"`, `"deflate"`). -/
  encoding : String
  /-- Minimum uncompressed byte size before attempting compression. -/
  minBytes : Nat := 1024
  /-- Pure compression function returning `none` if compression fails or is skipped. -/
  compress : ByteArray → Option ByteArray

/-- Check whether `Accept-Encoding` headers permit `encoding` with quality `> 0`. -/
def acceptsEncoding (acceptEncodingVals : List String) (encoding : String) : Bool :=
  let target := asciiToLower encoding.trimAscii.toString
  if target.isEmpty || acceptEncodingVals.isEmpty then false
  else
    let entries := acceptEncodingVals.flatMap fun raw ↦
      (raw.splitOn ",").filterMap fun seg ↦
        match seg.splitOn ";" with
        | [] => none
        | name :: params =>
          let tok := asciiToLower name.trimAscii.toString
          if tok.isEmpty then none
          else
            let qParam? := params.findSome? fun p ↦
              match p.splitOn "=" with
              | [k, v] => if asciiToLower k.trimAscii.toString == "q" then some v else none
              | _ => none
            some (tok, match qParam? with | none => some 1000 | some qs => parseQuality? qs)
    let exacts := entries.filter fun (t, _) ↦ t == target
    let matches_ := if !exacts.isEmpty then exacts else entries.filter fun (t, _) ↦ t == "*"
    !matches_.isEmpty && matches_.all fun (_, q?) ↦
      match q? with | some q => q > 0 | none => false

/-- Returns `true` iff any `Cache-Control` header line includes the `no-transform` directive. -/
def hasNoTransform (headers : List (String × String)) : Bool :=
  (lookupHeaderAll headers "cache-control").any fun v ↦
    (v.splitOn ",").any fun dir ↦ asciiToLower dir.trimAscii.toString == "no-transform"

/-- Pure response-body transformation performed by `compressionMiddleware`. Skips `HEAD`
responses, respects existing `Content-Encoding`, `Cache-Control: no-transform`, and `minBytes`,
strips stale `Content-Length`, and weakens strong `ETag` headers when compressing. -/
def compressResponse (compressor : ResponseCompressor) (wants : Bool)
    (resp : HttpResponse HttpBody) (isHead : Bool := false) : HttpResponse HttpBody :=
  let enc := asciiToLower compressor.encoding.trimAscii.toString
  if isHead || enc.isEmpty || (lookupHeader resp.headers "content-encoding").isSome ||
      hasNoTransform resp.headers then resp
  else
    let candidate? : Option (String × ByteArray) := match resp.body with
      | .empty => none
      | .json j => some ("application/json", j.compress.toUTF8)
      | .raw ct bs => some (ct, bs)
    match candidate? with
    | none => resp
    | some (ct, rawBytes) =>
      if rawBytes.size < compressor.minBytes then resp
      else
        let varyHdrs := appendVaryHeader resp.headers "Accept-Encoding"
        if !wants then { resp with headers := varyHdrs }
        else match compressor.compress rawBytes with
          | some compressed =>
            if compressed.size < rawBytes.size then
              let hdrs := weakenEtagHeaders (stripHeader varyHdrs "content-length")
              { resp with headers := ("content-encoding", enc) :: hdrs, body := .raw ct compressed }
            else { resp with headers := varyHdrs }
          | none => { resp with headers := varyHdrs }

/-- `compressResponse` never double-compresses a response that already has `Content-Encoding`. -/
theorem compressResponse_preserves_existing_encoding (compressor : ResponseCompressor)
    (wants : Bool) (resp : HttpResponse HttpBody) (isHead : Bool := false)
    (hEnc : (lookupHeader resp.headers "content-encoding").isSome = true) :
    compressResponse compressor wants resp isHead = resp := by
  simp [compressResponse, hEnc]

/-- `compressResponse` never compresses `HEAD` responses. -/
theorem compressResponse_skips_head (compressor : ResponseCompressor)
    (wants : Bool) (resp : HttpResponse HttpBody) :
    compressResponse compressor wants resp true = resp := by
  simp [compressResponse]

/-- Lens underlying `compressionMiddleware`. -/
@[simps]
def compressionLens (compressor : ResponseCompressor) :
    Lens (HttpWire HttpBody) (HttpWire HttpBody) :=
  Lens.mk id fun req resp ↦
    let wants :=
      acceptsEncoding (lookupHeaderAll req.headers "accept-encoding") compressor.encoding
    compressResponse compressor wants resp (req.method == .head)

/-- Pure response compression middleware embedded via `Middleware.ofLens`. -/
abbrev compressionMiddleware (compressor : ResponseCompressor) :
    Middleware (HttpWire HttpBody) (HttpWire HttpBody) :=
  Middleware.ofLens (compressionLens compressor)

/-- `compressionMiddleware` invokes the downstream handler at most once per request. -/
theorem compressionMiddleware_withinCharge (compressor : ResponseCompressor) :
    (compressionMiddleware compressor).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  Handler.withinCharge_ofLens (compressionLens compressor) (fun _ ↦ 1)

end PolyFunServer.Http
