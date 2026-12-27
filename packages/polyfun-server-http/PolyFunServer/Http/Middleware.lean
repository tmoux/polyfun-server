module

public import PolyFun.PFunctor.Handler.Charge
public import PolyFunServer.Core
public import PolyFunServer.Api.Middleware
public import PolyFunServer.Api.Negotiation

/-!
# Pure HTTP server middleware

Polynomial-functor middleware over `HttpWire HttpBody` with kernel-verified charge bounds:

* `CorsConfig` / `corsMiddleware`: CORS handling including `OPTIONS` preflight short-circuiting
  (`204 No Content`), explicit origin allowlists, duplicate-`Origin` rejection, strict
  `allowCredentials` safety (never emitting `*` with credentials, even on `Origin: *`), and
  cache-safe `Vary` header updates.
* `SecurityHeadersConfig` / `securityHeadersMiddleware`: standard defensive response headers
  added without overwriting handler-supplied headers.
* `TrustedProxyConfig` / `extractTrustedClientIp` / `trustedProxyMiddleware`: right-to-left
  `X-Forwarded-For` extraction restricted strictly to configured trusted direct peers, with
  port stripping and case-insensitive IPv6 matching.
* `ResponseCompressor` / `compressionMiddleware`: pluggable pure response-compression hook
  honoring all `Accept-Encoding` lines, quality weights (explicit `q=0` always denies),
  `Cache-Control: no-transform`, `Content-Encoding` preservation, and `Content-Length` cleanup.
-/

@[expose] public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Core PolyFunServer.Api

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
  if parts.any (fun p ↦ asciiToLower p == tokenLower || p == "*") then
    headers
  else
    let rest := headers.filter fun (k, _) ↦ normalizeHeaderName k != "vary"
    let combined := String.intercalate ", " (parts ++ [token])
    ("vary", combined) :: rest

/-- Insert `(name, value)` into `headers` only if `name` is not already present
(case-insensitively). -/
def addHeaderIfAbsent (headers : List (String × String)) (name value : String) :
    List (String × String) :=
  if (lookupHeader headers name).isSome then headers
  else (normalizeHeaderName name, value) :: headers

/-- Remove all occurrences of header `name` (case-insensitively). -/
def stripHeader (headers : List (String × String)) (name : String) : List (String × String) :=
  let target := normalizeHeaderName name
  headers.filter fun (k, _) ↦ normalizeHeaderName k != target

/-! ## CORS middleware -/

/-- Configuration for `corsMiddleware`. -/
structure CorsConfig where
  /-- Permitted origin values (e.g. `["https://app.example"]`), or `["*"]` to allow any origin. -/
  allowedOrigins : List String := []
  /-- Whether to emit `Access-Control-Allow-Credentials: true`. When `true`, `*` is never
  emitted as `Access-Control-Allow-Origin`; only concrete non-`*` matched origins are reflected. -/
  allowCredentials : Bool := false
  /-- Methods listed in `Access-Control-Allow-Methods` on preflight responses. -/
  allowedMethods : List Std.Http.Method := [.get, .post, .put, .patch, .delete, .options]
  /-- Request headers listed in `Access-Control-Allow-Headers` on preflight responses. -/
  allowedHeaders : List String := ["content-type", "authorization"]
  /-- Response headers exposed via `Access-Control-Expose-Headers`. -/
  exposedHeaders : List String := []
  /-- Optional preflight cache duration (`Access-Control-Max-Age`). -/
  maxAgeSeconds : Option Nat := none
  deriving Repr

/-- Whether CORS responses may vary by request `Origin` (always `true` unless the policy
is an unrestricted non-credentialed wildcard `["*"]`). -/
def CorsConfig.variesByOrigin (cfg : CorsConfig) : Bool :=
  cfg.allowCredentials || cfg.allowedOrigins != ["*"]

/-- Determine the `Access-Control-Allow-Origin` header value for an incoming `Origin` header,
returning `none` when the origin is rejected. Never returns `some "*"` when
`cfg.allowCredentials = true`, even if `origin = "*"` and `"*" ∈ cfg.allowedOrigins`. -/
def CorsConfig.resolveOrigin (cfg : CorsConfig) (origin : String) : Option String :=
  if origin == "*" && cfg.allowCredentials then
    none
  else if cfg.allowedOrigins.contains origin then
    some origin
  else if cfg.allowedOrigins.contains "*" && !cfg.allowCredentials then
    some "*"
  else
    none

/-- Safety invariant: `CorsConfig.resolveOrigin` never emits `"*"` when credentials are enabled. -/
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
def CorsConfig.preflightResponse (cfg : CorsConfig) (allowOrigin : String) :
    HttpResponse HttpBody :=
  let methods := String.intercalate ", " (cfg.allowedMethods.map toString)
  let base :=
    [ ("access-control-allow-origin", allowOrigin)
    , ("access-control-allow-methods", methods) ]
  let reqHdrs :=
    if cfg.allowedHeaders.isEmpty then []
    else [("access-control-allow-headers", String.intercalate ", " cfg.allowedHeaders)]
  let cred :=
    if cfg.allowCredentials then [("access-control-allow-credentials", "true")] else []
  let maxAge :=
    match cfg.maxAgeSeconds with
    | none => []
    | some secs => [("access-control-max-age", toString secs)]
  let hdrs := base ++ reqHdrs ++ cred ++ maxAge
  let hdrs := if cfg.variesByOrigin then appendVaryHeader hdrs "Origin" else hdrs
  let hdrs := appendVaryHeader hdrs "Access-Control-Request-Method"
  let hdrs := appendVaryHeader hdrs "Access-Control-Request-Headers"
  { status := .noContent, headers := hdrs, body := .empty }

/-- Pure CORS middleware. Short-circuits matching `OPTIONS` preflight requests with
`204 No Content` (or `403 Forbidden` when disallowed or when duplicate `Origin` headers occur),
and attaches deduplicated CORS and cache-safe `Vary: Origin` headers to responses. -/
@[simps]
def corsMiddleware (cfg : CorsConfig) : Middleware (HttpWire HttpBody) (HttpWire HttpBody) where
  toFun req :=
    let addOriginVary (resp : HttpResponse HttpBody) : HttpResponse HttpBody :=
      if cfg.variesByOrigin then { resp with headers := appendVaryHeader resp.headers "Origin" }
      else resp
    let isPreflight :=
      req.method == .options && (lookupHeader req.headers "access-control-request-method").isSome
    match lookupHeaderAll req.headers "origin" with
    | [] => FreeM.liftBind req (fun resp ↦ FreeM.pure (addOriginVary resp))
    | _ :: _ :: _ =>
      if isPreflight then
        let errResp := (HttpError.forbidden "duplicate Origin header").toHttpResponse
        FreeM.pure (addOriginVary errResp)
      else
        FreeM.liftBind req (fun resp ↦ FreeM.pure (addOriginVary resp))
    | [origin] =>
      match cfg.resolveOrigin origin with
      | none =>
        if isPreflight then
          let errResp := (HttpError.forbidden "CORS origin not allowed").toHttpResponse
          FreeM.pure (addOriginVary errResp)
        else
          FreeM.liftBind req (fun resp ↦ FreeM.pure (addOriginVary resp))
      | some allowOrigin =>
        if isPreflight then
          FreeM.pure (cfg.preflightResponse allowOrigin)
        else
          FreeM.liftBind req fun resp ↦
            let cleaned := stripCorsResponseHeaders resp.headers
            let merged := cfg.normalHeaders allowOrigin ++ cleaned
            FreeM.pure (addOriginVary { resp with headers := merged })

/-- `corsMiddleware` invokes the downstream handler at most once per request. -/
theorem corsMiddleware_withinCharge (cfg : CorsConfig) :
    (corsMiddleware cfg).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [corsMiddleware_apply]
  cases lookupHeaderAll req.headers "origin" with
  | nil => exact ⟨Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩
  | cons origin rest =>
    cases rest with
    | nil =>
      cases cfg.resolveOrigin origin <;> dsimp only <;> split <;> simp
    | cons _ _ =>
      dsimp only; split <;> simp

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

/-- Apply defensive HTTP security headers without overwriting headers already set by the
downstream handler. -/
@[simps]
def securityHeadersMiddleware (cfg : SecurityHeadersConfig := {}) :
    Middleware (HttpWire HttpBody) (HttpWire HttpBody) where
  toFun req :=
    FreeM.liftBind req fun resp ↦
      let h := resp.headers
      let h := match cfg.contentTypeOptions with
        | some v => addHeaderIfAbsent h "x-content-type-options" v
        | none => h
      let h := match cfg.frameOptions with
        | some v => addHeaderIfAbsent h "x-frame-options" v
        | none => h
      let h := match cfg.referrerPolicy with
        | some v => addHeaderIfAbsent h "referrer-policy" v
        | none => h
      let h := match cfg.hsts with
        | some v => addHeaderIfAbsent h "strict-transport-security" v
        | none => h
      let h := match cfg.contentSecurityPolicy with
        | some v => addHeaderIfAbsent h "content-security-policy" v
        | none => h
      FreeM.pure { resp with headers := h }

/-- `securityHeadersMiddleware` invokes the downstream handler at most once per request. -/
theorem securityHeadersMiddleware_withinCharge (cfg : SecurityHeadersConfig := {}) :
    (securityHeadersMiddleware cfg).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  exact ⟨Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩

/-! ## Trusted-proxy IP extraction middleware -/

/-- Normalize an IP string for exact comparison (trim ASCII whitespace and lowercase hex). -/
def normalizeIp (s : String) : String :=
  asciiToLower s.trimAscii.toString

/-- Strip any valid numeric `:port` suffix from an IPv4 (`"127.0.0.1:54321"`) or bracketed IPv6
(`"[::1]:54321"`) socket address string and lowercase the host. Returns `none` when empty or
malformed (e.g. `":80"`, `"[]:80"`, `"[::1]junk"`, `"127.0.0.1:abc"`). -/
def stripAddressPort (addr : String) : Option String :=
  let s := addr.trimAscii.toString
  if s.isEmpty then none
  else if s.startsWith "[" then
    match (s.drop 1).toString.splitOn "]" with
    | [ip, suffix] =>
      if ip.isEmpty then none
      else if suffix.isEmpty then some (asciiToLower ip)
      else if suffix.startsWith ":" then
        let port := (suffix.drop 1).toString
        if !port.isEmpty && port.toList.all Char.isDigit then some (asciiToLower ip)
        else none
      else none
    | _ => none
  else
    match s.splitOn ":" with
    | [ip, port] =>
      if ip.isEmpty || port.isEmpty || !port.toList.all Char.isDigit then none
      else some (asciiToLower ip)
    | [_] => some (asciiToLower s)
    | _ =>
      -- Bare IPv6 address (contains ≥ 2 colons and no brackets).
      some (asciiToLower s)

/-- Configuration for `trustedProxyMiddleware`. -/
structure TrustedProxyConfig where
  /-- Exact IP addresses of trusted reverse proxies whose `X-Forwarded-For` headers may be
  consulted. Direct peers not in this list have all forwarding headers ignored. -/
  trustedProxies : List String := []
  /-- Maximum number of `X-Forwarded-For` hops inspected from the right (guards against
  oversized header abuse). -/
  maxHops : Nat := 16
  deriving Repr

/-- Extract the effective client IP from `req`. Only inspects `X-Forwarded-For` when the direct
TCP peer IP (`req.remoteAddr`) matches `cfg.trustedProxies` (case-insensitively), walking at most
`cfg.maxHops` hops from right to left (stripping optional ports) and returning the rightmost
untrusted IP. Falls back to `peerIp` when no untrusted hop is found within `maxHops`. -/
def extractTrustedClientIp (cfg : TrustedProxyConfig) (req : HttpRequest HttpBody) :
    Option String :=
  let trusted := cfg.trustedProxies.map normalizeIp
  match req.remoteAddr.bind stripAddressPort with
  | none => none
  | some peerIp =>
    if !trusted.contains peerIp then
      some peerIp
    else
      let xffValues := lookupHeaderAll req.headers "x-forwarded-for"
      let hops := xffValues.flatMap fun v ↦
        (v.splitOn ",").filterMap stripAddressPort
      let bounded := hops.reverse.take cfg.maxHops
      match bounded.find? (fun ip ↦ !trusted.contains ip) with
      | some clientIp => some clientIp
      | none => some peerIp

/-- Rewrite `req.remoteAddr` using `extractTrustedClientIp` so downstream middleware (such as
rate limiters) sees the verified client IP behind trusted reverse proxies. -/
@[simps]
def trustedProxyMiddleware (cfg : TrustedProxyConfig) :
    Middleware (HttpWire HttpBody) (HttpWire HttpBody) where
  toFun req :=
    let req' :=
      match extractTrustedClientIp cfg req with
      | some ip => { req with remoteAddr := some ip }
      | none => req
    FreeM.liftBind req' FreeM.pure

/-- `trustedProxyMiddleware` invokes the downstream handler at most once per request. -/
theorem trustedProxyMiddleware_withinCharge (cfg : TrustedProxyConfig) :
    (trustedProxyMiddleware cfg).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  exact ⟨Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩

/-- Direct peers outside `cfg.trustedProxies` always ignore `X-Forwarded-For`. -/
theorem extractTrustedClientIp_untrusted (cfg : TrustedProxyConfig)
    (req : HttpRequest HttpBody) (peerIp : String)
    (hPeer : req.remoteAddr.bind stripAddressPort = some peerIp)
    (hUntrusted : (cfg.trustedProxies.map normalizeIp).contains peerIp = false) :
    extractTrustedClientIp cfg req = some peerIp := by
  unfold extractTrustedClientIp
  rw [hPeer]
  dsimp only
  rw [hUntrusted]
  rfl

/-! ## Pluggable response compression middleware -/

/-- Pure pluggable response-compression backend (keeps `polyfun-server-http` free of native
compression FFI). -/
structure ResponseCompressor where
  /-- Content-Encoding token (e.g. `"gzip"`, `"br"`, `"deflate"`). -/
  encoding : String
  /-- Minimum uncompressed byte size before attempting compression. -/
  minBytes : Nat := 1024
  /-- Pure compression function returning `none` if compression fails or is skipped. -/
  compress : ByteArray → Option ByteArray

/-- Check whether all `Accept-Encoding` header lines permit `encoding` (with quality `> 0`).
When duplicate entries name `encoding`, the lowest quality wins (so an explicit `q=0` always
rejects). A malformed `q=` parameter on an explicit entry rejects that encoding rather than
falling back to `*`. -/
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
            match qParam? with
            | none => some (tok, some 1000)
            | some qs => some (tok, parseQuality? qs)
    let exacts := entries.filter fun (t, _) ↦ t == target
    if !exacts.isEmpty then
      exacts.all fun (_, q?) ↦
        match q? with
        | some q => q > 0
        | none => false
    else
      let wilds := entries.filter fun (t, _) ↦ t == "*"
      if wilds.isEmpty then false
      else
        wilds.all fun (_, q?) ↦
          match q? with
          | some q => q > 0
          | none => false

/-- Returns `true` iff any `Cache-Control` header line includes the `no-transform` directive. -/
def hasNoTransform (headers : List (String × String)) : Bool :=
  (lookupHeaderAll headers "cache-control").any fun v ↦
    (v.splitOn ",").any fun dir ↦ asciiToLower dir.trimAscii.toString == "no-transform"

/-- Pure response-body transformation performed by `compressionMiddleware`. Respects existing
`Content-Encoding`, `Cache-Control: no-transform`, and `compressor.minBytes`, emits lowercase
`Content-Encoding`, strips stale `Content-Length`, and keeps the compressed payload only when it
strictly shrinks the response body. -/
def compressResponse (compressor : ResponseCompressor) (wants : Bool)
    (resp : HttpResponse HttpBody) : HttpResponse HttpBody :=
  let enc := asciiToLower compressor.encoding.trimAscii.toString
  if enc.isEmpty || (lookupHeader resp.headers "content-encoding").isSome ||
      hasNoTransform resp.headers then
    resp
  else
    let candidate? : Option (String × ByteArray) :=
      match resp.body with
      | .empty => none
      | .json j => some ("application/json", j.compress.toUTF8)
      | .raw ct bs => some (ct, bs)
    match candidate? with
    | none => resp
    | some (ct, rawBytes) =>
      if rawBytes.size < compressor.minBytes then
        resp
      else
        let varyHdrs := appendVaryHeader resp.headers "Accept-Encoding"
        if !wants then
          { resp with headers := varyHdrs }
        else
          match compressor.compress rawBytes with
          | some compressed =>
            if compressed.size < rawBytes.size then
              { resp with
                headers := ("content-encoding", enc) :: stripHeader varyHdrs "content-length"
                body := .raw ct compressed }
            else
              { resp with headers := varyHdrs }
          | none => { resp with headers := varyHdrs }

/-- `compressResponse` never double-compresses a response that already has `Content-Encoding`. -/
theorem compressResponse_preserves_existing_encoding (compressor : ResponseCompressor)
    (wants : Bool) (resp : HttpResponse HttpBody)
    (hEnc : (lookupHeader resp.headers "content-encoding").isSome = true) :
    compressResponse compressor wants resp = resp := by
  simp [compressResponse, hEnc]

/-- Pure response compression middleware wrapping a `ResponseCompressor`. -/
@[simps]
def compressionMiddleware (compressor : ResponseCompressor) :
    Middleware (HttpWire HttpBody) (HttpWire HttpBody) where
  toFun req :=
    let wants :=
      acceptsEncoding (lookupHeaderAll req.headers "accept-encoding") compressor.encoding
    FreeM.liftBind req fun resp ↦ FreeM.pure (compressResponse compressor wants resp)

/-- `compressionMiddleware` invokes the downstream handler at most once per request. -/
theorem compressionMiddleware_withinCharge (compressor : ResponseCompressor) :
    (compressionMiddleware compressor).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  exact ⟨Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩

end PolyFunServer.Http
