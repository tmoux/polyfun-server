# polyfun-server

Web, HTTP/1.1, and session-typed protocol library in Lean 4 built on
[`Verified-zkEVM/PolyFun`](https://github.com/Verified-zkEVM/PolyFun).

## Package Architecture

```text
polyfun-server-schema            (zero PolyFun/Mathlib deps)
polyfun-server-core
├── polyfun-server-seal          (also depends on schema; zero PolyFun/Mathlib deps)
│   └── polyfun-server-crypto    (depends on schema, seal + libsodium)
├── polyfun-server-api           (depends on schema, core)
│   ├── polyfun-server-http      (depends on schema, core, api)
│   │   ├── polyfun-server-tls   (also depends on schema, core, api + OpenSSL)
│   │   ├── polyfun-server-auth  (also depends on schema, core, seal, api)
│   │   │   └── polyfun-server-sqlite (also depends on core, seal + leansqlite)
│   │   ├── polyfun-server-throttle (also depends on core, api)
│   │   └── polyfun-server-biscuit  (schema, core, seal, api, auth + biscuit-lean/sodium/crypto)
└── examples/
    ├── password-manager/        (all libs except biscuit/tls + Cli)
    └── biscuit-docs/            (all libs except tls + Cli)
```

## Packages

- `packages/polyfun-server-schema` (`PolyFunServer.Schema`):
  - Closed `Type 0` wire schema universe (`Scalar`, `Schema` / `Entries` using `List.Pairwise`,
    `Schema.WFFor` / `Entries.WFFor` parameterized by `JsonEncodingOptions`), tail-recursive
    RFC 3986 percent-encoding, path-segment, and base64url codecs, unified canonical JSON codec
    (`encodeJsonWith` / `decodeJsonWith` with `TagStyle` and `OptionStyle`), verified unified
    binary codec (`encodeBinary` / `decodeBinary` / `decodeBinaryBounded` with UTF-8 strings,
    cumulative node budget, and `decodeBinary_encodeBinary`), `HasAtom` / `HasSchema` /
    `Lawful*` / `Wire` classes with `NonEmptyString` / `BoundedString` / `NoNulString` and
    `ofPrism` / `ofRetraction` combinators, `deriving HasSchema, LawfulHasSchema, Wire` handlers,
    `Std.ExtTreeMap`-backed canonical `JsonMap α`, canonical recursive `JsonVal` and `RecSchema`
    (with `RecSchema.WF`, `HasSchema.ofRecPrism`, and `LawfulHasSchema.ofRecPrism`), and
    round-trip soundness theorems.
- `packages/polyfun-server-core` (`PolyFunServer.Core`):
  - `TokenUsage` (`borrow` / `spawn` / `consume`), `Core.focus` optics (`focusSigmaLens`,
    `focusReindexing`, `lensSigmaLens`, `reindexingSigmaLens`, `sumSigmaEquiv`),
    universe-polymorphic `TransitionSpec` (`Step` / `Steps` via `Relation.ReflTransGen`) and
    `Protocol`, `Server` coalgebras over `TransitionSpec`, `Client` / `ClientFamily` /
    `ClientIndexed` with `do`-notation, and `runSession` / `runSessionVal` / `runSessionIndexed`
    (`runSession_imap`, `attachSteps`, `freeM_liftM_liftBind`).
  - `PolyFunServer.Core.Middleware`: `Middleware Outer Inner` and `StatefulMiddleware` as free
    handlers (`apply`, `andThen`, `ofLens`, `sumMap`, `onLeft`, `onRight`), `WithCtx`
    request-scoped context (`forget`, `ignoring`, `provide`, `map`, `curryEquiv`),
    `Protocol.withError` and `Server.ofExceptT`, `CommandSubstitution.toMiddleware`
    (`toMiddleware_toSubstitution`, `runSession_toMiddleware`), `Adapter` (`link`,
    `andThenServer`), `runSessionExcept` / `runSessionValExcept`, and the generic
    `runSession_simulate` / `runSessionVal_simulate` lemmas.
- `packages/polyfun-server-seal` (`PolyFunServer.Seal`):
  - Pure `Sealer` interface (`mint` / `verify`) with completeness law
    `Sealer.Lawful.verify_mint`, `ByteCodec` (`ByteCodec.json`,
    kernel-verified `ByteCodec.binary` and `ByteCodec.binaryBounded`),
    `SealedToken` compact text encoding (`ofText_toText`), pure-Lean SHA-256,
    HMAC-SHA256, and verified constant-time comparison (`constantTimeEq`,
    `constantTimeEq_eq_true_iff`), `Sealer.hmac` (`hmac_verify_eq_ok_iff`),
    zero-downtime key rotation (`KeyRing`, `KeyedToken`, `Sealer.hmacKeyRing`,
    `GenericKeyRing.rotate?` / `prune` with rotation-preservation theorems), and
    test-only `Sealer.unsigned`.
- `packages/polyfun-server-crypto` (`PolyFunServer.Crypto`):
  - Optional native `libsodium` cryptography backend providing constant-time
    `Sodium.sha256`, RFC 2104 streaming `Sodium.hmacSha256` (arbitrary key
    lengths, state wiped with `sodium_memzero`), `Sodium.constantTimeEq`
    (`sodium_memcmp`), Argon2id password hashing (`Sodium.Argon2Params`), and
    drop-in `sodiumHmacSealer` / `sodiumKeyRingSealer` wire-compatible with
    `PolyFunServer.Seal` (intentionally without `Sealer.Lawful` instances
    because `Sodium.*` are opaque native bindings).
- `packages/polyfun-server-tls` (`PolyFunServer.Tls`):
  - Optional OpenSSL TLS 1.2+ sans-I/O `BIO_s_mem` transport wrapping `Std.Http`
    servers and clients over HTTPS with reusable `TlsClientCtx`.
- `packages/polyfun-server-biscuit` (`PolyFunServer.Biscuit`, `PolyFunServer.Biscuit.Http`):
  - Optional Ed25519 Biscuit token backend for `Sealer` backed by
    `biscuit-lean` (with `libsodium` and `libcrypto`), providing `BiscuitToken`,
    `TokenTextCodec.biscuitToken`, least-privilege `BiscuitPublicKeyRing`,
    collision-safe `BiscuitKeyRing` (using `GenericKeyRing.containsKid` /
    `rotate?` / `prune`), strict block-0 unique claims extraction
    (`extractAuthorityClaims_eq_ok_iff`), extra-authority validation, and
    bounded decode limits.
  - Opt-in `PolyFunServer.Biscuit.Http`: single-pass Datalog HTTP-fact
    authorization (`biscuitPolicyMiddleware`) plus `SessionAuth.biscuit`
    and `SessionAuth.biscuitVerifier` for direct `HttpApp.ofService` assembly.
- `packages/polyfun-server-api` (`PolyFunServer.Api`):
  - Pure typed HTTP wire model (`HttpBody`, `HttpRequest`, `HttpResponse`,
    `HttpWire`) over `Std.Http.Method` and `Std.Http.Status`, typed response &
    error codecs (`ErrorStatus`, `HttpResponseCodec`,
    `LawfulHttpResponseCodec`, `WithHeader`, `StatusTag`
    (`UnwrapStatus`/`UnwrapStatusFamily`), `Created`, `Accepted`, `NoContent`,
    `WithStatus`, `PlainText` with `Coe String PlainText`, `HttpError` (with `deriving ErrorStatus` / `HttpError`),
    `RouteError.unauthorized` / `.forbidden`), modular first-class combinator DSL
    (`Wire`, `Error`, `Form`, `Multipart`, `Response`, `Negotiation`,
    `Parts`, `Request`, `Endpoint`, `Spec`, `Syntax`, `Verify`), `ApiM`,
    curried `refine`, `EndpointMeta`, inline `when`/`guard`/`rateCost`/
    `noRateLimit`/`tag`, `when%` / `prism%`, `:>` / `:<|>`, slash-delimited
    mount paths, unified `SlotKind`/`FromSlot`/`MultiSlot` request slots,
    `RespFamily` (`.const` / `.dep`) with `LawfulRespCodec`, `ApiSpec.focus` /
    `focusOptic` / `focusBorrow`, `borrowSafe` / `allBorrow` / `hasBorrow`,
    `routes` / `service` emitting `VerifiedApiGroup` / `VerifiedRoutes` /
    `VerifiedServiceGroup` (paired with `ServiceHandlers` and `ServicePolicies`,
    exposing `.Server`, `.Policies`, `.policyMatcher`, `.metaRateMatcher`,
    `.allBorrow`, and stateless `.client`/`.loopbackClient`/`.testClient`),
    deterministic `RouteTrie` (`httpServer`, `httpServerExcept`, `httpClient`,
    `ApiSpec.WellFormedAt`, `ApiSpec.toProtocol`), `Lawful` typeclass with
    `api_lawful` tactic, opt-in static introspection
    (`PolyFunServer.Api.Introspect`: `formatRouteTable`, Draft 2020-12 JSON
    Schema, `OpenApiSecurity`, manifest, DOT/Mermaid export), and split soundness modules
    (`Soundness.Parts`, `Soundness.Route`, `Soundness.Middleware`).
- `packages/polyfun-server-http` (`PolyFunServer.Http`, `PolyFunServer.Http.OpenApi`):
  - Re-exports `PolyFunServer.Schema` and `PolyFunServer.Api`.
  - Real async HTTP/1.1 TCP server and client built on Lean 4.37's `Std.Http`
    (`startServer`, `serveBlocking`, `withServer`, `sendHttpRequest`,
    `tcpHttpClient`, `apiStatelessClient`, `HttpClient.client`, `HttpClient.ofApp`,
    `HttpApp.ofRoutes`, `HasStatelessRoutes`, `HttpClientError`,
    `VerifiedApi.{client,loopbackClient,testClient}`,
    `VerifiedApiGroup.{client,loopbackClient,testClient}`),
    composable `HttpApp` (`withMaxBodySize`, `withSecurityHeaders`, `withCors`),
    `ServerConfig` and `ClientConfig` (`parseHostAddr`), thread-safe keep-alive
    `HttpPool` (`PoolConfig`, `maxInFlight`, `acquireTimeoutMs`, stale-socket
    retry, idle eviction, `HttpPool.withPool`), streaming bodies and SSE
    (`Http.Stream`), HTTP middleware and observability (`Http.Middleware`,
    `Http.Observability`), wall-clock and monotonic `IO` clocks, and lossless
    wire conversions.
  - Opt-in `PolyFunServer.Http.OpenApi` (`HttpApp.withOpenApi`,
    `HttpApp.withServiceOpenApi`, excluded from the default `PolyFunServer.Http`
    umbrella).
- `packages/polyfun-server-auth` (`PolyFunServer.Auth`, `PolyFunServer.Auth.Http`):
  - Session-token state removal as middleware: `TokenClaims`, infrastructure effects
    (`ClockE`, `NullifierE`, `IssueE`, `VerifyE`), `TokenStore`, record-shaped
    `AuthInfra` (`toHandler`, `withApp`, `withServer`, `mapTarget`), `StatelessF` /
    `ProtocolCodec`, `AuthConfig` (`expiry` / `ofTtl` / `constTtl`, optional
    `.borrow` revocation check closing post-logout/post-lock token reuse),
    `compile` (decode before consume, burn before handler on `.consume`),
    `clientMiddleware` and `authAdapter`, in-memory `refBackend`,
    `compile_atMostOneAppCall`, round-trip theorems `runRemote_compile` /
    `runRemoteVal_compile`, and ideal-world adversarial safety theorems
    (`ideal_step_safe`, `ideal_step_minted`, `ideal_step_error_unchanged`,
    `ideal_run_safe`).
  - `PolyFunServer.Auth.Http` (split into `Codec`, `Bearer`, `Cookie`, `Client`, `Mount`):
    bridges stateful `ApiSpec S S` onto `ProtocolCodec` (`ApiSpec.toProtocolCodec`,
    `toProtocolCodec_lawful`), bounded-by-default `TokenTextCodec.{sealedToken,keyedToken}`,
    shared `TokenWireCodec` and `decodeAuthErrorHeader`, RFC 9110 `Authorization: Bearer`
    middleware (`bearerServerMiddleware`, `bearerClientMiddleware`,
    `bearerClient_apply_bearerServer_apply`), RFC 6265 session-cookie middleware
    (`CookieConfig`, `SameSite`, `CookieAttrs`, `SetCookie`, `extractSessionCookie`,
    `cookieServerMiddleware`, `cookieClientMiddleware`,
    `cookieClient_apply_cookieServer_ok`), flat `RespFamily`- and
    `Transition`-driven `ServiceClient` / `StoredServiceClient` with
    `AuthClientError`, `VerifiedServiceGroup.Client` / `.SessionClient`,
    `SessionStore` (`memory`, `0600` `atomicFile`),
    `HttpClient.toTypedWireHandler`, `Endpoint.callSession`,
    `VerifiedServiceGroup.{client,loopbackClient,withLoopbackClient,testClient}`,
    `{sessionClient,loopbackSessionClient,withLoopbackSessionClient,testSessionClient}`,
    `{cookieClient,loopbackCookieClient,withLoopbackCookieClient,testCookieClient}`,
    and `{cookieSessionClient,loopbackCookieSessionClient,withLoopbackCookieSessionClient,testCookieSessionClient}`,
    `SessionHandle Tok s` / `callHandleRecover`, `ServiceRuntimeConfig`,
    `SessionAuth` / `SessionAuth.{hmac,hmacKeyRing,hmacCookie,hmacKeyRingCookie}` /
    `HttpApp.ofService`, `ApiSpec.DisjointWith`, `mountPublicAndSession` (with
    merged `405 Allow` headers), and `Std.Mutex`-backed `TokenStore.concurrentRef` /
    `concurrentRefBackend` / `AuthInfra.concurrentRef`.
- `packages/polyfun-server-throttle` (`PolyFunServer.Throttle`, `PolyFunServer.Throttle.Http`):
  - Rate-limiting middleware `throttle` over `RateLimitE` (`throttle_unkeyed`,
    `throttle_keyed`, `throttle_allow`, `throttle_deny`, `throttle_withinCharge`)
    and pure fixed-window reference backend `fixedWindow` (`step_allow_iff`,
    `step_deny_iff`, `runTrace_admittedCost_le`,
    `runTrace_keyMonotone_admittedCost_le`, `runTrace_monotone_admittedCost_le`).
  - `PolyFunServer.Throttle.Http`: HTTP adapter (`HttpThrottleConfig`,
    `RateLimitConfig`, `HasRateMatcher`, `HttpApp.withRateLimit`,
    `HttpApp.withRateLimitFor`,
    `ThrottlePolicy.ofMatcher`, `HttpApp.withThrottle`, `httpThrottle`,
    `httpThrottle_withinCharge`), RFC 9110 `Retry-After` helpers,
    `extractClientIp`, and bounded evicting `Std.Mutex`-backed
    `mkConcurrentFixedWindow` (`BoundedWindowState`, `stepBounded`,
    `stepBounded_size_le`, fail-closed `maxKeys` bound).
- `packages/polyfun-server-sqlite` (`PolyFunServer.Sqlite`, `PolyFunServer.Sqlite.Auth`):
  - Persistent WAL-mode SQLite infrastructure (`leansqlite`) providing
    `SqliteStore`, `tokenStore`, `withDb`, `withTx`, exception-safe `withStmt`,
    owner-only `restrictOwnerOnly` (`0600`), input validators (`natToInt64?`,
    `hasNoNul`, `isValidIdentifier`), atomic monotonic `nextTokenId`,
    fail-closed `pruneExpiredNullifiers`, and `nullifierHandler` /
    `revocationCheckHandler` / `issueHandler`.
  - Opt-in `PolyFunServer.Sqlite.Auth`: `SqliteStore.hmacAuth` and
    `SqliteStore.hmacCookieAuth` turnkey HMAC `KeyRing` session adapters
    (excluded from the base `PolyFunServer.Sqlite` umbrella).
- `examples/password-manager/` (`password-manager` — `PasswordManager`,
  `vault_server`, `vault_cli`, `password_manager_test`):
  - End-to-end persistent concurrent password manager built on
    `PolyFunServer.Sqlite.SqliteStore`, `PolyFunServer.Sqlite.Auth`,
    `PolyFunServer.Crypto.Sodium` Argon2id password hashing, RFC 6238
    TOTP-SHA256 MFA with atomic replay protection, `BoundedString` DTOs,
    `deriving Wire, HttpError`, cohesive `service` DSL (`VaultService`) with
    inline `| noRateLimit` / `| tag "auth"` metadata and `PUnit`-elided
    `| when` transitions, ownership-refined dependent response types
    (`OwnedEntry`, `OwnedEntries`, `OwnedExport`), flat `VaultService.Server IO`,
    `ServiceRuntimeConfig` / `RateLimitConfig`, `HttpApp.ofService` +
    `store.sql.hmacAuth` + zero-repeat `HttpApp.withRateLimit`, key-rotating
    `KeyRing` + `KeyedToken` + `ByteCodec.binary` (`Sealer.Lawful`),
    `SessionStore.atomicFile` + `VaultService.loopbackSessionClient` in
    `vault_cli`, `VaultService.{client,loopbackClient,withLoopbackClient,testClient}`
    in tests, `Cli`-based executables, and live TCP + SQLite integration tests.
- `examples/biscuit-docs/` (`biscuit-docs` — `BiscuitDocs`, `docshare_server`,
  `docshare_cli`, `biscuit_docs_test`):
  - Complete zero-trust document workspace demonstrating **Eclipse Biscuit**
    tokens end-to-end: root-signed Ed25519 Biscuit sessions (`BiscuitKeyRing`
    with `rootKeyId` rotation and pruning), offline client-side Datalog
    attenuation and sealing using only the public key fetched from
    `GET /auth/public-keys`, delegated `.spawn` child tokens with immediate
    cascading revocation on `.borrow` calls, a split-key public-key-only
    verifier microservice (`--verifier-only`, proven via
    `VerifiedServiceGroup.allBorrow` as `DocsVerifierService.allBorrow`),
    `BoundedString` DTOs, `deriving Wire, HttpError`, inline `| noRateLimit` /
    `| tag "auth"` metadata, cohesive `DocShareService` & `DocsVerifierService`
    blocks with flat `.Server IO` handlers, `HttpApp.ofService` +
    `SessionAuth.biscuit` / `SessionAuth.biscuitVerifier` + zero-repeat
    `HttpApp.withRateLimit`, `SqliteStore` + Argon2id,
    `SessionStore.atomicFile` + `DocShareService.sessionClient` in
    `docshare_cli`, `Cli`-based executables, ownership-refined `OwnedDoc` /
    `OwnedDocList`, zero-socket `testClient` checks, and live TCP integration
    tests.
    See [examples/biscuit-docs/README.md](examples/biscuit-docs/README.md).

## Security & Trust Boundaries

The seven core packages (`schema`, `core`, `seal`, `api`, `http`, `auth`, `throttle`) are
100% pure Lean in their own sources with zero `sorry`, `admit`, `omit`,
`native_decide`, `unsafe`, `implemented_by`, `extern`, or `axiom` (runtime
networking and JSON parsing in `polyfun-server-http` rely on Lean 4.37's
`Std.Http` / libuv and `Lean.Json.parse`). When deploying or auditing a service,
note the following explicit trust boundaries:

- **HTTP JSON wire boundary**: Token sealing uses the kernel-verified
  `ByteCodec.binary` codec (`LawfulHasSchema.decodeBinary_encodeBinary`), so
  token serialization carries no unproved parser axioms. HTTP JSON bodies,
  however, cross `Std.Http` byte buffers ↔ `Lean.Json.parse` / `Json.compress`,
  whose inversion is not proved in Lean core and is exercised by tests.
- **Symbolic vs. computational security proofs**: The protocol-safety theorems
  in `PolyFunServer.Auth` (`ideal_step_safe`, `ideal_run_safe`) are
  kernel-verified in the symbolic `IdealOracle` model (assuming unforgeable
  tokens). Bridging those guarantees to concrete computational PRF/EUF-CMA
  security games is outside the current proof boundary.
- **Pure-Lean reference crypto vs. native FFI packages**: The pure-Lean SHA-256,
  HMAC-SHA256, and `constantTimeEq` implementations in `PolyFunServer.Seal` are
  suitable for proofs, deterministic tests, and cross-checking, but are **not**
  guaranteed constant-time against microarchitectural/cache timing side channels
  under the Lean runtime. For production deployments, use the optional native
  packages:
  - `polyfun-server-crypto` (`libsodium` SHA-256, RFC 2104 HMAC-SHA256 with
    state wiped via `sodium_memzero`, and `sodium_memcmp`),
  - `polyfun-server-biscuit` (native Ed25519 Biscuit verification and Datalog
    authorization via `biscuit-lean`), and
  - `polyfun-server-tls` (OpenSSL TLS 1.2+ transport security).
- **Revocation on `.borrow` endpoints**: Token replay prevention checks the
  nullifier store on `.consume` transitions and performs read-only revocation
  checking on `.borrow` endpoints by default (`checkRevocationOnBorrow := true`
  in `AuthConfig`). Disable `checkRevocationOnBorrow` only when stateless
  bearer verification without immediate post-logout / post-lock invalidation is
  explicitly desired.

## Development Setup

Enter the reproducible Nix development shell from the repository root (includes
`libsodium` and `openssl` for `polyfun-server-crypto`, `polyfun-server-tls`, and
`polyfun-server-biscuit`):

```bash
nix develop
```

Then fetch the precompiled `.olean` cache for a package (for example,
`polyfun-server-core`) without mutating individual manifests out of lockstep:

```bash
cd packages/polyfun-server-core
lake exe cache get
```

Run proof hygiene, pure-Lean boundary checks, builds, tests, and linters across
all 13 packages (pass `--strict` to forbid skipped checks):

```bash
./scripts/validate.sh --strict
```

## Running the Password Manager Example

Build the example server and CLI from the repository root:

```bash
(cd examples/password-manager && lake build)
```

Start the server with a signing secret (>= 16 bytes) or `--ephemeral-secret` for
local development. Zero-downtime key rotation is supported via `--key-id KID` and
comma-separated `--retired-secret KID:SECRET,...`:

```bash
VAULT_SIGNING_SECRET="replace-with-a-32-byte-random-secret" \
  .lake/build/bin/vault_server --port 8080 --db vault.db --key-id k1
```

In a second terminal at the repository root, interact with the server using
`vault_cli`:

```bash
CLI=.lake/build/bin/vault_cli
$CLI health --port 8080
$CLI register alice 'master-pass!' 'my-mfa-secret' --port 8080
$CLI login alice 'master-pass!' --port 8080
$CLI mfa "$($CLI mfa-code 'my-mfa-secret')" --port 8080
$CLI add github alice@example.com 'enc:ciphertext-v1' --port 8080
$CLI list --port 8080
$CLI step-up 'master-pass!' --port 8080
$CLI export --port 8080
$CLI logout --port 8080
```

## Running the BiscuitDocs Example

`examples/biscuit-docs/` is a standalone, SQLite-backed multi-user document
workspace demonstrating **Eclipse Biscuit** tokens end-to-end: root-signed
Ed25519 sessions with state claims in block 0, offline client-side Datalog
attenuation (read-only, single-document, time-bounded, custom rules) and sealing
using only the server's public key, revocable `.spawn` delegate tokens with
cascading revocation on `.borrow` calls, a split-key `--verifier-only`
microservice proven `.borrow`-only (`DocsVerifierService.allBorrow`), and
zero-downtime `rootKeyId` rotation.

Requires `libsodium` and `libcrypto` (provided by `nix develop`):

```bash
nix develop -c bash -c 'cd examples/biscuit-docs && lake build && lake test && lake lint'
```

See [examples/biscuit-docs/README.md](examples/biscuit-docs/README.md) for the
full API overview, architecture diagram, codebase map, formal guarantees, and
step-by-step walkthrough (including offline attenuation and `--verifier-only`).
