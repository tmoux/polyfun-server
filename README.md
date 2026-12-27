# polyfun-server

Web, HTTP/1.1, and session-typed protocol library in Lean 4 built on
[`Verified-zkEVM/PolyFun`](https://github.com/Verified-zkEVM/PolyFun).

## Package Architecture

```text
polyfun-server-core
├── polyfun-server-seal
├── polyfun-server-api
│   ├── polyfun-server-http
│   ├── polyfun-server-auth      (also depends on polyfun-server-seal)
│   └── polyfun-server-throttle
├── polyfun-server-biscuit       (depends on core, seal, auth + biscuit-lean + libsodium/libcrypto)
└── examples/                    (depends on core, seal, api, http, auth, throttle + leansqlite)
```

## Packages

- `packages/polyfun-server-core` (`PolyFunServer.Core`, `PolyFunServer.Schema`):
  - `PolyFunServer.Core`: `TokenUsage` (`borrow` / `spawn` / `consume`),
    general `IPFunctor.focus` optics (`focusSigmaLens`, `focusReindexing`,
    `Lens.sigmaLens`, `Reindexing.sigmaLens`, `sumSigmaEquiv`), universe-polymorphic
    `TransitionSpec` (`Step` / `Steps` via `Relation.ReflTransGen`) and `Protocol`,
    `SubEffect` / `HasEffect` with sum and `MonadLift` instances, `Server`
    coalgebras over `TransitionSpec`, `Client` / `ClientFamily` / `ClientIndexed`
    with `do`-notation, and `runSession` / `runSessionVal` / `runSessionIndexed`
    (`runSession_imap`, `attachSteps`).
  - `PolyFunServer.Core.Middleware`: `Middleware Outer Inner` and
    `StatefulMiddleware` as free handlers (`apply`, `andThen`, `ofLens`,
    `sumMap`, `onLeft`, `onRight`), `WithCtx` request-scoped context (`forget`,
    `ignoring`, `provide`, `map`, `curryEquiv`), `Protocol.withError` and
    `Server.ofExceptT`, `IPFunctor.CommandSubstitution.toMiddleware`
    (`toMiddleware_toSubstitution`, `runSession_toMiddleware`), `Adapter`
    (`link`, `andThenServer`), `runSessionExcept` / `runSessionValExcept`, and
    the generic `runSession_simulate` / `runSessionVal_simulate` lemmas.
  - `PolyFunServer.Schema`: closed `Type 0` wire schema universe (`Scalar`,
    `Schema` / `Entries` using `List.Pairwise`), tail-recursive
    RFC 3986 percent-encoding, path-segment, and base64url codecs, canonical JSON
    and verified binary codecs (`encodeBinary` / `decodeBinary`,
    `decodeBinary_encodeBinary`, bounded decoder), `HasAtom` / `HasSchema` /
    `Lawful*` classes with `ofPrism` and `ofRetraction` combinators,
    `deriving HasSchema, LawfulHasSchema` handlers, and round-trip soundness
    theorems.
- `packages/polyfun-server-seal` (`PolyFunServer.Seal`):
  - Pure `Sealer` interface (`mint` / `verify`) with completeness law
    `Sealer.Lawful.verify_mint`, `ByteCodec` (`ByteCodec.json`,
    kernel-verified `ByteCodec.binary` and `ByteCodec.binaryBounded`),
    `SealedToken` compact text encoding (`ofText_toText`), pure-Lean SHA-256,
    HMAC-SHA256, and verified constant-time comparison (`constantTimeEq`,
    `constantTimeEq_eq_true_iff`), `Sealer.hmac` (`hmac_verify_eq_ok_iff`),
    zero-downtime key rotation (`KeyRing`, `KeyedToken`, `Sealer.hmacKeyRing`,
    `KeyRing.rotate?` / `prune` with rotation-preservation theorems), and
    test-only `Sealer.unsigned`.
- `packages/polyfun-server-biscuit` (`PolyFunServer.Biscuit`):
  - Optional Ed25519 Biscuit token backend for `Sealer` backed by
    `biscuit-lean` (with `libsodium` and `libcrypto`), providing `BiscuitToken`,
    `TokenTextCodec.biscuitToken`, least-privilege `BiscuitPublicKeyRing`,
    collision-safe `BiscuitKeyRing` (`containsKeyId` / `rotate?` / `prune`),
    strict block-0 unique claims extraction (`extractAuthorityClaims_eq_ok_iff`),
    extra-authority validation, and bounded decode limits.
- `packages/polyfun-server-api` (`PolyFunServer.Api`):
  - Pure typed HTTP wire model (`HttpBody`, `HttpRequest`, `HttpResponse`,
    `HttpWire`) over `Std.Http.Method` and `Std.Http.Status`, typed response &
    error codecs (`HttpErrorCodec`, `LawfulHttpErrorCodec`, `HttpResponseCodec`,
    `LawfulHttpResponseCodec`, `WireRep`, `LawfulWireRep`, `WithHeader`,
    `PlainText`, `HttpError`, `RouteError.unauthorized` / `.forbidden`),
    modular first-class combinator DSL (`Guard`, `Request`, `Endpoint`, `Spec`,
    `deriving StateGuards` including dependent right-nested `Sigma` fields,
    `when%` / `prism%` guard macros, `:>` / `:<|>` notation, `GetDep` /
    `PostDep` / `PostCreatedDep` / `PutDep`, `.consume` / `.consumeOnOk` /
    `.spawn` / `.spawnWithParams` / `.spawnOnOk`, `NeverBorrow`,
    `ApiSpec.guardBorrow`, `Transition`), named record-backed route groups
    (`HasApiSpec`, `ApiGroup`, `deriving ApiGroup`, `PrefixedPath`, `Focused`,
    `Focused.guardBorrow`), context-aware handlers (`ServerWithCtxT`),
    deterministic routing & middleware (`httpServer`, `httpServerExcept`,
    `httpClient`, `ApiSpec.WellFormedAt`, `wellFormedAt_of_globallyWellFormed`,
    `ApiSpec.toProtocol`), `Lawful` / `BorrowStays` typeclasses with
    `api_lawful` / `api_borrow_stays` tactics, and split soundness modules
    (`Soundness.Parts`, `Soundness.Route`, `Soundness.Middleware`).
- `packages/polyfun-server-http` (`PolyFunServer.Http`):
  - Real async HTTP/1.1 TCP server and client built on Lean 4.37's `Std.Http`
    (`startServer`, `serveBlocking`, `withServer`, `sendHttpRequest`,
    `tcpHttpClient`, `apiClient`), `ServerConfig` (body size limits, error hooks)
    and `ClientConfig` (response size limits, connect/read/request deadline
    timeouts), thread-safe keep-alive connection pool (`HttpPool`, `PoolConfig`,
    idempotent stale-socket retry, idle eviction, `HttpPool.withPool`),
    wall-clock and monotonic `IO` clocks (`systemSecondsClock`,
    `systemMillisClock`, `monotonicMillisClock`), and lossless wire conversions
    (`fromStdRequestHead` / `toStdResponse`, `toStdRequestHead`,
    `encodeWireBody` / `decodeWireBody`).
- `packages/polyfun-server-auth` (`PolyFunServer.Auth`, `PolyFunServer.Auth.Http`):
  - Session-token state removal as middleware: `TokenClaims`, infrastructure effects
    (`ClockE`, `NullifierE`, `IssueE`, `VerifyE`), record-shaped `AuthInfra`
    (`toHandler`, `withApp`, `withServer`, `mapTarget`), `StatelessF` /
    `ProtocolCodec`, `AuthConfig` (`expiry` / `ofTtl`), `compile` (decode before
    consume, burn before handler on `.consume`), `clientMiddleware` and
    `authAdapter`, in-memory `refBackend`, `compile_atMostOneAppCall`, round-trip
    theorems `runRemote_compile` / `runRemoteVal_compile`, and ideal-world
    adversarial safety theorems (`ideal_step_safe`, `ideal_step_minted`,
    `ideal_step_error_unchanged`, `ideal_run_safe`).
  - `PolyFunServer.Auth.Http` (split into `Codec`, `Bearer`, `SessionClient`,
    `SessionHandle`, `Mount`): bridges stateful `ApiSpec S S` onto
    `ProtocolCodec` (`ApiSpec.toProtocolCodec`, `toProtocolCodec_lawful`),
    `TokenTextCodec.{sealedToken,keyedToken}`, RFC 9110 `Authorization: Bearer`
    server/client middleware preserving distinct `401` / `403` / `404` / `405` /
    `400` tags (`bearerServerMiddleware`, `bearerClientMiddleware`,
    `bearerClient_apply_bearerServer_apply`), derived curried and record-named
    session HTTP clients (`Endpoint.SessionClientT`, `ApiGroup.SessionClient`),
    compile-time state-tracked `SessionHandle Tok s` client wrappers
    (`callHandle`, `callBorrowHandle`, `ApiGroup.HandleClient`),
    `ApiSpec.DisjointWith`, `mountPublicAndSession` (with merged `405 Allow`
    headers), and `Std.Mutex`-backed `concurrentRefBackend` /
    `AuthInfra.concurrentRef`.
- `packages/polyfun-server-throttle` (`PolyFunServer.Throttle`, `PolyFunServer.Throttle.Http`):
  - Rate-limiting middleware `throttle` over `RateLimitE` (`throttle_unkeyed`,
    `throttle_keyed`, `throttle_allow`, `throttle_deny`, `throttle_withinCharge`)
    and pure fixed-window reference backend `fixedWindow` (`step_allow_iff`,
    `step_deny_iff`, `runTrace_admittedCost_le`,
    `runTrace_keyMonotone_admittedCost_le`, `runTrace_monotone_admittedCost_le`).
  - `PolyFunServer.Throttle.Http`: HTTP adapter (`HttpThrottleConfig`,
    `httpThrottle`, `httpThrottle_unkeyed`, `httpThrottle_allow`,
    `httpThrottle_deny`, `httpThrottle_withinCharge`), RFC 9110 `Retry-After`
    helpers (`delaySeconds`, `delaySecondsFromMillis`), `extractClientIp`, and
    bounded, evicting `Std.Mutex`-backed `mkConcurrentFixedWindow`
    (`BoundedWindowState`, `stepBounded`, `stepBounded_size_le`, once-per-window
    expired-entry scan, fail-closed `maxKeys` bound).
- `examples/` (`polyfun-server-examples` — `PasswordManager`, `vault_server`,
  `vault_cli`, `password_manager_test`):
  - End-to-end persistent concurrent password manager backed by SQLite
    (`leansqlite`), combining named `ApiGroup` definitions (`PublicRoutes`,
    `AuthRoutes`, `EntriesRoutes`, `VaultLifecycleRoutes`, `VaultRoutes`),
    ownership-refined dependent response types (`OwnedEntry`, `OwnedEntries`,
    `OwnedExport`), key-rotating `KeyRing` + `KeyedToken` + `ByteCodec.binary`
    (`Sealer.Lawful`), `AuthInfra` wiring, persistent SQLite nullifier & token
    counter tables, bounded weighted HTTP rate limiting, compile-time
    state-tracked `SessionHandle` client over `HttpPool`, kernel-verified
    protocol proofs (`PasswordManager.Proofs`), CLI client, and live TCP + SQLite
    integration tests (including zero-downtime key rotation and pruning).

## Development Setup

Enter the reproducible Nix development shell from the repository root (includes
`libsodium` and `openssl` for `polyfun-server-biscuit`):

```bash
nix develop
```

Then fetch dependencies and precompiled `.olean` cache for a package
(for example, `polyfun-server-core`):

```bash
cd packages/polyfun-server-core
lake update
lake exe cache get
```

Run proof hygiene, builds, tests, and linters across all 7 packages and
`examples/`:

```bash
./scripts/validate.sh
```

## Running the Password Manager Example

Build the example server and CLI from the repository root:

```bash
(cd examples && lake build)
```

Start the server with a signing secret (>= 16 bytes) or `--ephemeral-secret` for
local development. Zero-downtime key rotation is supported via `--key-id KID` and
repeatable `--retired-secret KID:SECRET` flags:

```bash
VAULT_SIGNING_SECRET="replace-with-a-32-byte-random-secret" \
  .lake/build/bin/vault_server --port 8080 --db vault.db --key-id k1
```

In a second terminal at the repository root, interact with the server using
`vault_cli`:

```bash
CLI=.lake/build/bin/vault_cli
$CLI --port 8080 health
$CLI --port 8080 register alice 'master-pass!' 'my-mfa-secret'
$CLI --port 8080 login alice 'master-pass!'
$CLI --port 8080 mfa "$($CLI mfa-code 'my-mfa-secret')"
$CLI --port 8080 add github alice@example.com 'enc:ciphertext-v1'
$CLI --port 8080 list
$CLI --port 8080 step-up 'master-pass!'
$CLI --port 8080 export
$CLI --port 8080 logout
```
