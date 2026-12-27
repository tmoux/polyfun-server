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
└── examples/                    (depends on all 6 packages + leansqlite)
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
    codec (supporting arbitrary nested `Option`s via conditional `{"some": ...}`
    wrapping), `HasAtom` / `HasSchema` / `Lawful*` classes with `ofPrism` and
    `ofRetraction` combinators, `deriving HasSchema, LawfulHasSchema` handlers,
    and round-trip soundness theorems.
- `packages/polyfun-server-seal` (`PolyFunServer.Seal`):
  - Pure `Sealer` interface (`mint` / `verify`) with completeness law
    `Sealer.Lawful.verify_mint`, `ByteCodec` (`ByteCodec.json`), `SealedToken`
    compact text encoding (`ofText_toText`), pure-Lean SHA-256, HMAC-SHA256, and
    verified constant-time comparison (`constantTimeEq`,
    `constantTimeEq_eq_true_iff`), `Sealer.hmac` (`hmac_verify_eq_ok_iff`), and
    test-only `Sealer.unsigned`.
- `packages/polyfun-server-api` (`PolyFunServer.Api`):
  - Pure typed HTTP wire model (`HttpBody`, `HttpRequest`, `HttpResponse`,
    `HttpWire`) over `Std.Http.Method` and `Std.Http.Status`, typed response &
    error codecs (`HttpErrorCodec`, `LawfulHttpErrorCodec`, `HttpResponseCodec`,
    `LawfulHttpResponseCodec`, `WireRep`, `LawfulWireRep`, `WithHeader`,
    `PlainText`, `HttpError`), first-class combinator DSL (`RoutePart`,
    `Endpoint`, `ApiSpec`, `StateGuard`, `deriving StateGuards`, `when%` /
    `prism%` guard macros, `:>` / `:<|>` notation across routes and handlers,
    `GetDep` / `PostDep` / `PostCreatedDep` / `PutDep`, `.consume` /
    `.consumeOnOk`, `ApiSpec.guardBorrow`, `Transition`), deterministic routing
    & middleware (`httpServer`, `httpServerExcept`, `httpClient`,
    `ApiSpec.WellFormedAt`, `wellFormedAt_of_globallyWellFormed`,
    `ApiSpec.toProtocol`), `Lawful` / `BorrowStays` typeclasses with
    `api_lawful` / `api_borrow_stays` tactics, and kernel-verified round-trip
    and at-most-one-call soundness theorems (`httpClient_apply_httpServer`,
    `httpServer_withinCharge`).
- `packages/polyfun-server-http` (`PolyFunServer.Http`):
  - Real async HTTP/1.1 TCP server and client built on Lean 4.37's `Std.Http`
    (`startServer`, `serveBlocking`, `withServer`, `sendHttpRequest`,
    `tcpHttpClient`, `apiClient`), `ServerConfig` (body size limits, error hooks)
    and `ClientConfig` (response size limits, read timeouts), wall-clock and
    monotonic `IO` clocks (`systemSecondsClock`, `monotonicMillisClock`), and
    lossless wire conversions (`fromStdRequestHead` / `toStdResponse`,
    `toStdRequestHead`, `encodeWireBody` / `decodeWireBody`).
- `packages/polyfun-server-auth` (`PolyFunServer.Auth`, `PolyFunServer.Auth.Http`):
  - Session-token state removal as middleware: `TokenClaims`, infrastructure effects
    (`ClockE`, `NullifierE`, `IssueE`, `VerifyE`), `StatelessF` / `ProtocolCodec`,
    `AuthConfig` (`expiry` / `ofTtl`), `compile` (decode before consume, burn
    before handler on `.consume`), `clientMiddleware` and `authAdapter`, in-memory
    `refBackend`, `compile_atMostOneAppCall`, round-trip theorems
    `runRemote_compile` / `runRemoteVal_compile`, and ideal-world adversarial
    safety theorems (`ideal_step_safe`, `ideal_step_minted`,
    `ideal_step_error_unchanged`, `ideal_run_safe`).
  - `PolyFunServer.Auth.Http`: bridges stateful `ApiSpec S S` onto
    `ProtocolCodec` (`ApiSpec.toProtocolCodec`, `toProtocolCodec_lawful` with
    auto-discharged proof obligations), RFC 9110 `Authorization: Bearer`
    server/client middleware (`bearerServerMiddleware`, `bearerClientMiddleware`,
    `bearerClient_apply_bearerServer_apply`), derived curried session HTTP
    clients (`Endpoint.SessionClientT`, `ApiSpec.SessionClientT`,
    `toSessionClient`, `toSessionClientWith`,
    `invokeGuard_toSessionClientWith_bearerServer_ok`), `mountPublicAndSession`
    (with merged `405 Allow` headers), and `Std.Mutex`-backed
    `concurrentRefBackend`.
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
    O(1) `Std.Mutex`-backed `mkConcurrentFixedWindow`.
- `examples/` (`polyfun-server-examples` — `PasswordManager`, `vault_server`,
  `vault_cli`, `password_manager_test`):
  - End-to-end persistent concurrent password manager backed by SQLite
    (`leansqlite`), combining `publicApi` (`/health`, `/register`) with stateful
    `vaultApi` (`unauth → mfaPending (uid, attemptsLeft) → active ↔ locked /
    stepUp → closed`), ownership-refined dependent response types (`OwnedEntry`,
    `OwnedEntries`, `OwnedExport`), persistent SQLite nullifier & token counter
    tables (replay protection survives server restarts), weighted HTTP rate
    limiting, kernel-verified protocol proofs (`PasswordManager.Proofs`), CLI
    client, and live TCP + SQLite integration tests.

## Development Setup

Enter the reproducible Nix development shell from the repository root:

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

Run proof hygiene, builds, tests, and linters across all 6 packages and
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
local development:

```bash
VAULT_SIGNING_SECRET="replace-with-a-32-byte-random-secret" \
  .lake/build/bin/vault_server --port 8080 --db vault.db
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
