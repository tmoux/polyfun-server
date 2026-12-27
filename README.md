# polyfun-server

Web and session-typed protocol library in Lean 4 built on
[`Verified-zkEVM/PolyFun`](https://github.com/Verified-zkEVM/PolyFun).

## Packages

- `packages/polyfun-server-core` (`PolyFunServerCore`):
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
    `ignoring`, `provide`, `map`, `curryEquiv`), shared `ClockE` effect
    (`PFunctor.purePower`, `ClockE.read`), `Protocol.withError` and
    `Server.ofExceptT`, `IPFunctor.CommandSubstitution.toMiddleware`
    (`toMiddleware_toSubstitution`, `runSession_toMiddleware`), `Adapter`
    (`link`, `andThenServer`), `runSessionExcept` / `runSessionValExcept`, and
    the generic `runSession_simulate` / `runSessionVal_simulate` lemmas.
  - `PolyFunServer.Schema`: closed `Type 0` wire schema universe (`Scalar`,
    `Schema` / `Fields` / `Variants` using `List.Pairwise`), tail-recursive
    RFC 3986 percent-encoding, path-segment, and base64url codecs, canonical JSON
    codec (supporting arbitrary nested `Option`s via conditional `{"some": ...}`
    wrapping), `HasAtom` / `HasSchema` / `Lawful*` classes with `ofPrism` and
    `ofRetraction` combinators, and round-trip soundness theorems.
- `packages/polyfun-server-seal` (`PolyFunServerSeal`, namespace `PolyFunServer.Seal`):
  - Pure `Sealer` interface (`mint` / `verify`) with completeness law
    `Sealer.Lawful.verify_mint`, `ByteCodec` (`ByteCodec.json`), `SealedToken`
    compact text encoding (`ofText_toText`), pure-Lean SHA-256 and HMAC-SHA256,
    `Sealer.hmac` (`hmac_verify_eq_ok_iff`), and test-only `Sealer.unsigned`.
- `packages/polyfun-server-auth` (`PolyFunServerAuth`, namespace `PolyFunServer.Auth`):
  - Session-token state removal as middleware: `TokenClaims`, infrastructure effects
    (`ClockE`, `NullifierE`, `IssueE`, `VerifyE`), `StatelessF` / `ProtocolCodec`,
    `AuthConfig` (`expiry` / `ofTtl`), `compile` (decode before consume, burn
    before handler on `.consume`), `clientMiddleware` and `authAdapter`, in-memory
    `refBackend`, `compile_atMostOneAppCall`,
    round-trip theorems `runRemote_compile` / `runRemoteVal_compile`, and
    ideal-world adversarial safety theorems (`ideal_step_safe`, `ideal_step_minted`,
    `ideal_step_error_unchanged`, `ideal_run_safe`).
- `packages/polyfun-server-throttle` (`PolyFunServerThrottle`, namespace `PolyFunServer.Throttle`):
  - Rate-limiting middleware `throttle` over `RateLimitE` (`throttle_unkeyed`,
    `throttle_keyed`, `throttle_allow`, `throttle_deny`, `throttle_withinCharge`)
    and a pure fixed-window reference backend `fixedWindow` (`step_allow_iff`,
    `step_deny_iff`, `runTrace_admittedCost_le`,
    `runTrace_keyMonotone_admittedCost_le`, `runTrace_monotone_admittedCost_le`).

Each package owns a unique top-level module root so Lean resolves `.olean` files
unambiguously across dependencies.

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

Run build, tests, and linters across all packages:

```bash
./scripts/validate.sh
```
