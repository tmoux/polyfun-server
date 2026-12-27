# polyfun-server

Servant-style web and session-typed protocol library in Lean 4 built on
[`Verified-zkEVM/PolyFun`](https://github.com/Verified-zkEVM/PolyFun).

## Packages

- `packages/polyfun-server-core` (`PolyFunServerCore`):
  - `PolyFunServer.Core`: `TokenUsage` (`borrow` / `spawn` / `consume`),
    general `IPFunctor.focus` optics (`focusSigmaLens`, `focusReindexing`,
    `Lens.sigmaLens`, `Reindexing.sigmaLens`, `sumSigmaEquiv`), universe-polymorphic
    `TransitionSpec` (`Step` / `Steps`) and `Protocol`, `SubEffect` / `HasEffect`
    with sum and `MonadLift` instances, `Server` coalgebras over `TransitionSpec`,
    `Client` / `ClientFamily` / `ClientIndexed` with `PolyFun` `do`-notation, and
    `runSession` / `runSessionVal` / `runSessionIndexed` (`attachSteps`).
  - `PolyFunServer.Core.Middleware`: `Middleware Outer Inner` and
    `StatefulMiddleware` as PolyFun free handlers (`apply`, `andThen`, `onLeft`),
    `WithCtx` request-scoped context, `ServerTransformer` Yoneda equivalence
    (`run_eq_apply`), shared `ClockE` effect, `Protocol.withError`,
    `CommandSubstitution.toMiddleware` (`runSession_toMiddleware`), `Adapter`, and
    the generic `runSession_simulate` lemma.
  - `PolyFunServer.Schema`: closed `Type 0` wire schema universe (`Scalar`,
    `Schema` / `Fields` / `Variants` using `List.Pairwise`), tail-recursive
    RFC 3986 percent-encoding, path-segment, and base64url codecs, canonical JSON
    codec (supporting arbitrary nested `Option`s via conditional `{"some": ...}`
    wrapping), `HasAtom` / `HasSchema` / `Lawful*` classes with `ofPrism` and
    `ofRetraction` combinators, and round-trip soundness theorems.
- `packages/polyfun-server-seal` (`PolyFunServerSeal`, namespace `PolyFunServer.Seal`):
  - Pure `Sealer` interface (`mint` / `verify`) with completeness law
    `Sealer.Lawful.verify_mint`, `ByteCodec` (`ByteCodec.json`), `SealedToken`
    compact text encoding, pure-Lean SHA-256 and HMAC-SHA256, `Sealer.hmac`
    (with `hmac_verify_eq_ok`), and test-only `Sealer.unsigned`.
- `packages/polyfun-server-auth` (`PolyFunServerAuth`, namespace `PolyFunServer.Auth`):
  - Session-token state removal as middleware: `TokenClaims`, infrastructure effects
    (`ClockE`, `NullifierE`, `IssueE`, `VerifyE`), `StatelessF` / `ProtocolCodec`,
    `compile` (decode before consume, burn before handler on `.consume`),
    `clientMiddleware` and `authAdapter`, in-memory `refBackend`,
    `compile_atMostOneAppCall`, round-trip theorem `runRemote_compile`, and
    ideal-world adversarial safety theorems (`ideal_step_safe`, `ideal_step_minted`,
    `ideal_step_error_unchanged`, `ideal_run_safe`).
- `packages/polyfun-server-throttle` (`PolyFunServerThrottle`, namespace `PolyFunServer.Throttle`):
  - Rate-limiting middleware `throttle` over `RateLimitE` (`throttle_unkeyed`,
    `throttle_keyed`, `throttle_allow`, `throttle_deny`, `throttle_withinCharge`)
    and a pure fixed-window reference backend `fixedWindow` (`step_allow_iff`,
    `step_deny_iff`, `runTrace_admittedCost_le`, `runTrace_monotone_admittedCost_le`).

Each package owns a unique top-level module root so Lean resolves `.olean` files
unambiguously across dependencies.

Planned packages:

- `packages/polyfun-server-cache`
- `packages/polyfun-server-idempotency`
- `packages/polyfun-server-lro`
- `packages/polyfun-server-pagination`
- `packages/polyfun-server-throttle-redis`
- `packages/polyfun-server-seal-biscuit`
- `packages/polyfun-server-http`
- `packages/polyfun-server-proofs`
- `packages/polyfun-server-biscuit-proofs`

## Development Setup

Enter the reproducible Nix development shell from the repository root:

```bash
nix develop
```

Then fetch dependencies and precompiled Mathlib `.olean` cache for a package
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
