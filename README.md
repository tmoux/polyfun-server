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
  - `PolyFunServer.Schema`: closed `Type 0` wire schema universe (`Scalar`,
    `Schema` / `Fields` / `Variants` using `List.Pairwise`), tail-recursive
    RFC 3986 percent-encoding, path-segment, and base64url codecs, canonical JSON
    codec (supporting arbitrary nested `Option`s via conditional `{"some": ...}`
    wrapping), `HasAtom` / `HasSchema` / `Lawful*` classes with `ofPrism` and
    `ofRetraction` combinators, and round-trip soundness theorems.

Planned packages:

- `packages/polyfun-server-biscuit`
- `packages/polyfun-server-http`
- `packages/polyfun-server-proofs`
- `packages/polyfun-server-biscuit-proofs`

## Development Setup

Enter the reproducible Nix development shell from the repository root:

```bash
nix develop
```

Then fetch dependencies and precompiled Mathlib `.olean` cache for the core
package:

```bash
cd packages/polyfun-server-core
lake update
lake exe cache get
```

Run build, tests, and linters:

```bash
./scripts/validate.sh
```
