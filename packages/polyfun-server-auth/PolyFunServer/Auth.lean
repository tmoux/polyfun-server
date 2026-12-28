module

public import PolyFunServer.Auth.Effects
public import PolyFunServer.Auth.Wire
public import PolyFunServer.Auth.Compile
public import PolyFunServer.Auth.Client
public import PolyFunServer.Auth.Reference
public import PolyFunServer.Auth.Roundtrip
public import PolyFunServer.Auth.Safety

/-!
# `polyfun-server-auth`

Session-token state removal as middleware: compiles a stateful `Protocol S` into a stateless
wire API `StatelessF` over infrastructure effects (`ClockE`, `NullifierE`, `IssueE`,
`VerifyE`), or narrows an `AllBorrow` protocol onto read-only `VerifierInfra` via
`compileVerifier`. Includes a matching stateful client middleware (`authAdapter`), reference
handlers (`refBackend`, `AuthInfra.concurrentRef`, `VerifierAuthInfra.concurrentRef`),
round-trip simulation (`runRemote_compile`), charge bounds (`compile_atMostOneAppCall`,
`compile_noIssue_of_allBorrow`, `compile_noBurn_of_allBorrow`), and ideal-world adversarial
safety (`ideal_run_safe`, `ideal_step_minted`).

HTTP bearer/session-header transport lives in the opt-in `PolyFunServer.Auth.Http` library.
-/
