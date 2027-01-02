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
wire API `AuthWire` over infrastructure effects (`ClockE`, `NullifierE`, `IssueE`,
`VerifyE`), or narrows an `AllBorrow` protocol onto read-only `VerifierInfraE` via
`compileVerifier`. Includes a matching stateful client middleware (`authBridge`), reference
handlers (`refBackend`, `AuthInfra.concurrentRef`, `VerifierInfra.concurrentRef`),
round-trip simulation (`runSessionExcept_authBridge`), charge bounds (`compile_atMostOneAppCall`,
`compile_noIssue_of_allBorrow`, `compile_noBurn_of_allBorrow`), and ideal-world adversarial
safety (`Safety.safeGhost_runIdealTrace`, `Safety.runIdealStep_minted`).

HTTP bearer/cookie transport and `SessionAuth` live in the opt-in `PolyFunServer.Auth.Http` library.
-/
