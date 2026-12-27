module

public import PolyFunServer.Auth.Effects
public import PolyFunServer.Auth.Wire
public import PolyFunServer.Auth.Compile
public import PolyFunServer.Auth.Client
public import PolyFunServer.Auth.Reference
public import PolyFunServer.Auth.Roundtrip
public import PolyFunServer.Auth.Safety
public import PolyFunServer.Auth.Http

/-!
# `polyfun-server-auth`

Session-token state removal as middleware: compiles a stateful `Protocol S` into a stateless
wire API `StatelessF` over infrastructure effects (`ClockE`, `NullifierE`, `IssueE`,
`VerifyE`), with a matching stateful client middleware (`authAdapter`), in-memory reference
handlers (`refBackend`), a round-trip simulation theorem (`runRemote_compile`), an
at-most-one-application-call theorem (`compile_atMostOneAppCall`), ideal-world adversarial
safety theorems (`ideal_run_safe`, `ideal_step_minted`), and an HTTP bearer/session-header
transport adapter (`PolyFunServer.Auth.Http`).
-/
