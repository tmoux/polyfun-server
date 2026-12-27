module

public import PolyFunServerAuth.Effects
public import PolyFunServerAuth.Wire
public import PolyFunServerAuth.Compile
public import PolyFunServerAuth.Client
public import PolyFunServerAuth.Reference
public import PolyFunServerAuth.Roundtrip
public import PolyFunServerAuth.Safety

/-!
# `polyfun-server-auth`

Session-token state removal as middleware: compiles a stateful `Protocol S` into a stateless
wire API `StatelessF` over infrastructure effects (`ClockE`, `NullifierE`, `IssueE`,
`VerifyE`), with a matching stateful client middleware (`authAdapter`), in-memory reference
handlers (`refBackend`), a round-trip simulation theorem (`runRemote_compile`), an
at-most-one-application-call theorem (`compile_atMostOneAppCall`), and ideal-world
adversarial safety theorems (`ideal_run_safe`, `ideal_step_minted`).

Declarations live in the `PolyFunServer.Auth` namespace under the package-scoped root
`PolyFunServerAuth`.
-/
