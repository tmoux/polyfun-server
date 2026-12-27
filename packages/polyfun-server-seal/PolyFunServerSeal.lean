module

public import PolyFunServerSeal.SHA256
public import PolyFunServerSeal.HMAC
public import PolyFunServerSeal.Sealer

/-!
# `polyfun-server-seal`

Tamper-evident tokens for server-chosen data (session claims, pagination cursors): the pure
`Sealer` interface with its completeness law, and a pure-Lean HMAC-SHA256 backend.

Declarations live in the `PolyFunServer.Seal` namespace. Each package owns its own top-level
module root (`PolyFunServerSeal.*` here), because Lean resolves a module's `.olean` by the first
search-path entry containing its root directory.
-/
