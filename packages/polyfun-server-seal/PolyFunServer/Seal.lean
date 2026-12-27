module

public import PolyFunServer.Seal.SHA256
public import PolyFunServer.Seal.HMAC
public import PolyFunServer.Seal.Sealer

/-!
# `polyfun-server-seal`

Tamper-evident tokens for server-chosen data (session claims, pagination cursors): the pure
`Sealer` interface with its completeness law, and a pure-Lean HMAC-SHA256 backend.
-/
