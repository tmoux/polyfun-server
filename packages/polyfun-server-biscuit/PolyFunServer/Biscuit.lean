import PolyFunServer.Biscuit.Sealer
import PolyFunServer.Biscuit.Keys

/-!
# `polyfun-server-biscuit`

Asymmetric, offline-attenuatable Biscuit token backend for `polyfun-server`, integrating
`biscuit-lean` (`Biscuit` + `BiscuitExtern` Ed25519/ECDSA) with `PolyFunServer.Seal` and
`PolyFunServer.Auth`. HTTP/API policy middleware lives in the opt-in `PolyFunServer.Biscuit.Http`
submodule.
-/
