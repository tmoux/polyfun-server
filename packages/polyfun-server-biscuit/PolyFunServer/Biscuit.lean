import PolyFunServer.Biscuit.Token
import PolyFunServer.Biscuit.Auth
import PolyFunServer.Biscuit.Keys
import PolyFunServer.Biscuit.Attenuate

/-!
# `polyfun-server-biscuit`

Asymmetric, offline-attenuatable Biscuit token backend for `polyfun-server`, integrating
`biscuit-lean` (`Biscuit` + `BiscuitExtern` Ed25519/ECDSA) with `PolyFunServer.Seal` and
`PolyFunServer.Auth`. HTTP/API policy middleware lives in the opt-in `PolyFunServer.Biscuit.Http`
submodule.
-/
