module

public import PolyFun.PFunctor.Handler.Charge
public import PolyFunServer.Api.WireBridge

/-!
# HTTP middleware soundness and charge bounds

Proves end-to-end client-server round-trip theorems
(`clientCodecMiddleware_wrap_routerMiddleware`,
`clientCodecMiddleware_wrap_fallibleRouterMiddleware_ok`) and charge bounds
(`routerMiddleware_withinCharge`, `fallibleRouterMiddleware_withinCharge`,
`clientCodecMiddleware_withinCharge`) directly over the trie-backed `routerMiddleware` and
`fallibleRouterMiddleware` middleware.
-/

@[expose] public section

namespace PolyFunServer.Api

universe v

open PFunctor PolyFunServer.Core

/-- **End-to-end stateless HTTP bridge round-trip theorem.** For any lawful, well-formed
stateless API `api`, composing `clientCodecMiddleware api` with trie-backed
`routerMiddleware api` recovers the application server's exact response on every typed request. -/
theorem clientCodecMiddleware_wrap_routerMiddleware {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec PUnit PUnit) (hl : api.Lawful) (hwf : api.wellFormedAt PUnit.unit = true)
    (srv : Handler m api.toPFunctor) (req : api.toPFunctor.A) :
    ((clientCodecMiddleware api).andThen (routerMiddleware api)).wrap srv req =
      Except.ok <$> srv req := by
  rw [Middleware.wrap_andThen]
  simp only [Middleware.wrap, Handler.comp_apply, clientCodecMiddleware_apply,
    routerMiddleware_apply, PFunctor.FreeM.liftM_liftBind, bind_assoc,
    RouteTrie.matchRequestAt_compile_encodeRequestAt api hl PUnit.unit hwf req,
    MatchResult.toExcept]
  rw [← bind_pure_comp]
  congr 1
  funext x
  simp [ApiSpec.decodeResponseAt_encodeResponseAt api hl PUnit.unit req x]

/-- `routerMiddleware` invokes the underlying typed API handler at most once per HTTP request. -/
theorem routerMiddleware_withinCharge (api : ApiSpec PUnit PUnit) :
    (routerMiddleware api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [routerMiddleware_apply]
  cases ((RouteTrie.compile api).matchRequestAt PUnit.unit req).toExcept with
  | error _ => exact Nat.zero_le _
  | ok _ => exact ⟨Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩

/-- `fallibleRouterMiddleware` invokes the underlying typed API handler at most once per
HTTP request. -/
theorem fallibleRouterMiddleware_withinCharge (api : ApiSpec PUnit PUnit) :
    (fallibleRouterMiddleware api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [fallibleRouterMiddleware_apply]
  cases ((RouteTrie.compile api).matchRequestAt PUnit.unit req).toExcept with
  | error _ => exact Nat.zero_le _
  | ok _ => exact ⟨Nat.le_refl _, fun | .error _ => Nat.le_refl _ | .ok _ => Nat.le_refl _⟩

/-- `clientCodecMiddleware` invokes the underlying HTTP wire transport exactly once per
typed request. -/
theorem clientCodecMiddleware_withinCharge (api : ApiSpec PUnit PUnit) :
    (clientCodecMiddleware api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [clientCodecMiddleware_apply]
  refine ⟨Nat.le_refl _, fun resp ↦ ?_⟩
  dsimp only
  cases api.decodeResponseAt PUnit.unit req resp <;> exact Nat.le_refl _

/-- End-to-end round-trip for `fallibleRouterMiddleware` when the handler succeeds
(`Except.ok`). -/
theorem clientCodecMiddleware_wrap_fallibleRouterMiddleware_ok
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec PUnit PUnit) (hl : api.Lawful) (hwf : api.wellFormedAt PUnit.unit = true)
    (srv : Handler m (api.toPFunctor.withExcept HttpError)) (req : api.toPFunctor.A)
    (val : api.toPFunctor.B req) (hok : srv req = pure (.ok val)) :
    ((clientCodecMiddleware api).andThen (fallibleRouterMiddleware api)).wrap srv req =
      pure (.ok val) := by
  rw [Middleware.wrap_andThen]
  simp [Middleware.wrap, Handler.comp_apply, clientCodecMiddleware_apply,
    fallibleRouterMiddleware_apply,
    RouteTrie.matchRequestAt_compile_encodeRequestAt api hl PUnit.unit hwf req,
    MatchResult.toExcept, hok,
    ApiSpec.decodeResponseAt_encodeResponseAt api hl PUnit.unit req val]

end PolyFunServer.Api
