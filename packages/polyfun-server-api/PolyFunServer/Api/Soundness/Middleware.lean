module

public import PolyFun.PFunctor.Handler.Charge
public import PolyFunServer.Api.Middleware

/-!
# HTTP middleware soundness and charge bounds

Proves end-to-end client-server round-trip theorems (`httpClient_apply_httpServer`,
`httpClient_apply_httpServerExcept_ok`) and charge bounds (`httpServer_withinCharge`,
`httpServerExcept_withinCharge`, `httpClient_withinCharge`) directly over the trie-backed
`httpServer` and `httpServerExcept` middleware.
-/

@[expose] public section

namespace PolyFunServer.Api

universe v

open PFunctor PolyFunServer.Core

/-- **End-to-end stateless HTTP adapter round-trip theorem.** For any lawful, well-formed
stateless API `api`, composing `httpClient api` with trie-backed `httpServer api` recovers the
application server's exact response on every typed request. -/
theorem httpClient_apply_httpServer {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec PUnit PUnit) (hl : api.Lawful) (hwf : api.WellFormedAt PUnit.unit = true)
    (srv : Handler m api.toPFunctor) (req : api.toPFunctor.A) :
    ((httpClient api).andThen (httpServer api)).apply srv req = Except.ok <$> srv req := by
  rw [Middleware.apply_andThen]
  simp only [Middleware.apply, Handler.comp_apply, httpClient_apply, httpServer_apply,
    freeM_liftM_liftBind, bind_assoc,
    RouteTrie.matchRequestAt_compile_encodeRequestAt api hl PUnit.unit hwf req,
    MatchResult.toExcept]
  rw [← bind_pure_comp]
  congr 1
  funext x
  simp [ApiSpec.decodeResponseAt_encodeResponseAt api hl PUnit.unit req x]

/-- `httpServer` invokes the underlying typed API handler at most once per HTTP request. -/
theorem httpServer_withinCharge (api : ApiSpec PUnit PUnit) :
    (httpServer api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [httpServer_apply]
  cases ((RouteTrie.compile api).matchRequestAt PUnit.unit req).toExcept with
  | error _ => exact Nat.zero_le _
  | ok _ => exact ⟨Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩

/-- `httpServerExcept` invokes the underlying typed API handler at most once per HTTP request. -/
theorem httpServerExcept_withinCharge (api : ApiSpec PUnit PUnit) :
    (httpServerExcept api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [httpServerExcept_apply]
  cases ((RouteTrie.compile api).matchRequestAt PUnit.unit req).toExcept with
  | error _ => exact Nat.zero_le _
  | ok _ => exact ⟨Nat.le_refl _, fun | .error _ => Nat.le_refl _ | .ok _ => Nat.le_refl _⟩

/-- `httpClient` invokes the underlying HTTP wire transport exactly once per typed request. -/
theorem httpClient_withinCharge (api : ApiSpec PUnit PUnit) :
    (httpClient api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [httpClient_apply]
  refine ⟨Nat.le_refl _, fun resp ↦ ?_⟩
  dsimp only
  cases api.decodeResponseAt PUnit.unit req resp <;> exact Nat.le_refl _

/-- End-to-end round-trip for `httpServerExcept` when the handler succeeds (`Except.ok`). -/
theorem httpClient_apply_httpServerExcept_ok {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec PUnit PUnit) (hl : api.Lawful) (hwf : api.WellFormedAt PUnit.unit = true)
    (srv : Handler m (api.toPFunctor.withExcept HttpError)) (req : api.toPFunctor.A)
    (val : api.toPFunctor.B req) (hok : srv req = pure (.ok val)) :
    ((httpClient api).andThen (httpServerExcept api)).apply srv req = pure (.ok val) := by
  rw [Middleware.apply_andThen]
  simp [Middleware.apply, Handler.comp_apply, httpClient_apply, httpServerExcept_apply,
    RouteTrie.matchRequestAt_compile_encodeRequestAt api hl PUnit.unit hwf req,
    MatchResult.toExcept, hok, ApiSpec.decodeResponseAt_encodeResponseAt api hl PUnit.unit req val]

end PolyFunServer.Api
