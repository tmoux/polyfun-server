module

public import PolyFun.PFunctor.Handler.Charge
public import PolyFunServer.Api.Soundness.Route

/-!
# HTTP middleware soundness, charge bounds, and `focus` lens equivalence

Proves `httpClient_apply_httpServer`, `httpClient_apply_httpServerExcept_ok`,
charge bounds (`httpServer_withinCharge`, `httpServerExcept_withinCharge`,
`httpClient_withinCharge`), and `Endpoint.focusLensEquiv`.
-/

@[expose] public section

namespace PolyFunServer.Api

universe v

open PFunctor PolyFunServer.Core

/-! ## Stateless HTTP middleware soundness and charge bounds -/

/-- **End-to-end stateless HTTP adapter round-trip theorem.** For any lawful,
well-formed stateless API `api`, composing `httpClient api` with `httpServer api`
recovers the application server's exact response on every typed request. -/
theorem httpClient_apply_httpServer {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec PUnit PUnit) (hl : api.Lawful) (hwf : api.WellFormedAt PUnit.unit = true)
    (srv : Handler m api.toPFunctor) (req : api.toPFunctor.A) :
    ((httpClient api).andThen (httpServer api)).apply srv req = Except.ok <$> srv req := by
  rw [Middleware.apply_andThen]
  simp only [Middleware.apply, Handler.comp_apply, httpClient_apply, httpServer_apply,
    FreeM.liftM_liftBind, bind_assoc,
    ApiSpec.matchRequestAt_encodeRequestAt api hl PUnit.unit hwf req, MatchResult.toExcept]
  rw [← bind_pure_comp]
  congr 1
  funext x
  simp [ApiSpec.decodeResponseAt_encodeResponseAt api hl PUnit.unit req x]

/-- `httpServer` invokes the underlying typed API handler at most once per HTTP request. -/
theorem httpServer_withinCharge (api : ApiSpec PUnit PUnit) :
    (httpServer api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  cases h : (api.matchRequestAt PUnit.unit req).toExcept with
  | error _ => simp [httpServer_apply, h]
  | ok _ =>
    simp only [httpServer_apply, h]
    exact ⟨Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩

/-- `httpServerExcept` invokes the underlying typed API handler at most once per HTTP request. -/
theorem httpServerExcept_withinCharge (api : ApiSpec PUnit PUnit) :
    (httpServerExcept api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  cases h : (api.matchRequestAt PUnit.unit req).toExcept with
  | error _ => simp [httpServerExcept_apply, h]
  | ok _ =>
    simp only [httpServerExcept_apply, h]
    exact ⟨Nat.le_refl _, fun
      | .error _ => Nat.le_refl _
      | .ok _ => Nat.le_refl _⟩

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
    ApiSpec.matchRequestAt_encodeRequestAt api hl PUnit.unit hwf req,
    MatchResult.toExcept, hok, ApiSpec.decodeResponseAt_encodeResponseAt api hl PUnit.unit req val]

/-! ## Lens equivalence between `Endpoint.focus` and `TransitionSpec.focus` -/

/-- Forward `IPFunctor.Lens` from `(ep.focus preview update).toTransitionSpec` to
`(ep.toTransitionSpec.focus preview update)`. -/
def Endpoint.focusToCoreLens {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q) (ep : Endpoint S_in S_out) :
    IPFunctor.Lens (ep.focus preview update).toTransitionSpec.toIPFunctor
      (ep.toTransitionSpec.focus preview update).toIPFunctor where
  toFunA _ req :=
    let s := StateGuard.preimagePreview preview ep.guard req.1.property
    ⟨s,
      ⟨StateGuard.preimage_Ctx preview ep.guard ▸ req.1.val,
        (StateGuard.preimage_check_eq_some_iff preview ep.guard s.property
          req.1.val).mp req.1.property⟩,
      req.2⟩
  toFunB _ _ resp := resp
  src_eq _ _ _ := rfl

/-- Backward `IPFunctor.Lens` from `(ep.toTransitionSpec.focus preview update)` to
`(ep.focus preview update).toTransitionSpec`. -/
def Endpoint.coreToFocusLens {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q) (ep : Endpoint S_in S_out) :
    IPFunctor.Lens (ep.toTransitionSpec.focus preview update).toIPFunctor
      (ep.focus preview update).toTransitionSpec.toIPFunctor := by
  rcases ep with ⟨guard, parts, method, status, RawResp, respCodec, Resp,
    encodeResp, decodeResp, usage, next⟩
  cases guard <;>
    exact
      { toFunA := fun _ req ↦
          ⟨⟨req.2.1.val,
            (StateGuard.preimage_check_eq_some_iff preview _ req.1.property _).mpr
              req.2.1.property⟩, req.2.2⟩
        toFunB := fun _ _ resp ↦ resp
        src_eq := fun ps ⟨⟨sIn, hp⟩, ⟨⟨c, hc⟩, p⟩⟩ resp ↦ by
          dsimp only [Endpoint.focus, Endpoint.toTransitionSpec, TransitionSpec.focus,
            IPFunctor.focus]
          congr 1
          generalize_proofs _ h2 h3
          have hs := StateGuard.preimagePreview_val_of_eq preview _ hp h2
          revert h3
          rw [hs]
          intro _
          rfl }

private theorem eqRec_id_heq {α : Type} {F : α → Type} {a b : α} (h : a = b) (x : F b) :
    HEq (Eq.rec (motive := fun y _ ↦ F y → F a) id h x) x := by
  subst h; rfl

open scoped IPFunctor.Lens in
/-- Verified `IPFunctor.Lens.Equiv` (`≃ₗ`) identifying
`(ep.focus preview update).toTransitionSpec.toIPFunctor` with
`(ep.toTransitionSpec.focus preview update).toIPFunctor`. -/
def Endpoint.focusLensEquiv {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q) (ep : Endpoint S_in S_out) :
    (ep.focus preview update).toTransitionSpec.toIPFunctor ≃ₗ
      (ep.toTransitionSpec.focus preview update).toIPFunctor where
  toLens := ep.focusToCoreLens preview update
  invLens := ep.coreToFocusLens preview update
  left_inv := by
    rcases ep with ⟨guard, parts, method, status, RawResp, respCodec, Resp,
      encodeResp, decodeResp, usage, next⟩
    cases guard <;> (ext ps req <;> rfl)
  right_inv := by
    rcases ep with ⟨guard, parts, method, status, RawResp, respCodec, Resp,
      encodeResp, decodeResp, usage, next⟩
    cases guard <;> (
      ext ps req
      · rcases req with ⟨⟨sIn, hp⟩, ⟨⟨c, hc⟩, p⟩⟩
        dsimp only [IPFunctor.Lens.comp, IPFunctor.Lens.id, Function.comp, id,
          focusToCoreLens, coreToFocusLens]
        generalize_proofs h1 h2
        have hs : StateGuard.preimagePreview preview _ h1 = ⟨sIn, hp⟩ :=
          Subtype.ext (StateGuard.preimagePreview_val_of_eq preview _ hp h1)
        generalize StateGuard.preimagePreview preview _ h1 = s' at hs h2 ⊢
        subst hs
        rfl
      · dsimp only [IPFunctor.Lens.comp, IPFunctor.Lens.id, Function.comp,
          focusToCoreLens, coreToFocusLens]
        exact eq_of_heq (eqRec_id_heq _ _).symm)

/-- `Endpoint.focus` preserves `TransitionSpec.usage` across `Endpoint.focusLensEquiv`. -/
theorem Endpoint.focus_usage_eq {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q) (ep : Endpoint S_in S_out)
    (ps : P) (req : (ep.focus preview update).toTransitionSpec.Req ps) :
    (ep.focus preview update).toTransitionSpec.usage ps req =
      (ep.toTransitionSpec.focus preview update).usage ps
        ((ep.focusLensEquiv preview update).toLens.toFunA ps req) :=
  rfl

end PolyFunServer.Api
