module

public import PolyFunServer.Api.Spec

/-!
# Compilation from `ApiSpec` to `TransitionSpec`, `Protocol`, `ServerT`, and `ClientT`

Bridges the first-class `ApiSpec S_in S_out` DSL directly to `PolyFunServer.Core`:

* `ApiSpec.toTransitionSpec`: compiles `prefixPath` transparently and `focusOptic` / `focus`
  directly to `TransitionSpec.focus` (definitionally `rfl`).
* `ApiSpec.toProtocol`: packages an endomorphic `ApiSpec S S` with `init` and decidable
  `hb : api.borrowSafe = true := by decide`.
* `ApiSpec.ServerT` / `ServerT.toServer` / `ServerT.hoist`: cast-free curried handler types
  where `(api.prefixPath segs).ServerT m = api.ServerT m` and
  `(api.focus p u inner).ServerT m = inner.ServerT m` hold definitionally.
* `ApiSpec.ServerWithCtxT` / `ServerWithCtxT.toHandler` / `ServerWithCtxT.hoist`.
* `ApiSpec.ClientT` / `ApiSpec.toClient`: matching curried client bundle for stateless APIs.
* `MountedEndpoint.describe` / `ApiSpec.describe`: static introspection table.
-/

@[expose] public section

namespace PolyFunServer.Api

universe u v w

open PFunctor PolyFunServer.Core PolyFunServer.Schema

/-! ## Compilation to `TransitionSpec`, `Protocol`, and `PFunctor` -/

namespace Endpoint

/-- Compile a single endpoint into a `PolyFunServer.Core.TransitionSpec`. -/
def toTransitionSpec {S_in S_out : Type} (ep : Endpoint S_in S_out) :
    TransitionSpec.{0, 0, 0, 0} S_in S_out where
  toIPFunctor :=
    { A := fun _ ↦ RequestSpec.Params ep.parts
      B := fun s p ↦ ep.Resp s p
      src := fun s p r ↦ ep.transition.next s p r }
  usage _ _ := ep.transition.usage

end Endpoint

namespace ApiSpec

/-- Compile an `ApiSpec S_in S_out` into a `PolyFunServer.Core.TransitionSpec S_in S_out`. -/
def toTransitionSpec {S_in S_out : Type} :
    ApiSpec S_in S_out → TransitionSpec.{0, 0, 0, 0} S_in S_out
  | .empty =>
    { toIPFunctor :=
        { A := fun _ ↦ PEmpty
          B := fun _ e ↦ nomatch e
          src := fun _ e _ ↦ nomatch e }
      usage := fun _ e ↦ nomatch e }
  | .ep e => e.toTransitionSpec
  | .alt l r => l.toTransitionSpec.sum r.toTransitionSpec
  | .prefixPath _ inner => inner.toTransitionSpec
  | .focusOptic p u _ inner => inner.toTransitionSpec.focus p u
  | .focus p u inner => inner.toTransitionSpec.focus p u

private theorem no_borrow_of_hasBorrow_false {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out), api.hasBorrow = false →
      ∀ (s : S_in) (r : api.toTransitionSpec.Req s),
        api.toTransitionSpec.usage s r ≠ .borrow
  | .empty, _, _, e => nomatch e
  | .ep e, hb, _, _ => by
    cases ht : e.transition <;> simp [hasBorrow, Transition.isBorrow, ht] at hb
    all_goals simp [toTransitionSpec, Endpoint.toTransitionSpec, ht, Transition.usage]
  | .alt l r, hb, s, req => by
    simp only [hasBorrow, Bool.or_eq_false_iff] at hb
    cases req with
    | inl a => exact no_borrow_of_hasBorrow_false l hb.1 s a
    | inr b => exact no_borrow_of_hasBorrow_false r hb.2 s b
  | .prefixPath _ inner, hb, s, req => no_borrow_of_hasBorrow_false inner hb s req
  | .focusOptic _ _ _ inner, hb, _, req => no_borrow_of_hasBorrow_false inner hb req.1.val req.2
  | .focus _ _ inner, hb, _, req => no_borrow_of_hasBorrow_false inner hb req.1.val req.2

/-- Every endpoint in an `allBorrow` API uses `.borrow` token usage (so neither token minting
nor token consumption is reachable). -/
theorem allBorrow_toTransitionSpec {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out), api.allBorrow = true →
      ∀ (s : S_in) (r : api.toTransitionSpec.Req s),
        api.toTransitionSpec.usage s r = .borrow
  | .empty, _, _, e => nomatch e
  | .ep e, hb, _, _ => by
    cases ht : e.transition <;> simp [allBorrow, Transition.isBorrow, ht] at hb
    simp [toTransitionSpec, Endpoint.toTransitionSpec, ht, Transition.usage]
  | .alt l r, hb, s, req => by
    simp only [allBorrow, Bool.and_eq_true] at hb
    cases req with
    | inl a => exact allBorrow_toTransitionSpec l hb.1 s a
    | inr b => exact allBorrow_toTransitionSpec r hb.2 s b
  | .prefixPath _ inner, hb, s, req => allBorrow_toTransitionSpec inner hb s req
  | .focusOptic _ _ _ inner, hb, _, req => allBorrow_toTransitionSpec inner hb req.1.val req.2
  | .focus _ _ inner, hb, _, req => allBorrow_toTransitionSpec inner hb req.1.val req.2

/-- Every `.borrow` endpoint in a `borrowSafe` endomorphic API preserves state. -/
theorem borrowStays_toTransitionSpec {S : Type} :
    ∀ (api : ApiSpec S S), api.borrowSafe = true →
      ∀ (s : S) (r : api.toTransitionSpec.Req s) (resp : api.toTransitionSpec.Resp s r),
        api.toTransitionSpec.usage s r = .borrow →
        api.toTransitionSpec.next s r resp = s
  | .empty, _, _, e, _, _ => nomatch e
  | .ep e, _, s, p, resp, hu => by
    simp only [toTransitionSpec, Endpoint.toTransitionSpec, TransitionSpec.next] at hu ⊢
    cases ht : e.transition with
    | borrow hEq =>
      cases hEq
      simp [Transition.next]
    | consume _ | spawn _ =>
      simp [ht, Transition.usage] at hu
  | .alt l r, hb, s, req, resp, hu => by
    simp only [borrowSafe, Bool.and_eq_true] at hb
    cases req with
    | inl a => exact borrowStays_toTransitionSpec l hb.1 s a resp hu
    | inr b => exact borrowStays_toTransitionSpec r hb.2 s b resp hu
  | .prefixPath _ inner, hb, s, req, resp, hu =>
    borrowStays_toTransitionSpec inner hb s req resp hu
  | .focusOptic p u gp inner, hb, s, req, resp, hu => by
    rcases req with ⟨⟨s', hs'⟩, req⟩
    have hstay := borrowStays_toTransitionSpec inner hb s' req resp hu
    simpa [toTransitionSpec, TransitionSpec.focus, Core.focus, TransitionSpec.next, hstay]
      using gp s s' hs'
  | .focus _ _ inner, hb, _, req, _, hu => by
    rcases req with ⟨⟨s', _⟩, req⟩
    have hno : inner.hasBorrow = false := by simpa [borrowSafe] using hb
    exact absurd hu (no_borrow_of_hasBorrow_false inner hno s' req)

/-- Package an endomorphic `ApiSpec S S` with initial state `init` and decidable `borrowSafe`
proof into a `PolyFunServer.Core.Protocol S`. -/
def toProtocol {S : Type} (api : ApiSpec S S) (init : S)
    (hb : api.borrowSafe = true := by decide) : Protocol.{0, 0, 0} S where
  toTransitionSpec := api.toTransitionSpec
  init := init
  borrow_stays := borrowStays_toTransitionSpec api hb

/-- Extract the stateless `PFunctor` of a 1-state `ApiSpec PUnit PUnit`. -/
def toPFunctor (api : ApiSpec PUnit PUnit) : PFunctor.{0, 0} where
  A := api.toTransitionSpec.Req PUnit.unit
  B := api.toTransitionSpec.Resp PUnit.unit

/-- Whether a stateless API contains no state-focusing nodes (so `toClient` is total). -/
def isFocusFree {S_in S_out : Type} : ApiSpec S_in S_out → Bool
  | .empty | .ep _ => true
  | .alt l r => l.isFocusFree && r.isFocusFree
  | .prefixPath _ inner => inner.isFocusFree
  | .focusOptic _ _ _ _ | .focus _ _ _ => false

end ApiSpec

/-! ## Cast-free curried handlers (`ServerT`, `ServerWithCtxT`) and clients (`ClientT`) -/

namespace Endpoint

/-- Type-level combinator for one step of a cast-free curried parameter handler. -/
@[reducible] def ParamConsT {m : Type → Type v} (hasA : Bool) (A : Type) (hasB : Bool) (B : Type)
    (cont : (B → Type) → Type v) (R : ParamsCons hasA A hasB B → Type) : Type v :=
  match hasA, hasB with
  | true, true => (x : A) → cont fun q ↦ R (x, q)
  | true, false => (x : A) → m (R x)
  | false, _ => cont fun q ↦ R q

/-- Invoke one step of a `ParamConsT` handler without casts or `Eq.rec`. -/
def invokeParamCons {m : Type → Type v} :
    (hasA : Bool) → {A : Type} → (hasB : Bool) → {B : Type} →
    {cont : (B → Type) → Type v} →
    (∀ {R' : B → Type}, cont R' → (q : B) → m (R' q)) →
    {R : ParamsCons hasA A hasB B → Type} →
    ParamConsT (m := m) hasA A hasB B cont R →
    (p : ParamsCons hasA A hasB B) → m (R p)
  | true, _, true, _, _, invF, _, h, (x, q) => invF (h x) q
  | true, _, false, _, _, _, _, h, x => h x
  | false, _, _, _, _, invF, _, h, q => invF h q

/-- Construct one step of a `ParamConsT` handler without casts or `Eq.rec`. -/
def mkParamCons {m : Type → Type v} :
    (hasA : Bool) → {A : Type} → (hasB : Bool) → {B : Type} →
    {cont : (B → Type) → Type v} →
    (∀ {R' : B → Type}, ((q : B) → m (R' q)) → cont R') →
    {R : ParamsCons hasA A hasB B → Type} →
    ((p : ParamsCons hasA A hasB B) → m (R p)) →
    ParamConsT (m := m) hasA A hasB B cont R
  | true, _, true, _, _, mkF, _, f => fun x ↦ mkF fun q ↦ f (x, q)
  | true, _, false, _, _, _, _, f => fun x ↦ f x
  | false, _, _, _, _, mkF, _, f => mkF fun q ↦ f q

private theorem invokeParamCons_mkParamCons {m : Type → Type v} :
    ∀ (hasA : Bool) {A : Type} (hasB : Bool) {B : Type}
      {cont : (B → Type) → Type v}
      (invF : ∀ {R' : B → Type}, cont R' → (q : B) → m (R' q))
      (mkF : ∀ {R' : B → Type}, ((q : B) → m (R' q)) → cont R')
      (_ : ∀ {R' : B → Type} (g : (q : B) → m (R' q)) (q : B), invF (mkF g) q = g q)
      {R : ParamsCons hasA A hasB B → Type}
      (f : (p : ParamsCons hasA A hasB B) → m (R p))
      (p : ParamsCons hasA A hasB B),
      invokeParamCons hasA hasB invF (mkParamCons hasA hasB mkF f) p = f p
  | true, _, true, _, _, _, _, hinv, _, f, (x, q) => hinv (fun q' ↦ f (x, q')) q
  | true, _, false, _, _, _, _, _, _, _, _ => rfl
  | false, _, _, _, _, _, _, hinv, _, f, q => hinv f q

/-- Curried handler type over the non-literal parameters of `parts` (cast-free). -/
@[reducible] def ParamHandlerT (m : Type → Type v) :
    (parts : List RoutePart) → (R : RequestSpec.Params parts → Type) → Type v
  | [], R => m (R PUnit.unit)
  | part :: rest, R =>
    ParamConsT (m := m) part.hasParam part.Param (RequestSpec.hasAnyParam rest)
      (RequestSpec.Params rest) (ParamHandlerT m rest) R

/-- Ergonomic handler type helper indexed explicitly by `CtxPass S_in`. -/
@[reducible] def HandlerT.aux {S_in S_out : Type} (m : Type → Type v)
    (ep : Endpoint S_in S_out) : CtxPass S_in → Type v
  | .elide h => ParamHandlerT m ep.parts (ep.Resp (h ▸ PUnit.unit))
  | .pass => (s : S_in) → ParamHandlerT m ep.parts (ep.Resp s)

/-- Ergonomic handler type for a single endpoint `ep` (elides `PUnit` when `ep.ctxPass = .elide`).
-/
@[reducible] def HandlerT {S_in S_out : Type} (m : Type → Type v)
    (ep : Endpoint S_in S_out) : Type v :=
  HandlerT.aux m ep ep.ctxPass

/-- Ergonomic handler type receiving an ambient context value `ctx : Ctx` first. -/
@[reducible] def HandlerWithCtxT {S_in S_out : Type} (Ctx : Type) (m : Type → Type v)
    (ep : Endpoint S_in S_out) : Type v :=
  Ctx → ep.HandlerT m

/-- Invoke a curried `ParamHandlerT` on any `p : RequestSpec.Params parts` (cast-free). -/
def invokeParam {m : Type → Type v} :
    {parts : List RoutePart} → {R : RequestSpec.Params parts → Type} →
    ParamHandlerT m parts R → (p : RequestSpec.Params parts) → m (R p)
  | [], _, h, PUnit.unit => h
  | part :: rest, _, h, p =>
    invokeParamCons part.hasParam (RequestSpec.hasAnyParam rest)
      (fun h' q ↦ invokeParam h' q) h p

/-- Construct a curried `ParamHandlerT` from a function over `RequestSpec.Params parts`. -/
def mkParam {m : Type → Type v} :
    {parts : List RoutePart} → {R : RequestSpec.Params parts → Type} →
    ((p : RequestSpec.Params parts) → m (R p)) → ParamHandlerT m parts R
  | [], _, f => f PUnit.unit
  | part :: rest, _, f =>
    mkParamCons part.hasParam (RequestSpec.hasAnyParam rest)
      (fun g ↦ mkParam g) f

/-- Round-trip: invoking `mkParam f` on `p` recovers `f p`. -/
@[simp] theorem invokeParam_mkParam {m : Type → Type v} :
    ∀ {parts : List RoutePart} {R : RequestSpec.Params parts → Type}
      (f : (p : RequestSpec.Params parts) → m (R p)) (p : RequestSpec.Params parts),
      invokeParam (mkParam f) p = f p
  | [], _, _, PUnit.unit => rfl
  | part :: rest, _, f, p =>
    invokeParamCons_mkParamCons part.hasParam (RequestSpec.hasAnyParam rest)
      (fun h' q ↦ invokeParam h' q) (fun g ↦ mkParam g)
      (fun g q ↦ invokeParam_mkParam g q) f p

/-- Hoist a `ParamHandlerT` across a natural transformation `f`. -/
def hoistParam {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {parts : List RoutePart}
    {R : RequestSpec.Params parts → Type} (h : ParamHandlerT m parts R) :
    ParamHandlerT n parts R :=
  mkParam fun p ↦ f (invokeParam h p)

/-- Invoke a `HandlerT.aux` value indexed explicitly by `CtxPass S_in`. -/
def invokeGuardAux {S_in S_out : Type} {m : Type → Type v} {ep : Endpoint S_in S_out} :
    (cp : CtxPass S_in) → HandlerT.aux m ep cp →
      (s : S_in) → (p : RequestSpec.Params ep.parts) → m (ep.Resp s p)
  | .elide heq, h, s, p => by
    subst heq; cases s; exact invokeParam h p
  | .pass, h, s, p => invokeParam (h s) p

/-- Invoke an endpoint's `HandlerT` given state `s` and decoded parameters `p`. -/
def invokeGuard {S_in S_out : Type} {m : Type → Type v}
    {ep : Endpoint S_in S_out} (h : ep.HandlerT m)
    (s : S_in) (p : RequestSpec.Params ep.parts) : m (ep.Resp s p) :=
  invokeGuardAux ep.ctxPass h s p

/-- Convert an endpoint's ergonomic `HandlerT m ep` into a `Core.Server`. -/
@[simps]
def HandlerT.toServer {S_in S_out : Type} {m : Type → Type v}
    {ep : Endpoint S_in S_out} (h : ep.HandlerT m) :
    Core.Server ep.toTransitionSpec m where
  toFun req := invokeGuard h req.1 req.2

/-- Hoist a `HandlerT.aux` value indexed explicitly by `CtxPass S_in`. -/
def hoistAux {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {ep : Endpoint S_in S_out} :
    (cp : CtxPass S_in) → HandlerT.aux m ep cp → HandlerT.aux n ep cp
  | .elide _, h => hoistParam @f h
  | .pass, h => fun s ↦ hoistParam @f (h s)

/-- Change the monad of an endpoint handler along a natural transformation `f`. -/
def HandlerT.hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {ep : Endpoint S_in S_out} (h : ep.HandlerT m) :
    ep.HandlerT n :=
  hoistAux @f ep.ctxPass h

private theorem invokeGuardAux_hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {ep : Endpoint S_in S_out} :
    ∀ (cp : CtxPass S_in) (h : HandlerT.aux m ep cp)
      (s : S_in) (p : RequestSpec.Params ep.parts),
      invokeGuardAux cp (hoistAux @f cp h) s p = f (invokeGuardAux cp h s p)
  | .elide heq, h, s, p => by
    subst heq; cases s; simp [invokeGuardAux, hoistAux, hoistParam]
  | .pass, h, s, p => by
    simp [invokeGuardAux, hoistAux, hoistParam]

/-- `Endpoint.invokeGuard` commutes with `HandlerT.hoist`. -/
theorem invokeGuard_hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {ep : Endpoint S_in S_out} (h : ep.HandlerT m)
    (s : S_in) (p : RequestSpec.Params ep.parts) :
    invokeGuard (HandlerT.hoist @f h) s p = f (invokeGuard h s p) :=
  invokeGuardAux_hoist @f ep.ctxPass h s p

/-- Convert an endpoint's context-aware `HandlerWithCtxT Ctx m ep` into a `PFunctor.Handler`. -/
@[simps]
def HandlerWithCtxT.toHandler {S_in S_out Ctx : Type} {m : Type → Type v}
    {ep : Endpoint S_in S_out} (h : ep.HandlerWithCtxT Ctx m) :
    Handler m (WithCtx Ctx ep.toTransitionSpec.toIPFunctor.sigmaPFunctor) where
  toFun req := invokeGuard (h req.1) req.2.1 req.2.2

/-- Change the monad of a context-aware endpoint handler along `f`. -/
def HandlerWithCtxT.hoist {S_in S_out Ctx : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {ep : Endpoint S_in S_out}
    (h : ep.HandlerWithCtxT Ctx m) : ep.HandlerWithCtxT Ctx n :=
  fun ctx ↦ HandlerT.hoist @f (h ctx)

/-- Lift a context-ignoring `Endpoint.HandlerT` into `Endpoint.HandlerWithCtxT`. -/
@[reducible] def HandlerT.ignoringCtx {S_in S_out Ctx : Type} {m : Type → Type v}
    {ep : Endpoint S_in S_out} (h : ep.HandlerT m) : ep.HandlerWithCtxT Ctx m :=
  fun _ ↦ h

/-- Curried client function type for a single endpoint (unified over `Endpoint.HandlerT`). -/
abbrev ClientT (m : Type → Type v) (err : Type) {S_in S_out : Type}
    (ep : Endpoint S_in S_out) : Type v :=
  ep.HandlerT (fun α ↦ m (Except err α))

/-- Build a curried client function for a stateless endpoint from a typed client handler. -/
def toClient {m : Type → Type v} {err : Type} (ep : Endpoint PUnit PUnit)
    (h : Handler m ((ApiSpec.ep ep).toPFunctor.withExcept err)) :
    ep.ClientT m err := by
  unfold ClientT HandlerT
  cases hcp : ep.ctxPass with
  | elide _ => exact mkParam fun p ↦ h p
  | pass => exact fun s ↦ mkParam fun p ↦ by cases s; exact h p

end Endpoint

namespace ApiSpec

/-- Ergonomic handler type mirroring `api`. Definitionally invariant under `prefixPath`,
`focusOptic`, and `focus`. -/
abbrev ServerT {S_in S_out : Type} (m : Type → Type v) (api : ApiSpec S_in S_out) : Type v :=
  api.MapAlt fun _ ep ↦ ep.HandlerT m

/-- Ergonomic context-aware handler type receiving `ctx : Ctx` on every endpoint. -/
abbrev ServerWithCtxT {S_in S_out : Type} (Ctx : Type) (m : Type → Type v)
    (api : ApiSpec S_in S_out) : Type v :=
  api.MapAlt fun _ ep ↦ ep.HandlerWithCtxT Ctx m

/-- Compile a `ServerT m api` into a `PolyFunServer.Core.Server`. -/
def ServerT.toServer {S_in S_out : Type} {m : Type → Type v}
    {api : ApiSpec S_in S_out} (h : api.ServerT m) : Core.Server api.toTransitionSpec m :=
  match api, h with
  | .empty, _ => ⟨fun req ↦ nomatch req.2⟩
  | .ep _, h => Endpoint.HandlerT.toServer h
  | .alt l r, h =>
    ⟨fun
      | ⟨s, .inl a⟩ => ServerT.toServer (api := l) h.left ⟨s, a⟩
      | ⟨s, .inr b⟩ => ServerT.toServer (api := r) h.right ⟨s, b⟩⟩
  | .prefixPath _ inner, h => ServerT.toServer (api := inner) h
  | .focusOptic p u _ inner, h => Core.Server.focus p u (ServerT.toServer (api := inner) h)
  | .focus p u inner, h => Core.Server.focus p u (ServerT.toServer (api := inner) h)

/-- Compile a stateless `ServerT m api` into a plain `PFunctor.Handler`. -/
@[simps]
def ServerT.toPFunctorHandler {m : Type → Type v} {api : ApiSpec PUnit PUnit}
    (h : api.ServerT m) : Handler m api.toPFunctor where
  toFun req := ServerT.toServer h ⟨PUnit.unit, req⟩

/-- Lift a plain `ServerT m api` into a `ServerWithCtxT Ctx m api` that ignores `ctx`. -/
def ServerT.withIgnoredCtx {S_in S_out Ctx : Type} {m : Type → Type v}
    {api : ApiSpec S_in S_out} (h : api.ServerT m) : api.ServerWithCtxT Ctx m :=
  match api, h with
  | .empty, _ => PUnit.unit
  | .ep _, h => fun _ ↦ h
  | .alt l r, h =>
    ⟨ServerT.withIgnoredCtx (api := l) h.left, ServerT.withIgnoredCtx (api := r) h.right⟩
  | .prefixPath _ inner, h => ServerT.withIgnoredCtx (api := inner) h
  | .focusOptic _ _ _ inner, h => ServerT.withIgnoredCtx (api := inner) h
  | .focus _ _ inner, h => ServerT.withIgnoredCtx (api := inner) h

/-- Compile a `ServerWithCtxT Ctx m api` into a `PFunctor.Handler`. -/
def ServerWithCtxT.toHandler {S_in S_out Ctx : Type} {m : Type → Type v}
    {api : ApiSpec S_in S_out} (h : api.ServerWithCtxT Ctx m) :
    Handler m (WithCtx Ctx api.toTransitionSpec.toIPFunctor.sigmaPFunctor) :=
  match api, h with
  | .empty, _ => ⟨fun req ↦ nomatch req.2.2⟩
  | .ep _, h => Endpoint.HandlerWithCtxT.toHandler h
  | .alt l r, h =>
    ⟨fun
      | ⟨ctx, ⟨s, .inl a⟩⟩ => ServerWithCtxT.toHandler (api := l) h.left ⟨ctx, ⟨s, a⟩⟩
      | ⟨ctx, ⟨s, .inr b⟩⟩ => ServerWithCtxT.toHandler (api := r) h.right ⟨ctx, ⟨s, b⟩⟩⟩
  | .prefixPath _ inner, h => ServerWithCtxT.toHandler (api := inner) h
  | .focusOptic _ _ _ inner, h =>
    ⟨fun ⟨ctx, ⟨_, ⟨w, r⟩⟩⟩ ↦ ServerWithCtxT.toHandler (api := inner) h ⟨ctx, ⟨w.val, r⟩⟩⟩
  | .focus _ _ inner, h =>
    ⟨fun ⟨ctx, ⟨_, ⟨w, r⟩⟩⟩ ↦ ServerWithCtxT.toHandler (api := inner) h ⟨ctx, ⟨w.val, r⟩⟩⟩

/-- `ServerT.withIgnoredCtx` agrees pointwise with `WithCtx.ignoring`. -/
theorem ServerWithCtxT.toHandler_withIgnoredCtx {S_in S_out Ctx : Type} {m : Type → Type v}
    {api : ApiSpec S_in S_out} (h : api.ServerT m)
    (req : (WithCtx Ctx api.toTransitionSpec.toIPFunctor.sigmaPFunctor).A) :
    ServerWithCtxT.toHandler (ServerT.withIgnoredCtx (Ctx := Ctx) h) req =
      WithCtx.ignoring Ctx (ServerT.toServer h) req :=
  match api, h, req with
  | .empty, _, ⟨_, ⟨_, e⟩⟩ => nomatch e
  | .ep _, _, _ => rfl
  | .alt l r, h, ⟨ctx, ⟨s, req⟩⟩ =>
    match req with
    | .inl a => toHandler_withIgnoredCtx (api := l) h.left ⟨ctx, ⟨s, a⟩⟩
    | .inr b => toHandler_withIgnoredCtx (api := r) h.right ⟨ctx, ⟨s, b⟩⟩
  | .prefixPath _ inner, h, req => toHandler_withIgnoredCtx (api := inner) h req
  | .focusOptic _ _ _ inner, h, req => by
    rcases req with ⟨ctx, ⟨_, ⟨w, r⟩⟩⟩
    exact toHandler_withIgnoredCtx (api := inner) h ⟨ctx, ⟨w.val, r⟩⟩
  | .focus _ _ inner, h, req => by
    rcases req with ⟨ctx, ⟨_, ⟨w, r⟩⟩⟩
    exact toHandler_withIgnoredCtx (api := inner) h ⟨ctx, ⟨w.val, r⟩⟩

/-- Hoist a `ServerT m api` across a monad morphism `f`. -/
def ServerT.hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {api : ApiSpec S_in S_out} (h : api.ServerT m) : api.ServerT n :=
  match api, h with
  | .empty, _ => PUnit.unit
  | .ep _, h => Endpoint.HandlerT.hoist @f h
  | .alt l r, h => ⟨ServerT.hoist @f (api := l) h.left, ServerT.hoist @f (api := r) h.right⟩
  | .prefixPath _ inner, h => ServerT.hoist @f (api := inner) h
  | .focusOptic _ _ _ inner, h => ServerT.hoist @f (api := inner) h
  | .focus _ _ inner, h => ServerT.hoist @f (api := inner) h

/-- Hoist a `ServerWithCtxT Ctx m api` across a monad morphism `f`. -/
def ServerWithCtxT.hoist {S_in S_out Ctx : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {api : ApiSpec S_in S_out} (h : api.ServerWithCtxT Ctx m) :
    api.ServerWithCtxT Ctx n :=
  match api, h with
  | .empty, _ => PUnit.unit
  | .ep _, h => Endpoint.HandlerWithCtxT.hoist @f h
  | .alt l r, h =>
    ⟨ServerWithCtxT.hoist @f (api := l) h.left, ServerWithCtxT.hoist @f (api := r) h.right⟩
  | .prefixPath _ inner, h => ServerWithCtxT.hoist @f (api := inner) h
  | .focusOptic _ _ _ inner, h => ServerWithCtxT.hoist @f (api := inner) h
  | .focus _ _ inner, h => ServerWithCtxT.hoist @f (api := inner) h

/-- `ServerT.toServer` commutes pointwise with `ServerT.hoist`. -/
theorem ServerT.toServer_hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {api : ApiSpec S_in S_out} (h : api.ServerT m)
    (req : api.toTransitionSpec.toIPFunctor.sigmaPFunctor.A) :
    ServerT.toServer (ServerT.hoist @f h) req = f (ServerT.toServer h req) :=
  match api, h, req with
  | .empty, _, req => nomatch req.2
  | .ep _, h, req => Endpoint.invokeGuard_hoist @f h req.1 req.2
  | .alt l r, h, ⟨s, req⟩ =>
    match req with
    | .inl a => toServer_hoist @f (api := l) h.left ⟨s, a⟩
    | .inr b => toServer_hoist @f (api := r) h.right ⟨s, b⟩
  | .prefixPath _ inner, h, req => toServer_hoist @f (api := inner) h req
  | .focusOptic _ _ _ inner, h, req => by
    rcases req with ⟨_, ⟨w, r⟩⟩
    exact toServer_hoist @f (api := inner) h ⟨w.val, r⟩
  | .focus _ _ inner, h, req => by
    rcases req with ⟨_, ⟨w, r⟩⟩
    exact toServer_hoist @f (api := inner) h ⟨w.val, r⟩

/-- `ServerWithCtxT.toHandler` commutes pointwise with `ServerWithCtxT.hoist`. -/
theorem ServerWithCtxT.toHandler_hoist {S_in S_out Ctx : Type}
    {m : Type → Type v} {n : Type → Type w} (f : ∀ {α}, m α → n α)
    {api : ApiSpec S_in S_out} (h : api.ServerWithCtxT Ctx m)
    (req : (WithCtx Ctx api.toTransitionSpec.toIPFunctor.sigmaPFunctor).A) :
    ServerWithCtxT.toHandler (ServerWithCtxT.hoist @f h) req =
      f (ServerWithCtxT.toHandler h req) :=
  match api, h, req with
  | .empty, _, ⟨_, ⟨_, e⟩⟩ => nomatch e
  | .ep _, h, ⟨ctx, ⟨s, r⟩⟩ => Endpoint.invokeGuard_hoist @f (h ctx) s r
  | .alt l r, h, ⟨ctx, ⟨s, req⟩⟩ =>
    match req with
    | .inl a => toHandler_hoist @f (api := l) h.left ⟨ctx, ⟨s, a⟩⟩
    | .inr b => toHandler_hoist @f (api := r) h.right ⟨ctx, ⟨s, b⟩⟩
  | .prefixPath _ inner, h, req => toHandler_hoist @f (api := inner) h req
  | .focusOptic _ _ _ inner, h, req => by
    rcases req with ⟨ctx, ⟨_, ⟨w, r⟩⟩⟩
    exact toHandler_hoist @f (api := inner) h ⟨ctx, ⟨w.val, r⟩⟩
  | .focus _ _ inner, h, req => by
    rcases req with ⟨ctx, ⟨_, ⟨w, r⟩⟩⟩
    exact toHandler_hoist @f (api := inner) h ⟨ctx, ⟨w.val, r⟩⟩

/-- Curried client bundle mirroring a stateless `ApiSpec PUnit PUnit`. -/
abbrev ClientT (m : Type → Type v) (err : Type) (api : ApiSpec PUnit PUnit) : Type v :=
  api.MapAlt fun _ ep ↦ ep.ClientT m err

/-- Derive a curried `ClientT` bundle from a typed client handler on a focus-free stateless API. -/
def toClient {m : Type → Type v} {err : Type} :
    (api : ApiSpec PUnit PUnit) → Handler m (api.toPFunctor.withExcept err) →
      (hff : api.isFocusFree = true := by rfl) → api.ClientT m err
  | .empty, _, _ => PUnit.unit
  | .ep e, h, _ => Endpoint.toClient e h
  | .alt l r, h, hff => by
    simp only [isFocusFree, Bool.and_eq_true] at hff
    exact ⟨l.toClient ⟨fun req ↦ h (.inl req)⟩ hff.1,
           r.toClient ⟨fun req ↦ h (.inr req)⟩ hff.2⟩
  | .prefixPath _ inner, h, hff => inner.toClient h hff
  | .focusOptic _ _ _ _, _, hff | .focus _ _ _, _, hff => by simp [isFocusFree] at hff

end ApiSpec

/-! ## Static API introspection -/

/-- Static metadata record for a single endpoint, suitable for route tables and docs. -/
structure EndpointDoc where
  /-- HTTP method. -/
  method : Std.Http.Method
  /-- Formatted path template (e.g. `"/entries/:id"`). -/
  path : String
  /-- Success status code. -/
  status : Std.Http.Status
  /-- Declared query parameter names. -/
  queryParams : List String
  /-- Declared normalized header names. -/
  headers : List String
  /-- Declared cookie names. -/
  cookies : List String := []
  /-- Whether the endpoint expects a request body. -/
  hasBody : Bool
  /-- Static response wire schema. -/
  response : ResponseSchema
  /-- Optional summary text. -/
  summary : Option String
  deriving Repr

/-- Format a static `PathSeg` list as a leading-slash URL template. -/
def formatPathTemplate (segs : List PathSeg) : String :=
  "/" ++ String.intercalate "/" (segs.map fun
    | .lit s => s
    | .capture name => ":" ++ name
    | .captureAll name => "*" ++ name)

/-- Build static route metadata for an endpoint over an explicit `parts` list. -/
def describeParts {S_in S_out : Type} (ep : Endpoint S_in S_out)
    (parts : List RoutePart) : EndpointDoc where
  method := ep.method
  path := formatPathTemplate (RequestSpec.pathPattern parts)
  status := ep.status
  queryParams := RequestSpec.queryNames parts
  headers := RequestSpec.headerNames parts
  cookies := RequestSpec.cookieNames parts
  hasBody := RequestSpec.hasBody parts
  response := ep.respSchema
  summary := ep.summary

/-- Produce static route metadata for an `Endpoint`. -/
def Endpoint.describe {S_in S_out : Type} (ep : Endpoint S_in S_out) : EndpointDoc :=
  describeParts ep ep.parts

/-- Produce static route metadata for a `MountedEndpoint` (including accumulated prefixes). -/
def MountedEndpoint.describe {S_in S_out : Type}
    (m : MountedEndpoint S_in S_out) : EndpointDoc :=
  describeParts m.ep m.parts

/-- Produce static route metadata for every endpoint in an `ApiSpec`. -/
def ApiSpec.describe {S_in S_out : Type} (api : ApiSpec S_in S_out) : List EndpointDoc :=
  api.endpoints.map MountedEndpoint.describe

end PolyFunServer.Api
