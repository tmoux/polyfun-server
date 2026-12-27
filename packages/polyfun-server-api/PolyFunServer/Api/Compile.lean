module

public import PolyFunServer.Api.Spec

/-!
# Compilation from `ApiSpec` to `TransitionSpec`, `Protocol`, `ServerT`, and `ClientT`

Bridges the declarative `ApiSpec S_in S_out` DSL directly to `PolyFunServer.Core`:

* `ApiSpec.toTransitionSpec`: compiles any `ApiSpec S_in S_out` to
  `PolyFunServer.Core.TransitionSpec S_in S_out`.
* `ApiSpec.toProtocol`: packages an endomorphic `ApiSpec S S` with an initial state
  and `BorrowStays` proof into a `PolyFunServer.Core.Protocol S`.
* `ApiSpec.toPFunctor`: extracts the plain `PFunctor` of a stateless `ApiSpec PUnit PUnit`.
* `ApiSpec.ServerT` / `ServerT.toServer` / `ServerT.hoist`: ergonomic curried handler
  type built via `ApiSpec.MapAlt`.
* `ApiSpec.ServerWithCtxT` / `ServerWithCtxT.toHandler` / `ServerWithCtxT.hoist`:
  curried handler type receiving an ambient caller context.
* `ApiSpec.ClientT` / `ApiSpec.toClient`: matching curried client functions derived
  from a stateless `ApiSpec PUnit PUnit`.
* `ApiSpec.describe`: static introspection table of routes and response schemas.
-/

@[expose] public section

namespace PolyFunServer.Api

universe u v w

open PFunctor PolyFunServer.Core PolyFunServer.Schema

/-! ## Compilation to `TransitionSpec`, `Protocol`, and `PFunctor` -/

namespace Endpoint

/-- Compile a single endpoint into a `PolyFunServer.Core.TransitionSpec`. Requests at
state `s` carry a witness that the endpoint's guard matched `s` together with its typed
request parameters. -/
def toTransitionSpec {S_in S_out : Type} (ep : Endpoint S_in S_out) :
    TransitionSpec.{0, 0, 0, 0} S_in S_out where
  toIPFunctor :=
    { A := fun s ↦ { c : ep.guard.Ctx // ep.guard.check s = some c } × RequestSpec.Params ep.parts
      B := fun _ req ↦ ep.Resp req.1.val req.2
      src := fun s req resp ↦ ep.next s req.1.val req.1.property req.2 resp }
  usage _ req := ep.usage req.1.val req.2

end Endpoint

namespace ApiSpec

/-- Compile an `ApiSpec S_in S_out` into a `PolyFunServer.Core.TransitionSpec S_in S_out`
by structural recursion, delegating alternation directly to `TransitionSpec.sum`. -/
def toTransitionSpec {S_in S_out : Type} :
    ApiSpec S_in S_out → TransitionSpec.{0, 0, 0, 0} S_in S_out
  | .empty =>
    { toIPFunctor :=
        { A := fun _ ↦ PEmpty
          B := fun _ e ↦ nomatch e
          src := fun _ e _ ↦ nomatch e }
      usage := fun _ e ↦ nomatch e }
  | .endpoint ep => ep.toTransitionSpec
  | .alt l r => l.toTransitionSpec.sum r.toTransitionSpec

/-- Every `.borrow` endpoint in `api` preserves state in `api.toTransitionSpec`. -/
theorem borrowStays_toTransitionSpec {S : Type} :
    ∀ (api : ApiSpec S S), api.BorrowStays →
      ∀ (s : S) (r : api.toTransitionSpec.Req s) (resp : api.toTransitionSpec.Resp s r),
        api.toTransitionSpec.usage s r = .borrow →
        api.toTransitionSpec.next s r resp = s
  | .empty, _, _, e, _, _ => nomatch e
  | .endpoint _, hb, s, ⟨⟨c, hc⟩, p⟩, resp, hu =>
    (ApiSpec.BorrowStays.ofEndpoint hb).stay s c hc p resp hu
  | .alt l _, hb, s, .inl r, resp, hu =>
    borrowStays_toTransitionSpec l (ApiSpec.BorrowStays.left hb) s r resp hu
  | .alt _ r, hb, s, .inr req, resp, hu =>
    borrowStays_toTransitionSpec r (ApiSpec.BorrowStays.right hb) s req resp hu

/-- Package an endomorphic `ApiSpec S S` with an initial state `init` and a proof that
every `.borrow` endpoint preserves state into a `PolyFunServer.Core.Protocol S`. -/
def toProtocol {S : Type} (api : ApiSpec S S) (init : S)
    (hb : api.BorrowStays := by api_borrow_stays) :
    Protocol.{0, 0, 0} S where
  toTransitionSpec := api.toTransitionSpec
  init := init
  borrow_stays := borrowStays_toTransitionSpec api hb

/-- Extract the stateless `PFunctor` of a 1-state `ApiSpec PUnit PUnit`. -/
def toPFunctor (api : ApiSpec PUnit PUnit) : PFunctor.{0, 0} where
  A := api.toTransitionSpec.Req PUnit.unit
  B := api.toTransitionSpec.Resp PUnit.unit

end ApiSpec

/-! ## Ergonomic server handler types (`ServerT`, `ServerWithCtxT`) and clients (`ClientT`) -/

namespace Endpoint

/-- Curried handler type over the non-literal parameters of `parts`, omitting parameters
entirely when `parts` contains only static literal segments. -/
@[reducible] def ParamHandlerT (m : Type → Type v) :
    (parts : List RoutePart) → (R : RequestSpec.Params parts → Type) → Type v
  | [], R => m (R PUnit.unit)
  | part :: rest, R =>
    if hp : part.hasParam then
      if hrest : RequestSpec.hasAnyParam rest then
        (x : part.Param) →
          ParamHandlerT m rest fun q ↦
            R (cast (by simp [RequestSpec.Params, hp, hrest]) (x, q))
      else
        (x : part.Param) →
          m (R (cast (by simp [RequestSpec.Params, hp, hrest]) x))
    else
      ParamHandlerT m rest fun q ↦
        R (cast (by simp [RequestSpec.Params, hp]) q)

/-- Ergonomic handler type for a single endpoint `ep`:
* For `.pred _` guards (`StateGuard.any`, `when`), omits the context argument.
* For `.prism C _` guards (`StateGuard.id`, `ofPrism`), passes `(c : C)` first.
* Curries all non-literal request parameters in declaration order. -/
@[reducible] def HandlerT {S_in S_out : Type} (m : Type → Type v)
    (ep : Endpoint S_in S_out) : Type v :=
  match hg : ep.guard with
  | .pred _ => ParamHandlerT m ep.parts (ep.Resp (hg ▸ PUnit.unit))
  | .prism C _ => (c : C) → ParamHandlerT m ep.parts (ep.Resp (hg ▸ c))

/-- Ergonomic handler type receiving an ambient context value `ctx : Ctx` before the endpoint's
guard context and parameters. -/
@[reducible] def HandlerWithCtxT {S_in S_out : Type} (Ctx : Type) (m : Type → Type v)
    (ep : Endpoint S_in S_out) : Type v :=
  Ctx → ep.HandlerT m

/-- Invoke a curried `ParamHandlerT` on any `p : RequestSpec.Params parts`. -/
def invokeParam {m : Type → Type v} :
    {parts : List RoutePart} → {R : RequestSpec.Params parts → Type} →
    ParamHandlerT m parts R → (p : RequestSpec.Params parts) → m (R p)
  | [], _, h, PUnit.unit => h
  | part :: rest, R, h, p =>
    if hp : part.hasParam then
      if hrest : RequestSpec.hasAnyParam rest then
        let pair : part.Param × RequestSpec.Params rest :=
          cast (by simp [RequestSpec.Params, hp, hrest]) p
        let h' : (x : part.Param) →
            ParamHandlerT m rest fun q ↦
              R (cast (by simp [RequestSpec.Params, hp, hrest]) (x, q)) :=
          cast (by simp [ParamHandlerT, hp, hrest]) h
        have hback : cast (by simp [RequestSpec.Params, hp, hrest]) pair = p := by
          simp [pair]
        hback ▸ invokeParam (h' pair.1) pair.2
      else
        let x : part.Param := cast (by simp [RequestSpec.Params, hp, hrest]) p
        let h' : (x : part.Param) →
            m (R (cast (by simp [RequestSpec.Params, hp, hrest]) x)) :=
          cast (by simp [ParamHandlerT, hp, hrest]) h
        have hback : cast (by simp [RequestSpec.Params, hp, hrest]) x = p := by
          simp [x]
        hback ▸ h' x
    else
      let q : RequestSpec.Params rest := cast (by simp [RequestSpec.Params, hp]) p
      let h' : ParamHandlerT m rest fun q ↦
          R (cast (by simp [RequestSpec.Params, hp]) q) :=
        cast (by simp [ParamHandlerT, hp]) h
      have hback : cast (by simp [RequestSpec.Params, hp]) q = p := by
        simp [q]
      hback ▸ invokeParam h' q

/-- Construct a curried `ParamHandlerT` from a uniform function over `RequestSpec.Params parts`. -/
def mkParam {m : Type → Type v} :
    {parts : List RoutePart} → {R : RequestSpec.Params parts → Type} →
    ((p : RequestSpec.Params parts) → m (R p)) → ParamHandlerT m parts R
  | [], _, f => f PUnit.unit
  | part :: rest, R, f =>
    if hp : part.hasParam then
      if hrest : RequestSpec.hasAnyParam rest then
        cast (by simp [ParamHandlerT, hp, hrest]) fun (x : part.Param) ↦
          mkParam fun (q : RequestSpec.Params rest) ↦
            f (cast (by simp [RequestSpec.Params, hp, hrest]) (x, q))
      else
        cast (by simp [ParamHandlerT, hp, hrest]) fun (x : part.Param) ↦
          f (cast (by simp [RequestSpec.Params, hp, hrest]) x)
    else
      cast (by simp [ParamHandlerT, hp])
        (mkParam fun (q : RequestSpec.Params rest) ↦
          f (cast (by simp [RequestSpec.Params, hp]) q))

private theorem eqRec_apply_eq {α : Type} {F : α → Type v} (f : ∀ a, F a) {a b : α} (h : a = b) :
    h ▸ f a = f b := by
  subst h; rfl

/-- Round-trip: invoking `mkParam f` on `p` recovers `f p`. -/
@[simp] theorem invokeParam_mkParam {m : Type → Type v} :
    ∀ {parts : List RoutePart} {R : RequestSpec.Params parts → Type}
      (f : (p : RequestSpec.Params parts) → m (R p)) (p : RequestSpec.Params parts),
      invokeParam (mkParam f) p = f p
  | [], _, _, PUnit.unit => rfl
  | part :: rest, R, f, p => by
    by_cases hp : part.hasParam
    · by_cases hrest : RequestSpec.hasAnyParam rest
      · simp only [invokeParam, mkParam, hp, hrest, ↓reduceDIte, cast_cast, cast_eq,
          invokeParam_mkParam]
        exact eqRec_apply_eq f _
      · simp only [invokeParam, mkParam, hp, hrest, Bool.false_eq_true, ↓reduceDIte, cast_cast,
          cast_eq]
        exact eqRec_apply_eq f _
    · simp only [invokeParam, mkParam, hp, Bool.false_eq_true, ↓reduceDIte, cast_cast, cast_eq,
        invokeParam_mkParam]
      exact eqRec_apply_eq f _

/-- Hoist a `ParamHandlerT` across a natural transformation `f`. -/
def hoistParam {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {parts : List RoutePart}
    {R : RequestSpec.Params parts → Type} (h : ParamHandlerT m parts R) :
    ParamHandlerT n parts R :=
  mkParam fun p ↦ f (invokeParam h p)

/-- Invoke an endpoint's `HandlerT` given guard context `c` and decoded parameters `p`. -/
def invokeGuard {S_in S_out : Type} {m : Type → Type v} :
    {ep : Endpoint S_in S_out} → ep.HandlerT m →
    (c : ep.guard.Ctx) → (p : RequestSpec.Params ep.parts) → m (ep.Resp c p)
  | { guard := .pred _, .. }, h, PUnit.unit, p => invokeParam h p
  | { guard := .prism _ _, .. }, h, c, p => invokeParam (h c) p

/-- Convert an endpoint's ergonomic `HandlerT m ep` into a `Core.Server`. -/
@[simps]
def HandlerT.toServer {S_in S_out : Type} {m : Type → Type v}
    {ep : Endpoint S_in S_out} (h : ep.HandlerT m) :
    Core.Server ep.toTransitionSpec m where
  toFun req := invokeGuard h req.2.1.val req.2.2

/-- Change the monad of an endpoint handler along a natural transformation `f`. -/
def HandlerT.hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) : {ep : Endpoint S_in S_out} → ep.HandlerT m → ep.HandlerT n
  | { guard := .pred _, .. }, h => hoistParam @f h
  | { guard := .prism _ _, .. }, h => fun c ↦ hoistParam @f (h c)

theorem invokeGuard_hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) :
    ∀ {ep : Endpoint S_in S_out} (h : ep.HandlerT m)
      (c : ep.guard.Ctx) (p : RequestSpec.Params ep.parts),
      invokeGuard (HandlerT.hoist @f h) c p = f (invokeGuard h c p)
  | { guard := .pred _, .. }, _, PUnit.unit, p => invokeParam_mkParam _ p
  | { guard := .prism _ _, .. }, _, _, p => invokeParam_mkParam _ p

/-- Convert an endpoint's context-aware `HandlerWithCtxT Ctx m ep` into a `PFunctor.Handler`
over `WithCtx Ctx ep.toTransitionSpec.toIPFunctor.sigmaPFunctor`. -/
@[simps]
def HandlerWithCtxT.toHandler {S_in S_out Ctx : Type} {m : Type → Type v}
    {ep : Endpoint S_in S_out} (h : ep.HandlerWithCtxT Ctx m) :
    Handler m (WithCtx Ctx ep.toTransitionSpec.toIPFunctor.sigmaPFunctor) where
  toFun req := invokeGuard (h req.1) req.2.2.1.val req.2.2.2

/-- Change the monad of a context-aware endpoint handler along a natural transformation `f`. -/
def HandlerWithCtxT.hoist {S_in S_out Ctx : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {ep : Endpoint S_in S_out}
    (h : ep.HandlerWithCtxT Ctx m) : ep.HandlerWithCtxT Ctx n :=
  fun ctx ↦ HandlerT.hoist @f (h ctx)

/-- Lift a context-ignoring `Endpoint.HandlerT` into a single `Endpoint.HandlerWithCtxT` field,
allowing individual routes inside `ServerWithCtx` to opt out of receiving `ctx`. -/
@[reducible] def HandlerT.ignoringCtx {S_in S_out Ctx : Type} {m : Type → Type v}
    {ep : Endpoint S_in S_out} (h : ep.HandlerT m) : ep.HandlerWithCtxT Ctx m :=
  fun _ ↦ h

/-- Curried client function type for a stateless endpoint (`Endpoint PUnit PUnit`). -/
@[reducible] def ClientT (m : Type → Type v) (err : Type)
    (ep : Endpoint PUnit PUnit) : Type v :=
  match ep.guard.check PUnit.unit with
  | none => PUnit
  | some c => ParamHandlerT (fun α ↦ m (Except err α)) ep.parts (ep.Resp c)

/-- Build a curried client function for a stateless endpoint from a typed client handler. -/
def toClient {m : Type → Type v} {err : Type} (ep : Endpoint PUnit PUnit)
    (h : Handler m ((ApiSpec.endpoint ep).toPFunctor.withExcept err)) :
    ep.ClientT m err := by
  unfold ClientT
  cases hc : ep.guard.check PUnit.unit with
  | none => exact PUnit.unit
  | some c => exact mkParam fun p ↦ h (⟨c, hc⟩, p)

end Endpoint

namespace ApiSpec

/-- Ergonomic handler type mirroring the structure of an `ApiSpec`, built via `ApiSpec.MapAlt`. -/
abbrev ServerT {S_in S_out : Type} (m : Type → Type v) (api : ApiSpec S_in S_out) : Type v :=
  api.MapAlt (Endpoint.HandlerT m)

/-- Ergonomic context-aware handler type receiving `ctx : Ctx` on every endpoint. -/
abbrev ServerWithCtxT {S_in S_out : Type} (Ctx : Type) (m : Type → Type v)
    (api : ApiSpec S_in S_out) : Type v :=
  api.MapAlt (Endpoint.HandlerWithCtxT Ctx m)

/-- Compile a `ServerT m api` into a `PolyFunServer.Core.Server`. -/
def ServerT.toServer {S_in S_out : Type} {m : Type → Type v} :
    {api : ApiSpec S_in S_out} → api.ServerT m → Core.Server api.toTransitionSpec m
  | .empty, _ => ⟨fun req ↦ nomatch req.2⟩
  | .endpoint _, h => Endpoint.HandlerT.toServer h
  | .alt _ _, ⟨hl, hr⟩ =>
    ⟨fun
      | ⟨s, .inl a⟩ => ServerT.toServer hl ⟨s, a⟩
      | ⟨s, .inr b⟩ => ServerT.toServer hr ⟨s, b⟩⟩

/-- Compile a stateless `ServerT m api` (`ApiSpec PUnit PUnit`) into a plain `PFunctor.Handler`. -/
@[simps]
def ServerT.toPFunctorHandler {m : Type → Type v} {api : ApiSpec PUnit PUnit}
    (h : api.ServerT m) : Handler m api.toPFunctor where
  toFun req := ServerT.toServer h ⟨PUnit.unit, req⟩

/-- Lift a plain `ServerT m api` into a `ServerWithCtxT Ctx m api` that ignores `ctx`. -/
def ServerT.withIgnoredCtx {S_in S_out Ctx : Type} {m : Type → Type v} :
    {api : ApiSpec S_in S_out} → api.ServerT m → api.ServerWithCtxT Ctx m
  | .empty, _ => PUnit.unit
  | .endpoint _, h => fun _ ↦ h
  | .alt _ _, ⟨hl, hr⟩ => ⟨ServerT.withIgnoredCtx hl, ServerT.withIgnoredCtx hr⟩

/-- Compile a `ServerWithCtxT Ctx m api` into a `PFunctor.Handler` over
`WithCtx Ctx api.toTransitionSpec.toIPFunctor.sigmaPFunctor`. -/
def ServerWithCtxT.toHandler {S_in S_out Ctx : Type} {m : Type → Type v} :
    {api : ApiSpec S_in S_out} → api.ServerWithCtxT Ctx m →
      Handler m (WithCtx Ctx api.toTransitionSpec.toIPFunctor.sigmaPFunctor)
  | .empty, _ => ⟨fun req ↦ nomatch req.2.2⟩
  | .endpoint _, h => Endpoint.HandlerWithCtxT.toHandler h
  | .alt _ _, ⟨hl, hr⟩ =>
    ⟨fun
      | ⟨ctx, ⟨s, .inl a⟩⟩ => ServerWithCtxT.toHandler hl ⟨ctx, ⟨s, a⟩⟩
      | ⟨ctx, ⟨s, .inr b⟩⟩ => ServerWithCtxT.toHandler hr ⟨ctx, ⟨s, b⟩⟩⟩

/-- `ServerT.withIgnoredCtx` compiled via `ServerWithCtxT.toHandler` agrees pointwise with
`WithCtx.ignoring` on `ServerT.toServer`. -/
theorem ServerWithCtxT.toHandler_withIgnoredCtx {S_in S_out Ctx : Type} {m : Type → Type v}
    [Functor m] [LawfulFunctor m] :
    ∀ {api : ApiSpec S_in S_out} (h : api.ServerT m)
      (req : (WithCtx Ctx api.toTransitionSpec.toIPFunctor.sigmaPFunctor).A),
      ServerWithCtxT.toHandler (ServerT.withIgnoredCtx (Ctx := Ctx) h) req =
        WithCtx.ignoring Ctx (ServerT.toServer h) req
  | .empty, _, ⟨_, ⟨_, e⟩⟩ => nomatch e
  | .endpoint _, _, _ => by
    simp only [ServerWithCtxT.toHandler, ServerT.withIgnoredCtx,
      ServerT.toServer, WithCtx.ignoring, WithCtx.forget,
      Endpoint.HandlerWithCtxT.toHandler, Endpoint.HandlerT.toServer]
    exact (id_map _).symm
  | .alt _ _, ⟨hl, _⟩, ⟨ctx, ⟨s, .inl a⟩⟩ =>
    toHandler_withIgnoredCtx hl ⟨ctx, ⟨s, a⟩⟩
  | .alt _ _, ⟨_, hr⟩, ⟨ctx, ⟨s, .inr b⟩⟩ =>
    toHandler_withIgnoredCtx hr ⟨ctx, ⟨s, b⟩⟩

/-- Hoist a `ServerT m api` across a monad morphism `∀ {α}, m α → n α`. -/
def ServerT.hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) : {api : ApiSpec S_in S_out} → api.ServerT m → api.ServerT n
  | .empty, _ => PUnit.unit
  | .endpoint _, h => Endpoint.HandlerT.hoist @f h
  | .alt _ _, ⟨hl, hr⟩ => ⟨ServerT.hoist @f hl, ServerT.hoist @f hr⟩

/-- Hoist a `ServerWithCtxT Ctx m api` across a monad morphism `∀ {α}, m α → n α`. -/
def ServerWithCtxT.hoist {S_in S_out Ctx : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) :
    {api : ApiSpec S_in S_out} → api.ServerWithCtxT Ctx m → api.ServerWithCtxT Ctx n
  | .empty, _ => PUnit.unit
  | .endpoint _, h => Endpoint.HandlerWithCtxT.hoist @f h
  | .alt _ _, ⟨hl, hr⟩ => ⟨ServerWithCtxT.hoist @f hl, ServerWithCtxT.hoist @f hr⟩

theorem ServerT.toServer_hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) :
    ∀ {api : ApiSpec S_in S_out} (h : api.ServerT m)
      (req : api.toTransitionSpec.toIPFunctor.sigmaPFunctor.A),
      ServerT.toServer (ServerT.hoist @f h) req = f (ServerT.toServer h req)
  | .empty, _, req => nomatch req.2
  | .endpoint _, h, req => Endpoint.invokeGuard_hoist @f h req.2.1.val req.2.2
  | .alt _ _, ⟨hl, _⟩, ⟨s, .inl a⟩ => toServer_hoist @f hl ⟨s, a⟩
  | .alt _ _, ⟨_, hr⟩, ⟨s, .inr b⟩ => toServer_hoist @f hr ⟨s, b⟩

theorem ServerWithCtxT.toHandler_hoist {S_in S_out Ctx : Type}
    {m : Type → Type v} {n : Type → Type w} (f : ∀ {α}, m α → n α) :
    ∀ {api : ApiSpec S_in S_out} (h : api.ServerWithCtxT Ctx m)
      (req : (WithCtx Ctx api.toTransitionSpec.toIPFunctor.sigmaPFunctor).A),
      ServerWithCtxT.toHandler (ServerWithCtxT.hoist @f h) req =
        f (ServerWithCtxT.toHandler h req)
  | .empty, _, ⟨_, ⟨_, e⟩⟩ => nomatch e
  | .endpoint _, h, ⟨ctx, ⟨_, r⟩⟩ => Endpoint.invokeGuard_hoist @f (h ctx) r.1.val r.2
  | .alt _ _, ⟨hl, _⟩, ⟨ctx, ⟨s, .inl a⟩⟩ => toHandler_hoist @f hl ⟨ctx, ⟨s, a⟩⟩
  | .alt _ _, ⟨_, hr⟩, ⟨ctx, ⟨s, .inr b⟩⟩ => toHandler_hoist @f hr ⟨ctx, ⟨s, b⟩⟩

/-- Curried client bundle mirroring the `:<|>` tree of a stateless `ApiSpec PUnit PUnit`. -/
abbrev ClientT (m : Type → Type v) (err : Type) (api : ApiSpec PUnit PUnit) : Type v :=
  api.MapAlt (Endpoint.ClientT m err)

/-- Derive a curried `ClientT` bundle from any typed client handler over
`api.toPFunctor.withExcept err`. -/
def toClient {m : Type → Type v} {err : Type} :
    (api : ApiSpec PUnit PUnit) → Handler m (api.toPFunctor.withExcept err) →
      api.ClientT m err
  | .empty, _ => PUnit.unit
  | .endpoint ep, h => ep.toClient h
  | .alt l r, h =>
    ⟨l.toClient ⟨fun req ↦ h (.inl req)⟩, r.toClient ⟨fun req ↦ h (.inr req)⟩⟩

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

/-- Produce static route metadata for an `Endpoint`. -/
def Endpoint.describe {S_in S_out : Type} (ep : Endpoint S_in S_out) : EndpointDoc where
  method := ep.method
  path := formatPathTemplate (RequestSpec.pathPattern ep.parts)
  status := ep.status
  queryParams := RequestSpec.queryNames ep.parts
  headers := RequestSpec.headerNames ep.parts
  cookies := RequestSpec.cookieNames ep.parts
  hasBody := RequestSpec.bodyCount ep.parts > 0
  response := ep.respCodec.describe
  summary := ep.summary

/-- Produce static route metadata for every endpoint in an `ApiSpec`. -/
def ApiSpec.describe {S_in S_out : Type} (api : ApiSpec S_in S_out) : List EndpointDoc :=
  api.endpoints.map Endpoint.describe

end PolyFunServer.Api
