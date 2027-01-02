module

public import PolyFunServer.Api.Spec

/-!
# Compilation from `ApiSpec` to `OpenProtocol`, `Protocol`, `Server`, and `Client`

Bridges the first-class `ApiSpec S_in S_out` DSL directly to `PolyFunServer.Core`:

* `ApiSpec.toOpenProtocol`: compiles `prefixPath` transparently and `focus` / `focusTransition`
  directly to `OpenProtocol.focus` (definitionally `rfl`).
* `ApiSpec.toProtocol`: packages an endomorphic `ApiSpec S S` with `init` and decidable
  `hb : api.borrowSafe = true := by decide`.
* `ApiSpec.Server` / `Server.toServer` / `Server.hoist`: cast-free curried handler types
  where `(api.prefixPath segs).Server m = api.Server m` and
  `(api.focusTransition p u inner).Server m = inner.Server m` hold definitionally.
* `ApiSpec.Client` / `ApiSpec.toClient`: matching curried client bundle for stateless APIs.
* `MountedEndpoint.describe` / `ApiSpec.describe`: static introspection table.
-/

@[expose] public section

namespace PolyFunServer.Api

universe u v w

open PFunctor PolyFunServer.Core PolyFunServer.Schema

/-! ## Compilation to `OpenProtocol`, `Protocol`, and `PFunctor` -/

namespace Endpoint

/-- Compile a single endpoint into a `PolyFunServer.Core.OpenProtocol`. -/
def toOpenProtocol {S_in S_out : Type} (ep : Endpoint S_in S_out) :
    OpenProtocol.{0, 0, 0, 0} S_in S_out where
  toIPFunctor :=
    { A := fun _ ↦ RequestParts.Params ep.parts
      B := fun s p ↦ ep.Resp s p
      src := fun s p r ↦ ep.transition.next s p r }
  usage _ _ := ep.transition.usage

end Endpoint

namespace ApiSpec

/-- Compile an `ApiSpec S_in S_out` into a `PolyFunServer.Core.OpenProtocol S_in S_out`. -/
def toOpenProtocol {S_in S_out : Type} :
    ApiSpec S_in S_out → OpenProtocol.{0, 0, 0, 0} S_in S_out
  | .empty =>
    { toIPFunctor :=
        { A := fun _ ↦ PEmpty
          B := fun _ e ↦ nomatch e
          src := fun _ e _ ↦ nomatch e }
      usage := fun _ e ↦ nomatch e }
  | .ep e => e.toOpenProtocol
  | .alt l r => l.toOpenProtocol.sum r.toOpenProtocol
  | .prefixPath _ inner => inner.toOpenProtocol
  | .focus p u _ inner => inner.toOpenProtocol.focus p u
  | .focusTransition p u inner => inner.toOpenProtocol.focus p u

private theorem no_borrow_of_hasBorrow_false {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out), api.hasBorrow = false →
      ∀ (s : S_in) (r : api.toOpenProtocol.Req s),
        api.toOpenProtocol.usage s r ≠ .borrow
  | .empty, _, _, e => nomatch e
  | .ep e, hb, _, _ => by
    cases ht : e.transition <;> simp [hasBorrow, Transition.isBorrow, ht] at hb
    all_goals simp [toOpenProtocol, Endpoint.toOpenProtocol, ht, Transition.usage]
  | .alt l r, hb, s, req => by
    simp only [hasBorrow, Bool.or_eq_false_iff] at hb
    cases req with
    | inl a => exact no_borrow_of_hasBorrow_false l hb.1 s a
    | inr b => exact no_borrow_of_hasBorrow_false r hb.2 s b
  | .prefixPath _ inner, hb, s, req => no_borrow_of_hasBorrow_false inner hb s req
  | .focus _ _ _ inner, hb, _, req => no_borrow_of_hasBorrow_false inner hb req.1.val req.2
  | .focusTransition _ _ inner, hb, _, req => no_borrow_of_hasBorrow_false inner hb req.1.val req.2

/-- Every endpoint in an `allBorrow` API uses `.borrow` token usage (so neither token issuing
nor token consumption is reachable). -/
theorem toOpenProtocol_usage_of_allBorrow {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out), api.allBorrow = true →
      ∀ (s : S_in) (r : api.toOpenProtocol.Req s),
        api.toOpenProtocol.usage s r = .borrow
  | .empty, _, _, e => nomatch e
  | .ep e, hb, _, _ => by
    cases ht : e.transition <;> simp [allBorrow, Transition.isBorrow, ht] at hb
    simp [toOpenProtocol, Endpoint.toOpenProtocol, ht, Transition.usage]
  | .alt l r, hb, s, req => by
    simp only [allBorrow, Bool.and_eq_true] at hb
    cases req with
    | inl a => exact toOpenProtocol_usage_of_allBorrow l hb.1 s a
    | inr b => exact toOpenProtocol_usage_of_allBorrow r hb.2 s b
  | .prefixPath _ inner, hb, s, req => toOpenProtocol_usage_of_allBorrow inner hb s req
  | .focus _ _ _ inner, hb, _, req =>
    toOpenProtocol_usage_of_allBorrow inner hb req.1.val req.2
  | .focusTransition _ _ inner, hb, _, req =>
    toOpenProtocol_usage_of_allBorrow inner hb req.1.val req.2

/-- Every `.borrow` endpoint in a `borrowSafe` endomorphic API preserves state. -/
theorem toOpenProtocol_next_of_borrowSafe {S : Type} :
    ∀ (api : ApiSpec S S), api.borrowSafe = true →
      ∀ (s : S) (r : api.toOpenProtocol.Req s) (resp : api.toOpenProtocol.Resp s r),
        api.toOpenProtocol.usage s r = .borrow →
        api.toOpenProtocol.next s r resp = s
  | .empty, _, _, e, _, _ => nomatch e
  | .ep e, _, s, p, resp, hu => by
    simp only [toOpenProtocol, Endpoint.toOpenProtocol, OpenProtocol.next] at hu ⊢
    cases ht : e.transition with
    | borrow hEq =>
      cases hEq
      simp [Transition.next]
    | consume _ | spawn _ =>
      simp [ht, Transition.usage] at hu
  | .alt l r, hb, s, req, resp, hu => by
    simp only [borrowSafe, Bool.and_eq_true] at hb
    cases req with
    | inl a => exact toOpenProtocol_next_of_borrowSafe l hb.1 s a resp hu
    | inr b => exact toOpenProtocol_next_of_borrowSafe r hb.2 s b resp hu
  | .prefixPath _ inner, hb, s, req, resp, hu =>
    toOpenProtocol_next_of_borrowSafe inner hb s req resp hu
  | .focus p u gp inner, hb, s, req, resp, hu => by
    rcases req with ⟨⟨s', hs'⟩, req⟩
    have hstay := toOpenProtocol_next_of_borrowSafe inner hb s' req resp hu
    simpa [toOpenProtocol, OpenProtocol.focus, IPFunctor.focus, OpenProtocol.next, hstay]
      using gp s s' hs'
  | .focusTransition _ _ inner, hb, _, req, _, hu => by
    rcases req with ⟨⟨s', _⟩, req⟩
    have hno : inner.hasBorrow = false := by simpa [borrowSafe] using hb
    exact absurd hu (no_borrow_of_hasBorrow_false inner hno s' req)

/-- Package an endomorphic `ApiSpec S S` with initial state `init` and decidable `borrowSafe`
proof into a `PolyFunServer.Core.Protocol S`. -/
def toProtocol {S : Type} (api : ApiSpec S S) (init : S)
    (hb : api.borrowSafe = true := by decide) : Protocol.{0, 0, 0} S where
  toOpenProtocol := api.toOpenProtocol
  init := init
  next_eq_of_borrow := toOpenProtocol_next_of_borrowSafe api hb

/-- Extract the stateless `PFunctor` of a 1-state `ApiSpec PUnit PUnit`. -/
def toPFunctor (api : ApiSpec PUnit PUnit) : PFunctor.{0, 0} where
  A := api.toOpenProtocol.Req PUnit.unit
  B := api.toOpenProtocol.Resp PUnit.unit

/-- Whether a stateless API contains no state-focusing nodes (so `toClient` is total). -/
def isFocusFree {S_in S_out : Type} : ApiSpec S_in S_out → Bool
  | .empty | .ep _ => true
  | .alt l r => l.isFocusFree && r.isFocusFree
  | .prefixPath _ inner => inner.isFocusFree
  | .focus _ _ _ _ | .focusTransition _ _ _ => false

end ApiSpec

/-! ## Cast-free curried handlers (`Server`) and clients (`Client`) -/

namespace Endpoint

/-- Type-level combinator for one step of a cast-free curried parameter handler. -/
@[reducible] def CurriedCons {m : Type → Type v} (hasA : Bool) (A : Type) (hasB : Bool) (B : Type)
    (cont : (B → Type) → Type v) (R : ParamsCons hasA A hasB B → Type) : Type v :=
  match hasA, hasB with
  | true, true => (x : A) → cont fun q ↦ R (x, q)
  | true, false => (x : A) → m (R x)
  | false, _ => cont fun q ↦ R q

/-- Invoke one step of a `CurriedCons` handler without casts or `Eq.rec`. -/
def invokeCurriedCons {m : Type → Type v} :
    (hasA : Bool) → {A : Type} → (hasB : Bool) → {B : Type} →
    {cont : (B → Type) → Type v} →
    (∀ {R' : B → Type}, cont R' → (q : B) → m (R' q)) →
    {R : ParamsCons hasA A hasB B → Type} →
    CurriedCons (m := m) hasA A hasB B cont R →
    (p : ParamsCons hasA A hasB B) → m (R p)
  | true, _, true, _, _, invF, _, h, (x, q) => invF (h x) q
  | true, _, false, _, _, _, _, h, x => h x
  | false, _, _, _, _, invF, _, h, q => invF h q

/-- Construct one step of a `CurriedCons` handler without casts or `Eq.rec`. -/
def mkCurriedCons {m : Type → Type v} :
    (hasA : Bool) → {A : Type} → (hasB : Bool) → {B : Type} →
    {cont : (B → Type) → Type v} →
    (∀ {R' : B → Type}, ((q : B) → m (R' q)) → cont R') →
    {R : ParamsCons hasA A hasB B → Type} →
    ((p : ParamsCons hasA A hasB B) → m (R p)) →
    CurriedCons (m := m) hasA A hasB B cont R
  | true, _, true, _, _, mkF, _, f => fun x ↦ mkF fun q ↦ f (x, q)
  | true, _, false, _, _, _, _, f => fun x ↦ f x
  | false, _, _, _, _, mkF, _, f => mkF fun q ↦ f q

private theorem invokeCurriedCons_mkCurriedCons {m : Type → Type v} :
    ∀ (hasA : Bool) {A : Type} (hasB : Bool) {B : Type}
      {cont : (B → Type) → Type v}
      (invF : ∀ {R' : B → Type}, cont R' → (q : B) → m (R' q))
      (mkF : ∀ {R' : B → Type}, ((q : B) → m (R' q)) → cont R')
      (_ : ∀ {R' : B → Type} (g : (q : B) → m (R' q)) (q : B), invF (mkF g) q = g q)
      {R : ParamsCons hasA A hasB B → Type}
      (f : (p : ParamsCons hasA A hasB B) → m (R p))
      (p : ParamsCons hasA A hasB B),
      invokeCurriedCons hasA hasB invF (mkCurriedCons hasA hasB mkF f) p = f p
  | true, _, true, _, _, _, _, hinv, _, f, (x, q) => hinv (fun q' ↦ f (x, q')) q
  | true, _, false, _, _, _, _, _, _, _, _ => rfl
  | false, _, _, _, _, _, _, hinv, _, f, q => hinv f q

/-- Curried handler type over the non-literal parameters of `parts` (cast-free). -/
@[reducible] def CurriedHandler (m : Type → Type v) :
    (parts : RequestParts) → (R : RequestParts.Params parts → Type) → Type v
  | [], R => m (R PUnit.unit)
  | part :: rest, R =>
    CurriedCons (m := m) part.hasParam part.Param (RequestParts.hasAnyParam rest)
      (RequestParts.Params rest) (CurriedHandler m rest) R

/-- Ergonomic handler type helper indexed explicitly by `StateArg S_in`. -/
@[reducible] def Handler.aux {S_in S_out : Type} (m : Type → Type v)
    (ep : Endpoint S_in S_out) : StateArg S_in → Type v
  | .elide h => CurriedHandler m ep.parts (ep.Resp (h ▸ PUnit.unit))
  | .pass => (s : S_in) → CurriedHandler m ep.parts (ep.Resp s)

/-- Ergonomic handler type for a single endpoint `ep` (elides `PUnit` when
`ep.stateArg = .elide`). -/
@[reducible] def Handler {S_in S_out : Type} (m : Type → Type v)
    (ep : Endpoint S_in S_out) : Type v :=
  Handler.aux m ep ep.stateArg

/-- Invoke a curried `CurriedHandler` on any `p : RequestParts.Params parts` (cast-free). -/
def invokeParam {m : Type → Type v} :
    {parts : RequestParts} → {R : RequestParts.Params parts → Type} →
    CurriedHandler m parts R → (p : RequestParts.Params parts) → m (R p)
  | [], _, h, PUnit.unit => h
  | part :: rest, _, h, p =>
    invokeCurriedCons part.hasParam (RequestParts.hasAnyParam rest)
      (fun h' q ↦ invokeParam h' q) h p

/-- Construct a curried `CurriedHandler` from a function over `RequestParts.Params parts`. -/
def mkParam {m : Type → Type v} :
    {parts : RequestParts} → {R : RequestParts.Params parts → Type} →
    ((p : RequestParts.Params parts) → m (R p)) → CurriedHandler m parts R
  | [], _, f => f PUnit.unit
  | part :: rest, _, f =>
    mkCurriedCons part.hasParam (RequestParts.hasAnyParam rest)
      (fun g ↦ mkParam g) f

/-- Round-trip: invoking `mkParam f` on `p` recovers `f p`. -/
@[simp] theorem invokeParam_mkParam {m : Type → Type v} :
    ∀ {parts : RequestParts} {R : RequestParts.Params parts → Type}
      (f : (p : RequestParts.Params parts) → m (R p)) (p : RequestParts.Params parts),
      invokeParam (mkParam f) p = f p
  | [], _, _, PUnit.unit => rfl
  | part :: rest, _, f, p =>
    invokeCurriedCons_mkCurriedCons part.hasParam (RequestParts.hasAnyParam rest)
      (fun h' q ↦ invokeParam h' q) (fun g ↦ mkParam g)
      (fun g q ↦ invokeParam_mkParam g q) f p

/-- Hoist a `CurriedHandler` across a natural transformation `f`. -/
def hoistParam {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {parts : RequestParts}
    {R : RequestParts.Params parts → Type} (h : CurriedHandler m parts R) :
    CurriedHandler n parts R :=
  mkParam fun p ↦ f (invokeParam h p)

/-- Invoke a `Handler.aux` value indexed explicitly by `StateArg S_in`. -/
def Handler.invokeAux {S_in S_out : Type} {m : Type → Type v} {ep : Endpoint S_in S_out} :
    (sa : StateArg S_in) → Handler.aux m ep sa →
      (s : S_in) → (p : RequestParts.Params ep.parts) → m (ep.Resp s p)
  | .elide heq, h, s, p => by
    subst heq; cases s; exact invokeParam h p
  | .pass, h, s, p => invokeParam (h s) p

/-- Invoke an endpoint's `Handler` given state `s` and decoded parameters `p`. -/
def Handler.invoke {S_in S_out : Type} {m : Type → Type v}
    {ep : Endpoint S_in S_out} (h : ep.Handler m)
    (s : S_in) (p : RequestParts.Params ep.parts) : m (ep.Resp s p) :=
  Handler.invokeAux ep.stateArg h s p

/-- Convert an endpoint's ergonomic `Handler m ep` into a `Core.Server`. -/
@[simps]
def Handler.toServer {S_in S_out : Type} {m : Type → Type v}
    {ep : Endpoint S_in S_out} (h : ep.Handler m) :
    Core.Server ep.toOpenProtocol m where
  toFun req := Handler.invoke h req.1 req.2

/-- Hoist a `Handler.aux` value indexed explicitly by `StateArg S_in`. -/
def hoistAux {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {ep : Endpoint S_in S_out} :
    (sa : StateArg S_in) → Handler.aux m ep sa → Handler.aux n ep sa
  | .elide _, h => hoistParam @f h
  | .pass, h => fun s ↦ hoistParam @f (h s)

/-- Change the monad of an endpoint handler along a natural transformation `f`. -/
def Handler.hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {ep : Endpoint S_in S_out} (h : ep.Handler m) :
    ep.Handler n :=
  hoistAux @f ep.stateArg h

private theorem invokeAux_hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {ep : Endpoint S_in S_out} :
    ∀ (sa : StateArg S_in) (h : Handler.aux m ep sa)
      (s : S_in) (p : RequestParts.Params ep.parts),
      Handler.invokeAux sa (hoistAux @f sa h) s p = f (Handler.invokeAux sa h s p)
  | .elide heq, h, s, p => by
    subst heq; cases s; simp [Handler.invokeAux, hoistAux, hoistParam]
  | .pass, h, s, p => by
    simp [Handler.invokeAux, hoistAux, hoistParam]

/-- `Endpoint.Handler.invoke` commutes with `Handler.hoist`. -/
theorem Handler.invoke_hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {ep : Endpoint S_in S_out} (h : ep.Handler m)
    (s : S_in) (p : RequestParts.Params ep.parts) :
    Handler.invoke (Handler.hoist @f h) s p = f (Handler.invoke h s p) :=
  invokeAux_hoist @f ep.stateArg h s p

/-- Curried client function type for a single endpoint (unified over `Endpoint.Handler`). -/
abbrev Client (m : Type → Type v) (err : Type) {S_in S_out : Type}
    (ep : Endpoint S_in S_out) : Type v :=
  ep.Handler (fun α ↦ m (Except err α))

/-- Build a curried client function for a stateless endpoint from a typed client handler. -/
def toClient {m : Type → Type v} {err : Type} (ep : Endpoint PUnit PUnit)
    (h : PFunctor.Handler m ((ApiSpec.ep ep).toPFunctor.withExcept err)) :
    ep.Client m err := by
  unfold Client Handler
  cases hcp : ep.stateArg with
  | elide _ => exact mkParam fun p ↦ h p
  | pass => exact fun s ↦ mkParam fun p ↦ by cases s; exact h p

end Endpoint

namespace ApiSpec

/-- Ergonomic handler type mirroring `api`. Definitionally invariant under `prefixPath`,
`focus`, and `focusTransition`. -/
abbrev Server {S_in S_out : Type} (m : Type → Type v) (api : ApiSpec S_in S_out) : Type v :=
  api.MapAlt fun _ ep ↦ ep.Handler m

/-- Compile a `Server m api` into a `PolyFunServer.Core.Server`. -/
def Server.toServer {S_in S_out : Type} {m : Type → Type v}
    {api : ApiSpec S_in S_out} (h : api.Server m) : Core.Server api.toOpenProtocol m :=
  match api, h with
  | .empty, _ => ⟨fun req ↦ nomatch req.2⟩
  | .ep _, h => Endpoint.Handler.toServer h
  | .alt l r, h =>
    ⟨fun
      | ⟨s, .inl a⟩ => Server.toServer (api := l) h.left ⟨s, a⟩
      | ⟨s, .inr b⟩ => Server.toServer (api := r) h.right ⟨s, b⟩⟩
  | .prefixPath _ inner, h => Server.toServer (api := inner) h
  | .focus p u _ inner, h => Core.Server.focus p u (Server.toServer (api := inner) h)
  | .focusTransition p u inner, h => Core.Server.focus p u (Server.toServer (api := inner) h)

/-- Compile a stateless `Server m api` into a plain `PFunctor.Handler`. -/
@[simps]
def Server.toPFunctorHandler {m : Type → Type v} {api : ApiSpec PUnit PUnit}
    (h : api.Server m) : PFunctor.Handler m api.toPFunctor where
  toFun req := Server.toServer h ⟨PUnit.unit, req⟩

/-- Hoist a `Server m api` across a monad morphism `f`. -/
def Server.hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {api : ApiSpec S_in S_out} (h : api.Server m) : api.Server n :=
  match api, h with
  | .empty, _ => PUnit.unit
  | .ep _, h => Endpoint.Handler.hoist @f h
  | .alt l r, h => ⟨Server.hoist @f (api := l) h.left, Server.hoist @f (api := r) h.right⟩
  | .prefixPath _ inner, h => Server.hoist @f (api := inner) h
  | .focus _ _ _ inner, h => Server.hoist @f (api := inner) h
  | .focusTransition _ _ inner, h => Server.hoist @f (api := inner) h

/-- `Server.toServer` commutes pointwise with `Server.hoist`. -/
theorem Server.toServer_hoist {S_in S_out : Type} {m : Type → Type v} {n : Type → Type w}
    (f : ∀ {α}, m α → n α) {api : ApiSpec S_in S_out} (h : api.Server m)
    (req : api.toOpenProtocol.toIPFunctor.sigmaPFunctor.A) :
    Server.toServer (Server.hoist @f h) req = f (Server.toServer h req) :=
  match api, h, req with
  | .empty, _, req => nomatch req.2
  | .ep _, h, req => Endpoint.Handler.invoke_hoist @f h req.1 req.2
  | .alt l r, h, ⟨s, req⟩ =>
    match req with
    | .inl a => toServer_hoist @f (api := l) h.left ⟨s, a⟩
    | .inr b => toServer_hoist @f (api := r) h.right ⟨s, b⟩
  | .prefixPath _ inner, h, req => toServer_hoist @f (api := inner) h req
  | .focus _ _ _ inner, h, req => by
    rcases req with ⟨_, ⟨w, r⟩⟩
    exact toServer_hoist @f (api := inner) h ⟨w.val, r⟩
  | .focusTransition _ _ inner, h, req => by
    rcases req with ⟨_, ⟨w, r⟩⟩
    exact toServer_hoist @f (api := inner) h ⟨w.val, r⟩

/-- Curried client bundle mirroring a stateless `ApiSpec PUnit PUnit`. -/
abbrev Client (m : Type → Type v) (err : Type) (api : ApiSpec PUnit PUnit) : Type v :=
  api.MapAlt fun _ ep ↦ ep.Client m err

/-- Derive a curried `Client` bundle from a typed client handler on a focus-free stateless API. -/
def toClient {m : Type → Type v} {err : Type} :
    (api : ApiSpec PUnit PUnit) → PFunctor.Handler m (api.toPFunctor.withExcept err) →
      (hff : api.isFocusFree = true := by rfl) → api.Client m err
  | .empty, _, _ => PUnit.unit
  | .ep e, h, _ => Endpoint.toClient e h
  | .alt l r, h, hff => by
    simp only [isFocusFree, Bool.and_eq_true] at hff
    exact ⟨l.toClient ⟨fun req ↦ h (.inl req)⟩ hff.1,
           r.toClient ⟨fun req ↦ h (.inr req)⟩ hff.2⟩
  | .prefixPath _ inner, h, hff => inner.toClient h hff
  | .focus _ _ _ _, _, hff | .focusTransition _ _ _, _, hff => by simp [isFocusFree] at hff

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
  /-- Whether the endpoint expects a request body. -/
  hasBody : Bool
  /-- Static response wire schema. -/
  response : ResponseSchema
  /-- Optional summary text. -/
  summary : Option String
  /-- OpenAPI/grouping tags attached to the endpoint. -/
  tags : List String := []
  deriving Repr

/-- Format a static `PathPattern` as a leading-slash URL template. -/
def formatPathTemplate (segs : PathPattern) : String :=
  "/" ++ String.intercalate "/" (segs.map fun
    | .lit s => s
    | .capture name => ":" ++ name
    | .captureAll name => "*" ++ name)

/-- Build static route metadata for an endpoint over an explicit `parts` list. -/
def describeParts {S_in S_out : Type} (ep : Endpoint S_in S_out)
    (parts : RequestParts) : EndpointDoc where
  method := ep.method
  path := formatPathTemplate (RequestParts.pathPattern parts)
  status := ep.status
  queryParams := RequestParts.queryNames parts
  headers := RequestParts.headerNames parts
  hasBody := RequestParts.hasBody parts
  response := ep.respSchema
  summary := ep.info.summary
  tags := ep.info.tags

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
