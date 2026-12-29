module

public import PolyFunServer.Api.Request

/-!
# Endpoints, state optics, transition policies, and unified verbs

Defines:
* `CtxPass S` / `DefaultCtxPass S`: controls whether handlers elide (`PUnit`) or receive `s : S`.
* `Transition S_in S_out P R`: typed `.borrow` / `.consume` / `.spawn` token lifecycle policy.
* `StateOptic S_in S_out A B`: continuation-encoded affine state optic supporting total
  composition (`StateOptic.comp`).
* `EndpointMeta` and `Endpoint S_in S_out`: minimal typed HTTP endpoint with `prependLit`,
  `prependPart`, `withMeta`, `withSummary`, `withTag`, `rateCost`, `noRateLimit`, curried
  `refine`, `consume*`, and `spawn*`.
* Unified verbs: `Verb`, `Get`, `Post`, `Put`, `Patch`, `Delete`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Core PolyFunServer.Schema

/-! ## Context passing and token transitions -/

/-- Controls whether an endpoint's handler omits its state parameter (stateless `PUnit`)
or receives `s : S` as its leading argument. -/
inductive CtxPass (S : Type) : Type where
  /-- Elide the state parameter (valid only when `S = PUnit`). -/
  | elide (h : S = PUnit := by rfl)
  /-- Pass `s : S` as the leading handler parameter. -/
  | pass

/-- Default `CtxPass` instance: elides `PUnit`, passes every other state type `S`. -/
class DefaultCtxPass (S : Type) where
  /-- Chosen context-passing mode for `S`. -/
  mode : CtxPass S

attribute [reducible] DefaultCtxPass.mode

@[reducible] instance (priority := high) instDefaultCtxPassUnit : DefaultCtxPass PUnit where
  mode := .elide rfl

@[reducible] instance (priority := low) instDefaultCtxPassState (S : Type) : DefaultCtxPass S where
  mode := .pass

/-- Typed token lifecycle and successor-state transition policy for an endpoint. -/
inductive Transition (S_in S_out P : Type) (R : S_in → P → Type) : Type where
  /-- Read-only call leaving the state unchanged (requires `S_in = S_out`). -/
  | borrow (hEq : S_in = S_out := by rfl)
  /-- Consumes the caller token and mints a token for the computed successor state. -/
  | consume (nextFn : (s : S_in) → (p : P) → R s p → S_out)
  /-- Keeps the caller token valid and mints a child token for the computed state. -/
  | spawn (nextFn : (s : S_in) → (p : P) → R s p → S_out)

namespace Transition

/-- Token-usage tag corresponding to a `Transition`. -/
@[reducible] def usage {S_in S_out P : Type} {R : S_in → P → Type} :
    Transition S_in S_out P R → TokenUsage
  | .borrow _ => .borrow
  | .consume _ => .consume
  | .spawn _ => .spawn

/-- Boolean predicate identifying `.borrow` transitions. -/
@[reducible] def isBorrow {S_in S_out P : Type} {R : S_in → P → Type} :
    Transition S_in S_out P R → Bool
  | .borrow _ => true
  | .consume _ | .spawn _ => false

/-- Compute the successor state produced by a transition. -/
@[reducible] def next {S_in S_out P : Type} {R : S_in → P → Type} :
    Transition S_in S_out P R → (s : S_in) → (p : P) → R s p → S_out
  | .borrow hEq, s, _, _ => hEq ▸ s
  | .consume fn, s, p, r => fn s p r
  | .spawn fn, s, p, r => fn s p r

/-- Map the response family contravariantly across a transition. -/
@[reducible] def comapResp {S_in S_out P P' : Type}
    {R : S_in → P → Type} {R' : S_in → P' → Type}
    (proj : P' → P) (mapR : ∀ {s p'}, R' s p' → R s (proj p')) :
    Transition S_in S_out P R → Transition S_in S_out P' R'
  | .borrow hEq => .borrow hEq
  | .consume fn => .consume fun s p' r' ↦ fn s (proj p') (mapR r')
  | .spawn fn => .spawn fun s p' r' ↦ fn s (proj p') (mapR r')

/-- Map a `RespFamily` contravariantly across a transition while keeping `.const` static. -/
@[reducible] def comapRespFamily {S_in S_out P P' : Type} (proj : P' → P) :
    {rf : RespFamily S_in P} → Transition S_in S_out P rf.eval →
      Transition S_in S_out P' (rf.comapParams proj).eval
  | .const _, tr => tr.comapResp proj _root_.id
  | .dep _, tr => tr.comapResp proj _root_.id

end Transition

/-! ## Continuation-encoded affine state optics -/

/-- Affine state optic focusing `S_in → S_out` onto an inner state pair `A → B`.
The continuation encoding makes `StateOptic.comp` total without requiring a dummy default state. -/
structure StateOptic (S_in S_out A B : Type) : Type where
  /-- Focus an outer input state into `(innerIn, setter)` when applicable. -/
  focus : S_in → Option (A × (B → S_out))

namespace StateOptic

/-- Identity state optic. -/
@[reducible] def id {S_in S_out : Type} : StateOptic S_in S_out S_in S_out :=
  ⟨fun s ↦ some (s, fun b ↦ b)⟩

/-- Build a `StateOptic` from a `(preview, update)` pair. -/
@[reducible] def ofPair {S_in S_out A B : Type}
    (preview : S_in → Option A) (update : S_in → B → S_out) : StateOptic S_in S_out A B :=
  ⟨fun s ↦ (preview s).map fun a ↦ (a, update s)⟩

/-- Compose an outer optic with an inner optic. -/
@[reducible] def comp {P Q A B C D : Type}
    (outer : StateOptic P Q A B) (inner : StateOptic A B C D) : StateOptic P Q C D :=
  ⟨fun p ↦ (outer.focus p).bind fun (a, putO) ↦
    (inner.focus a).map fun (c, putI) ↦ (c, fun d ↦ putO (putI d))⟩

/-- Extract just the optional inner input state. -/
@[reducible] def preview {S_in S_out A B : Type} (o : StateOptic S_in S_out A B)
    (s : S_in) : Option A :=
  (o.focus s).map Prod.fst

end StateOptic

/-! ## Endpoint metadata and definition -/

/-- Open metadata attached to an endpoint (summary, tags, and inline rate-limit weight). -/
structure EndpointMeta where
  /-- Optional short human-readable description. -/
  summary : Option String := none
  /-- Tags used for OpenAPI grouping and tag-based rate-limit cost inheritance. -/
  tags : List String := []
  /-- Inline rate-limit weight (`none` = inherit tag/default, `some (some c)` = cost `c`,
  `some none` = exempt from rate limiting). -/
  rateCost? : Option (Option Nat) := none
  deriving DecidableEq, BEq, Repr

namespace EndpointMeta

/-- Resolve the effective rate-limit weight for an endpoint using explicit cost first, then the
first matching tag in `tagCosts`, then `defaultCost`. -/
def effectiveRateCost (m : EndpointMeta) (tagCosts : List (String × Option Nat) := [])
    (defaultCost : Option Nat := some 1) : Option Nat :=
  match m.rateCost? with
  | some override => override
  | none =>
    match m.tags.findSome? fun t ↦ (tagCosts.find? fun p ↦ p.1 == t).map Prod.snd with
    | some c => c
    | none => defaultCost

end EndpointMeta

/-! ## Curried predicate helpers for `Endpoint.refine` -/

/-- Type-level combinator for one step of a curried refinement predicate. -/
@[reducible] def ParamPredCons (hasA : Bool) (A : Type) (hasB : Bool) (B : Type)
    (cont : (B → Type) → Type) (T : ParamsCons hasA A hasB B → Type) : Type :=
  match hasA, hasB with
  | true, true => (x : A) → cont fun q ↦ T (x, q)
  | true, false => (x : A) → T x → Prop
  | false, _ => cont fun q ↦ T q

/-- Evaluate one step of a `ParamPredCons` using projections so it reduces on symbolic `p`. -/
@[reducible] def evalParamPredCons :
    (hasA : Bool) → {A : Type} → (hasB : Bool) → {B : Type} →
    {cont : (B → Type) → Type} →
    (∀ {T' : B → Type}, cont T' → (q : B) → T' q → Prop) →
    {T : ParamsCons hasA A hasB B → Type} →
    ParamPredCons hasA A hasB B cont T →
    (p : ParamsCons hasA A hasB B) → T p → Prop
  | true, _, true, _, _, ev, _, P, p, r => ev (P p.1) p.2 r
  | true, _, false, _, _, _, _, P, x, r => P x r
  | false, _, _, _, _, ev, _, P, q, r => ev P q r

/-- Curried refinement predicate type over the non-literal parameters of `parts`. -/
@[reducible] def ParamPredT :
    (parts : List RoutePart) → (RequestSpec.Params parts → Type) → Type
  | [], T => T PUnit.unit → Prop
  | part :: rest, T =>
    ParamPredCons part.hasParam part.Param (RequestSpec.hasAnyParam rest)
      (RequestSpec.Params rest) (ParamPredT rest) T

/-- Evaluate a `ParamPredT` on any `p : RequestSpec.Params parts`. -/
@[reducible] def evalParamPred :
    {parts : List RoutePart} → {T : RequestSpec.Params parts → Type} →
    ParamPredT parts T → (p : RequestSpec.Params parts) → T p → Prop
  | [], _, P, _, r => P r
  | part :: rest, _, P, p, r =>
    evalParamPredCons part.hasParam (RequestSpec.hasAnyParam rest)
      (fun P' q r' ↦ evalParamPred P' q r') P p r

/-- Curried refinement predicate type eliding `PUnit` when `cp = .elide`. -/
@[reducible] def CtxPredT : {S_in : Type} → CtxPass S_in → (parts : List RoutePart) →
    (S_in → RequestSpec.Params parts → Type) → Type
  | _, .elide h, parts, T => ParamPredT parts (T (h ▸ PUnit.unit))
  | _, .pass, parts, T => (s : _) → ParamPredT parts (T s)

/-- Evaluate a `CtxPredT` on any `(state, params, payload)`. -/
@[reducible] def evalCtxPred :
    {S_in : Type} → (cp : CtxPass S_in) → {parts : List RoutePart} →
    {T : S_in → RequestSpec.Params parts → Type} →
    CtxPredT cp parts T → (s : S_in) → (p : RequestSpec.Params parts) → T s p → Prop
  | _, .elide rfl, _, _, P, _, p, r => evalParamPred P p r
  | _, .pass, _, _, P, s, p, r => evalParamPred (P s) p r

/-- A single typed HTTP endpoint transitioning from input state `S_in` to output state `S_out`.
Defaults to stateless (`S_in := PUnit`, `S_out := S_in`). -/
structure Endpoint (S_in : Type := PUnit) (S_out : Type := S_in) : Type 1 where
  /-- Whether handlers elide (`PUnit`) or receive `s : S_in`. -/
  ctxPass : CtxPass S_in := .pass
  /-- Ordered request parts (path segments, captures, query, headers, cookies, body). -/
  parts : List RoutePart := []
  /-- HTTP verb matched by this endpoint. -/
  method : Std.Http.Method
  /-- Success HTTP status code emitted by this endpoint. -/
  status : Std.Http.Status := .ok
  /-- Static wire response schema for introspection. -/
  respSchema : ResponseSchema
  /-- Response family separating static `.const` from `(state, params)`-dependent `.dep`. -/
  respFamily : RespFamily S_in (RequestSpec.Params parts)
  /-- Wire response codec bundle at `status`. -/
  respCodec : respFamily.Codec status
  /-- Session token lifecycle and next-state transition policy. -/
  transition : Transition S_in S_out (RequestSpec.Params parts) respFamily.eval
  /-- Optional introspection and policy metadata (summary, tags, inline rate cost). -/
  info : EndpointMeta := {}

namespace Endpoint

/-- Optional short summary projected from `ep.info`. -/
abbrev summary {S_in S_out : Type} (ep : Endpoint S_in S_out) : Option String :=
  ep.info.summary

/-- Response type indexed by input state `s : S_in` and decoded request parameters `p`. -/
abbrev Resp {S_in S_out : Type} (ep : Endpoint S_in S_out)
    (s : S_in) (p : RequestSpec.Params ep.parts) : Type :=
  ep.respFamily.eval s p

/-- Evidence that a response family `F s p` is independent of request parameters `p`. -/
class ParamIndepResp {S P : Type} (F : S → P → Type) (R : outParam (S → Type)) where
  /-- Project `F s p` to `R s`. -/
  toCtxResp : ∀ {s p}, F s p → R s

instance {S P : Type} {R : S → Type} : ParamIndepResp (fun (s : S) (_ : P) ↦ R s) R where
  toCtxResp := _root_.id

/-- Evidence that a response type is `Except E Ok`, guiding inference in `consumeOnOk` /
`spawnOnOk`. -/
class ExceptResp {S P : Type} (F : S → P → Type)
    (E : outParam Type) (Ok : outParam (S → Type)) where
  /-- Convert `F s p` into `Except E (Ok s)`. -/
  toExcept : ∀ {s p}, F s p → Except E (Ok s)

instance {S P E : Type} {Ok : S → Type} :
    ExceptResp (fun (s : S) (_ : P) ↦ Except E (Ok s)) E Ok where
  toExcept := _root_.id

/-- Prepend a static literal path segment to an endpoint, preserving `Params`, `Resp`, codecs,
and `transition` definitionally. -/
@[reducible] def prependLit {S_in S_out : Type} (seg : String) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out :=
  { ep with parts := .lit seg :: ep.parts }

/-- Prepend any `RoutePart` to an endpoint whose `Resp` and `transition` depend only on the
inner parameters. -/
@[reducible] def prependPart {S_in S_out : Type} (part : RoutePart) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out where
  ctxPass := ep.ctxPass
  parts := part :: ep.parts
  method := ep.method
  status := ep.status
  respSchema := ep.respSchema
  respFamily := ep.respFamily.comapParams (RequestSpec.tailParams part ep.parts)
  respCodec := ep.respCodec.comapParams (RequestSpec.tailParams part ep.parts)
  transition := ep.transition.comapRespFamily (RequestSpec.tailParams part ep.parts)
  info := ep.info

/-- Prepend a list of `RoutePart`s onto an endpoint in left-to-right wire order. -/
@[reducible] def prependParts {S_in S_out : Type} :
    List RoutePart → Endpoint S_in S_out → Endpoint S_in S_out
  | [], ep => ep
  | p :: rest, ep => prependPart p (prependParts rest ep)

/-- Transform an endpoint's `EndpointMeta`. -/
@[reducible] def withMeta {S_in S_out : Type} (f : EndpointMeta → EndpointMeta)
    (ep : Endpoint S_in S_out) : Endpoint S_in S_out :=
  { ep with info := f ep.info }

/-- Attach a short summary description to an endpoint. -/
@[reducible] def withSummary {S_in S_out : Type} (doc : String) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out :=
  ep.withMeta fun m ↦ { m with summary := some doc }

/-- Append a single tag to an endpoint (avoiding duplicates). -/
@[reducible] def withTag {S_in S_out : Type} (tag : String) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out :=
  ep.withMeta fun m ↦ { m with tags := if m.tags.contains tag then m.tags else m.tags ++ [tag] }

/-- Append multiple tags to an endpoint (avoiding duplicates). -/
@[reducible] def withTags {S_in S_out : Type} (tags : List String) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out :=
  tags.foldl (fun acc t ↦ acc.withTag t) ep

/-- Set an explicit per-endpoint rate-limit cost. -/
@[reducible] def rateCost {S_in S_out : Type} (cost : Nat) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out :=
  ep.withMeta fun m ↦ { m with rateCost? := some (some cost) }

/-- Exempt an endpoint from rate limiting. -/
@[reducible] def noRateLimit {S_in S_out : Type} (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out :=
  ep.withMeta fun m ↦ { m with rateCost? := some none }

/-- Refine an endpoint's response with a curried predicate (eliding `PUnit` state when stateless
and refining directly inside `Except E Ok` / `WithHeader` / `WithSetCookie`), keeping the static
wire `respSchema` unchanged and validating automatically on decode. -/
@[reducible] def refine {S_in S_out : Type} (ep : Endpoint S_in S_out)
    {Payload : S_in → RequestSpec.Params ep.parts → Type}
    [rt : ∀ s p, RefineTarget (ep.Resp s p) (Payload s p)]
    (P : CtxPredT ep.ctxPass ep.parts Payload)
    [∀ s p, DecidablePred (evalCtxPred ep.ctxPass P s p)] : Endpoint S_in S_out where
  ctxPass := ep.ctxPass
  parts := ep.parts
  method := ep.method
  status := ep.status
  respSchema := ep.respSchema
  respFamily := .dep fun s p ↦ (rt s p).Refined (evalCtxPred ep.ctxPass P s p)
  respCodec s p :=
    (ep.respCodec.at s p).refineTarget (rt := rt s p) (evalCtxPred ep.ctxPass P s p)
  transition :=
    match ep.transition with
    | .borrow hEq => .borrow hEq
    | .consume fn => .consume fun s p r ↦ fn s p ((rt s p).toRaw r)
    | .spawn fn => .spawn fun s p r ↦ fn s p ((rt s p).toRaw r)
  info := ep.info

/-- Convert an endpoint into a `.consume` transition using `(s, p, r)`. -/
@[reducible] def consumeWithParams {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    (nextState : (s : S_in) → (p : RequestSpec.Params ep.parts) → ep.Resp s p → S_out') :
    Endpoint S_in S_out' :=
  { ep with transition := .consume nextState }

/-- Convert an endpoint whose response depends only on state `s` into a `.consume` transition
using `(s, r)`. -/
@[reducible] def consume {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    {R : S_in → Type} [inst : ParamIndepResp ep.Resp R]
    (nextState : (s : S_in) → R s → S_out') : Endpoint S_in S_out' :=
  ep.consumeWithParams fun s _ r ↦ nextState s (inst.toCtxResp r)

/-- Build a next-state transition callback branching on `ExceptResp.toExcept`. -/
@[reducible] def onOkNext {S_in S_out' P E : Type} {R : S_in → P → Type} {Ok : S_in → Type}
    [inst : ExceptResp R E Ok] (onErr : S_in → S_out') (onOk : (s : S_in) → Ok s → S_out')
    (s : S_in) (p : P) (r : R s p) : S_out' :=
  match inst.toExcept r with | .ok a => onOk s a | .error _ => onErr s

/-- Convert a fallible (`Except E Ok`) endomorphic endpoint into a `.consume` transition that
advances to `onOk s a` on `.ok a` and stays in `s` on `.error _`. -/
@[reducible] def consumeOnOk {S : Type} (ep : Endpoint S S)
    {E : Type} {Ok : S → Type} [ExceptResp ep.Resp E Ok] (onOk : (s : S) → Ok s → S) :
    Endpoint S S :=
  { ep with transition := .consume (onOkNext _root_.id onOk) }

/-- Convert a fallible (`Except E Ok`) endpoint into a `.consume` transition returning
`some (onOk s a)` on `.ok a` and `none` on `.error _` (for `ApiSpec.guardStay` / `whenStay`). -/
@[reducible] def consumeOnOkWith {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    {E : Type} {Ok : S_in → Type} [ExceptResp ep.Resp E Ok]
    (onOk : (s : S_in) → Ok s → S_out') : Endpoint S_in (Option S_out') :=
  { ep with transition := .consume (onOkNext (fun _ ↦ none) fun s a ↦ some (onOk s a)) }

/-- Convert an endpoint into a `.spawn` transition using `(s, p, r)`. -/
@[reducible] def spawnWithParams {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    (nextState : (s : S_in) → (p : RequestSpec.Params ep.parts) → ep.Resp s p → S_out') :
    Endpoint S_in S_out' :=
  { ep with transition := .spawn nextState }

/-- Convert an endpoint whose response depends only on state `s` into a `.spawn` transition
using `(s, r)`. -/
@[reducible] def spawn {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    {R : S_in → Type} [inst : ParamIndepResp ep.Resp R]
    (nextState : (s : S_in) → R s → S_out') : Endpoint S_in S_out' :=
  ep.spawnWithParams fun s _ r ↦ nextState s (inst.toCtxResp r)

/-- Convert a fallible (`Except E Ok`) endomorphic endpoint into a `.spawn` transition that
mints `onOk s a` on `.ok a` and stays in `s` on `.error _`. -/
@[reducible] def spawnOnOk {S : Type} (ep : Endpoint S S)
    {E : Type} {Ok : S → Type} [ExceptResp ep.Resp E Ok] (onOk : (s : S) → Ok s → S) :
    Endpoint S S :=
  { ep with transition := .spawn (onOkNext _root_.id onOk) }

/-- Convert a fallible (`Except E Ok`) endpoint into a `.spawn` transition returning
`some (onOk s a)` on `.ok a` and `none` on `.error _`. -/
@[reducible] def spawnOnOkWith {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    {E : Type} {Ok : S_in → Type} [ExceptResp ep.Resp E Ok]
    (onOk : (s : S_in) → Ok s → S_out') : Endpoint S_in (Option S_out') :=
  { ep with transition := .spawn (onOkNext (fun _ ↦ none) fun s a ↦ some (onOk s a)) }

end Endpoint

/-! ## Unified verb constructors -/

/-- Read-only (`.borrow`) endpoint constructor parameterized by HTTP method and any static,
state-dependent, or `StatusTag`-wrapped response specification. -/
@[reducible] def Verb {S : Type} (method : Std.Http.Method) {Spec : Type 1}
    (spec : Spec) {st : Std.Http.Status} [cp : DefaultCtxPass S]
    [er : EndpointResp S spec st] : Endpoint S S where
  ctxPass := cp.mode
  parts := []
  method := method
  status := st
  respSchema := er.respSchema
  respFamily := er.respFamily.comapParams fun _ ↦ PUnit.unit
  respCodec := er.codec.comapParams fun _ ↦ PUnit.unit
  transition := .borrow

/-- `GET` endpoint (defaults to `200 OK`; wrap response with `Created`, `Accepted`, `NoContent`,
or `WithStatus` for other status codes). -/
abbrev Get {S : Type} {Spec : Type 1} (spec : Spec) {st : Std.Http.Status}
    [DefaultCtxPass S] [EndpointResp S spec st] : Endpoint S S :=
  Verb .get spec

/-- `POST` endpoint (defaults to `200 OK`). -/
abbrev Post {S : Type} {Spec : Type 1} (spec : Spec) {st : Std.Http.Status}
    [DefaultCtxPass S] [EndpointResp S spec st] : Endpoint S S :=
  Verb .post spec

/-- `PUT` endpoint (defaults to `200 OK`). -/
abbrev Put {S : Type} {Spec : Type 1} (spec : Spec) {st : Std.Http.Status}
    [DefaultCtxPass S] [EndpointResp S spec st] : Endpoint S S :=
  Verb .put spec

/-- `PATCH` endpoint (defaults to `200 OK`). -/
abbrev Patch {S : Type} {Spec : Type 1} (spec : Spec) {st : Std.Http.Status}
    [DefaultCtxPass S] [EndpointResp S spec st] : Endpoint S S :=
  Verb .patch spec

/-- `DELETE` endpoint (defaults to `200 OK`). -/
abbrev Delete {S : Type} {Spec : Type 1} (spec : Spec) {st : Std.Http.Status}
    [DefaultCtxPass S] [EndpointResp S spec st] : Endpoint S S :=
  Verb .delete spec

end PolyFunServer.Api
