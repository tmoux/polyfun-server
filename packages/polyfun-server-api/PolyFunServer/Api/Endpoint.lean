module

public import PolyFunServer.Api.Request

/-!
# Endpoints, transition combinators, and verb constructors

Defines `Endpoint S_in S_out`, state-focusing (`Endpoint.focus`), path/part prefixing
(`prependLit`, `prependPart`), transition modifiers for both `.consume` (`consume`,
`consumeWithParams`, `consumeOnOk`) and `.spawn` (`spawn`, `spawnWithParams`, `spawnOnOk`),
`NeverBorrow` / `BorrowStays` typeclasses, and static/dependent verb
constructors (`Get`, `Post`, `PostCreated`, `PostNoContent`, `Put`, `Patch`, `Delete`,
`DeleteNoContent`, `Verb`, `GetDep`, `PostDep`, `PostCreatedDep`, `PutDep`, `PatchDep`,
`DeleteDep`, `VerbDep`, and `Transition`).
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Core PolyFunServer.Schema

/-- A single typed HTTP endpoint transitioning from input state `S_in` to output
state `S_out`. Defaults to stateless (`S_in := PUnit`, `S_out := S_in`), so `Endpoint`
is stateless, `Endpoint S` is an endomorphic stateful endpoint, and `Endpoint S_in S_out`
is heterogeneous. -/
structure Endpoint (S_in : Type := PUnit) (S_out : Type := S_in) : Type 1 where
  /-- State availability guard and extracted context. -/
  guard : StateGuard S_in := StateGuard.any S_in
  /-- Ordered request components (path segments, captures, query, headers, body). -/
  parts : List RoutePart := []
  /-- HTTP method matched by this endpoint. -/
  method : Std.Http.Method
  /-- Success HTTP status code emitted by this endpoint. -/
  status : Std.Http.Status := .ok
  /-- Underlying static wire response type. -/
  RawResp : Type
  /-- Wire response codec at `status`. -/
  respCodec : HttpResponseCodec status RawResp
  /-- Optional dependent response type refined by guard context and request parameters. -/
  Resp : guard.Ctx → RequestSpec.Params parts → Type
  /-- Erase a refined response to its static wire type. -/
  encodeResp : ∀ {c : guard.Ctx} {p : RequestSpec.Params parts}, Resp c p → RawResp
  /-- Validate and reconstruct a refined response from the decoded wire value. -/
  decodeResp : ∀ {c : guard.Ctx} {p : RequestSpec.Params parts},
      RawResp → Except DecodeError (Resp c p)
  /-- Session token lifecycle policy for this endpoint. -/
  usage : guard.Ctx → RequestSpec.Params parts → TokenUsage := fun _ _ ↦ .borrow
  /-- Next protocol state after handling request `p` with response `r` in state `s`. -/
  next : (s : S_in) → (c : guard.Ctx) → guard.check s = some c →
    (p : RequestSpec.Params parts) → Resp c p → S_out
  /-- Optional short human-readable description for introspection. -/
  summary : Option String := none

namespace Endpoint

/-- Lift an endpoint along an affine state focus `(preview, update)`, preserving
`parts`, `RawResp`, codecs, and (up to `StateGuard.preimage_Ctx`, definitionally for
concrete guards) `guard.Ctx`, `Resp`, and `usage`. -/
@[reducible] def focus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q)
    (ep : Endpoint S_in S_out) : Endpoint P Q where
  guard := ep.guard.preimage preview
  parts := ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp (StateGuard.preimage_Ctx preview ep.guard ▸ c) p
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage c p := ep.usage (StateGuard.preimage_Ctx preview ep.guard ▸ c) p
  next ps c hc p r :=
    let s := StateGuard.preimagePreview preview ep.guard hc
    update ps (ep.next s.val (StateGuard.preimage_Ctx preview ep.guard ▸ c)
      ((StateGuard.preimage_check_eq_some_iff preview ep.guard s.property c).mp hc) p r)
  summary := ep.summary

/-- Prepend a static literal path segment to an endpoint. Preserves `RequestSpec.Params`,
`Resp`, codecs, `usage`, and `next` definitionally. -/
@[reducible] def prependLit {S_in S_out : Type} (seg : String) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out where
  guard := ep.guard
  parts := .lit seg :: ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp c p
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage c p := ep.usage c p
  next s c hc p r := ep.next s c hc p r
  summary := ep.summary

/-- Prepend any `RoutePart` to an endpoint whose `Resp`, `usage`, and `next` only depend
on the inner parameters. -/
@[reducible] def prependPart {S_in S_out : Type} (part : RoutePart) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out where
  guard := ep.guard
  parts := part :: ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp c (RequestSpec.tailParams part ep.parts p)
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage c p := ep.usage c (RequestSpec.tailParams part ep.parts p)
  next s c hc p r := ep.next s c hc (RequestSpec.tailParams part ep.parts p) r
  summary := ep.summary

/-- Attach a short summary description to an endpoint. -/
@[reducible] def withSummary {S_in S_out : Type} (doc : String) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out where
  guard := ep.guard
  parts := ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp c p
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage c p := ep.usage c p
  next s c hc p r := ep.next s c hc p r
  summary := some doc

/-- Evidence that an endpoint's response family `F c p` is independent of request parameters `p`,
with context-indexed carrier `R c`. -/
class ParamIndepResp {C P : Type} (F : C → P → Type) (R : outParam (C → Type)) where
  /-- Project `F c p` to `R c`. -/
  toCtxResp : ∀ {c p}, F c p → R c

instance {C P : Type} {R : C → Type} : ParamIndepResp (fun (c : C) (_ : P) ↦ R c) R where
  toCtxResp := id

/-- Evidence that a response type is `Except E Ok`, allowing `consumeOnOk` / `spawnOnOk` to infer
`Ok` before elaborating the success transition callback. -/
class ExceptResp (T : Type) (E : outParam Type) (Ok : outParam Type) where
  /-- Convert into `Except E Ok`. -/
  toExcept : T → Except E Ok

instance {E Ok : Type} : ExceptResp (Except E Ok) E Ok where
  toExcept := id

/-- Convert an endpoint into a `.consume` or `.spawn` transition computing the successor state
from guard context `c`, decoded request parameters `p`, and typed response `r`. -/
@[reducible] def transitionWithParams {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    (policy : TokenUsage)
    (nextState : (c : ep.guard.Ctx) → (p : RequestSpec.Params ep.parts) → ep.Resp c p → S_out') :
    Endpoint S_in S_out' where
  guard := ep.guard
  parts := ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp c p
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage _ _ := policy
  next _ c _ p r := nextState c p r
  summary := ep.summary

/-- Convert an endpoint into a `.consume` transition computing the successor state from the
guard context `c`, decoded request parameters `p`, and typed response `r`. -/
@[reducible] def consumeWithParams {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    (nextState : (c : ep.guard.Ctx) → (p : RequestSpec.Params ep.parts) → ep.Resp c p → S_out') :
    Endpoint S_in S_out' :=
  ep.transitionWithParams .consume nextState

/-- Convert an endpoint whose response depends only on guard context `c` into a `.consume`
transition computing the successor state from `(c, r)`. -/
@[reducible] def consume {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    {R : ep.guard.Ctx → Type} [inst : ParamIndepResp ep.Resp R]
    (nextState : (c : ep.guard.Ctx) → R c → S_out') :
    Endpoint S_in S_out' :=
  ep.consumeWithParams fun c _ r ↦ nextState c (inst.toCtxResp r)

/-- Convert a fallible (`Except E α`) endpoint into a `.consume` or `.spawn` transition that
advances to `onOk c a` on `.ok a` and stays in the current state `s` on `.error _`. -/
@[reducible] def transitionOnOk {S : Type} (ep : Endpoint S S) (policy : TokenUsage)
    {E : Type} {Ok : ep.guard.Ctx → Type}
    [inst : ∀ c p, ExceptResp (ep.Resp c p) E (Ok c)]
    (onOk : (c : ep.guard.Ctx) → Ok c → S) : Endpoint S S where
  guard := ep.guard
  parts := ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp c p
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage _ _ := policy
  next s c _ p r :=
    match (inst c p).toExcept r with
    | .ok a => onOk c a
    | .error _ => s
  summary := ep.summary

/-- Convert a fallible (`Except E α`) endpoint into a `.consume` transition that advances to
`onOk c a` on `.ok a` and stays in the current state `s` on `.error _`. -/
@[reducible] def consumeOnOk {S : Type} (ep : Endpoint S S)
    {E : Type} {Ok : ep.guard.Ctx → Type}
    [inst : ∀ c p, ExceptResp (ep.Resp c p) E (Ok c)]
    (onOk : (c : ep.guard.Ctx) → Ok c → S) : Endpoint S S :=
  ep.transitionOnOk .consume onOk

/-- Convert an endpoint into a `.spawn` transition (minting a new child token without invalidating
the caller's token) computing the child state from `(c, p, r)`. -/
@[reducible] def spawnWithParams {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    (nextState : (c : ep.guard.Ctx) → (p : RequestSpec.Params ep.parts) → ep.Resp c p → S_out') :
    Endpoint S_in S_out' :=
  ep.transitionWithParams .spawn nextState

/-- Convert an endpoint whose response depends only on guard context `c` into a `.spawn`
transition computing the child state from `(c, r)`. -/
@[reducible] def spawn {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    {R : ep.guard.Ctx → Type} [inst : ParamIndepResp ep.Resp R]
    (nextState : (c : ep.guard.Ctx) → R c → S_out') :
    Endpoint S_in S_out' :=
  ep.spawnWithParams fun c _ r ↦ nextState c (inst.toCtxResp r)

/-- Convert a fallible (`Except E α`) endpoint into a `.spawn` transition that mints a token for
`onOk c a` on `.ok a` and leaves state `s` unchanged on `.error _`. -/
@[reducible] def spawnOnOk {S : Type} (ep : Endpoint S S)
    {E : Type} {Ok : ep.guard.Ctx → Type}
    [inst : ∀ c p, ExceptResp (ep.Resp c p) E (Ok c)]
    (onOk : (c : ep.guard.Ctx) → Ok c → S) : Endpoint S S :=
  ep.transitionOnOk .spawn onOk

/-- Evidence that an endpoint never uses `.borrow` token policy (i.e. always `.consume` or
`.spawn`), so focusing it with any `update` function vacuously satisfies `BorrowStays`. -/
class NeverBorrow {S_in S_out : Type} (ep : Endpoint S_in S_out) : Prop where
  /-- Every invocation uses a non-`.borrow` token policy. -/
  usage_ne_borrow : ∀ c p, ep.usage c p ≠ .borrow

instance instNeverBorrowConsume {S_in S_out : Type}
    (guard : StateGuard S_in) (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (Resp : guard.Ctx → RequestSpec.Params parts → Type)
    (encodeResp : ∀ {c p}, Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (Resp c p))
    (next : (s : S_in) → (c : guard.Ctx) → guard.check s = some c →
      (p : RequestSpec.Params parts) → Resp c p → S_out)
    (summary : Option String) :
    NeverBorrow (S_in := S_in) (S_out := S_out)
      (Endpoint.mk guard parts method status RawResp respCodec Resp
        encodeResp decodeResp (fun _ _ ↦ .consume) next summary) where
  usage_ne_borrow _ _ := by simp

instance instNeverBorrowSpawn {S_in S_out : Type}
    (guard : StateGuard S_in) (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (Resp : guard.Ctx → RequestSpec.Params parts → Type)
    (encodeResp : ∀ {c p}, Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (Resp c p))
    (next : (s : S_in) → (c : guard.Ctx) → guard.check s = some c →
      (p : RequestSpec.Params parts) → Resp c p → S_out)
    (summary : Option String) :
    NeverBorrow (S_in := S_in) (S_out := S_out)
      (Endpoint.mk guard parts method status RawResp respCodec Resp
        encodeResp decodeResp (fun _ _ ↦ .spawn) next summary) where
  usage_ne_borrow _ _ := by simp

instance instNeverBorrowFocus {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q)
    (ep : Endpoint S_in S_out) [hc : ep.NeverBorrow] :
    (ep.focus preview update).NeverBorrow where
  usage_ne_borrow _ p := hc.usage_ne_borrow _ p

instance (priority := low) instNeverBorrowSameParts {S_in S_out S_out' : Type}
    (ep : Endpoint S_in S_out) [h : ep.NeverBorrow]
    (method : Std.Http.Method) (status : Std.Http.Status)
    (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (encodeResp : ∀ {c p}, ep.Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (ep.Resp c p))
    (next : (s : S_in) → (c : ep.guard.Ctx) → ep.guard.check s = some c →
      (p : RequestSpec.Params ep.parts) → ep.Resp c p → S_out')
    (summary : Option String) :
    NeverBorrow (S_in := S_in) (S_out := S_out')
      (Endpoint.mk ep.guard ep.parts method status RawResp respCodec
        ep.Resp encodeResp decodeResp ep.usage next summary) where
  usage_ne_borrow := h.usage_ne_borrow

instance (priority := low) instNeverBorrowPrependLit {S_in S_out S_out' : Type}
    (ep : Endpoint S_in S_out) [h : ep.NeverBorrow]
    (seg : String) (method : Std.Http.Method) (status : Std.Http.Status)
    (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (encodeResp : ∀ {c p}, ep.Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (ep.Resp c p))
    (next : (s : S_in) → (c : ep.guard.Ctx) → ep.guard.check s = some c →
      (p : RequestSpec.Params ep.parts) → ep.Resp c p → S_out')
    (summary : Option String) :
    NeverBorrow (S_in := S_in) (S_out := S_out')
      (Endpoint.mk ep.guard (.lit seg :: ep.parts) method status RawResp respCodec
        ep.Resp encodeResp decodeResp ep.usage next summary) where
  usage_ne_borrow := h.usage_ne_borrow

instance (priority := low) instNeverBorrowPreserve {S_in S_out S_out' : Type}
    (ep : Endpoint S_in S_out) [h : ep.NeverBorrow]
    (parts : List RoutePart) (method : Std.Http.Method) (status : Std.Http.Status)
    (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (proj : RequestSpec.Params parts → RequestSpec.Params ep.parts)
    (encodeResp : ∀ {c p}, ep.Resp c (proj p) → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (ep.Resp c (proj p)))
    (next : (s : S_in) → (c : ep.guard.Ctx) → ep.guard.check s = some c →
      (p : RequestSpec.Params parts) → ep.Resp c (proj p) → S_out')
    (summary : Option String) :
    NeverBorrow (S_in := S_in) (S_out := S_out')
      (Endpoint.mk ep.guard parts method status RawResp respCodec
        (fun c p ↦ ep.Resp c (proj p)) encodeResp decodeResp
        (fun c p ↦ ep.usage c (proj p)) next summary) where
  usage_ne_borrow c p := h.usage_ne_borrow c (proj p)

/-- Condition that every `.borrow` call to `ep` leaves the state unchanged. -/
class BorrowStays {S : Type} (ep : Endpoint S S) : Prop where
  /-- Every `.borrow` invocation preserves the input state `s`. -/
  stay : ∀ (s : S) (c : ep.guard.Ctx) (hc : ep.guard.check s = some c)
    (p : RequestSpec.Params ep.parts) (r : ep.Resp c p),
    ep.usage c p = .borrow → ep.next s c hc p r = s

theorem BorrowStays.prependLit {S : Type} (seg : String) {ep : Endpoint S S}
    (h : ep.BorrowStays) : (ep.prependLit seg).BorrowStays :=
  ⟨h.stay⟩

theorem BorrowStays.prependPart {S : Type} (part : RoutePart) {ep : Endpoint S S}
    (h : ep.BorrowStays) : (ep.prependPart part).BorrowStays :=
  ⟨fun s c hc p r hu ↦ h.stay s c hc (RequestSpec.tailParams part ep.parts p) r hu⟩

theorem BorrowStays.focus {S P : Type} (preview : P → Option S) (update : P → S → P)
    (h_restore : ∀ p s, preview p = some s → update p s = p)
    {ep : Endpoint S S} (h : ep.BorrowStays) : (ep.focus preview update).BorrowStays :=
  ⟨by
    intro ps c hc p r hu
    dsimp only [Endpoint.focus]
    let s := StateGuard.preimagePreview preview ep.guard hc
    rw [h.stay s.val _ _ p r hu]
    exact h_restore ps s.val s.property⟩

/-- Any endpoint whose `next` returns its input state `s` satisfies `BorrowStays`. -/
instance instBorrowStaysOfIdentityNext {S : Type}
    (guard : StateGuard S) (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (Resp : guard.Ctx → RequestSpec.Params parts → Type)
    (encodeResp : ∀ {c p}, Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (Resp c p))
    (usage : guard.Ctx → RequestSpec.Params parts → TokenUsage)
    (summary : Option String) :
    Endpoint.BorrowStays (S := S)
      (Endpoint.mk guard parts method status RawResp respCodec Resp
        encodeResp decodeResp usage (fun s _ _ _ _ ↦ s) summary) where
  stay _ _ _ _ _ _ := rfl

/-- Any `NeverBorrow` endpoint (`.consume` or `.spawn`) vacuously satisfies `BorrowStays`. -/
instance (priority := low) instBorrowStaysOfNeverBorrow {S : Type}
    (ep : Endpoint S S) [h : ep.NeverBorrow] : ep.BorrowStays where
  stay _ c _ p _ hu := absurd hu (h.usage_ne_borrow c p)

/-- Any endpoint wrapping an inner `[ep.BorrowStays]` endpoint with the same `parts`, `usage`,
and `next` (covering `withSummary`) preserves `BorrowStays`. -/
instance (priority := low) instBorrowStaysSameParts {S : Type}
    (ep : Endpoint S S) [h : ep.BorrowStays]
    (method : Std.Http.Method) (status : Std.Http.Status)
    (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (encodeResp : ∀ {c p}, ep.Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (ep.Resp c p))
    (summary : Option String) :
    Endpoint.BorrowStays (S := S)
      (Endpoint.mk ep.guard ep.parts method status RawResp respCodec
        ep.Resp encodeResp decodeResp ep.usage ep.next summary) where
  stay := h.stay

/-- Any endpoint prepending a literal segment to an inner `[ep.BorrowStays]` endpoint
preserves `BorrowStays`. -/
instance (priority := low) instBorrowStaysPrependLit {S : Type}
    (ep : Endpoint S S) [h : ep.BorrowStays]
    (seg : String) (method : Std.Http.Method) (status : Std.Http.Status)
    (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (encodeResp : ∀ {c p}, ep.Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (ep.Resp c p))
    (summary : Option String) :
    Endpoint.BorrowStays (S := S)
      (Endpoint.mk ep.guard (.lit seg :: ep.parts) method status RawResp respCodec
        ep.Resp encodeResp decodeResp ep.usage ep.next summary) where
  stay := h.stay

/-- Any endpoint wrapping an inner `[ep.BorrowStays]` endpoint with unchanged `usage`/`next`
up to parameter projection `proj` (covering `prependPart`) preserves `BorrowStays`. -/
instance (priority := low) instBorrowStaysPreserve {S : Type}
    (ep : Endpoint S S) [h : ep.BorrowStays]
    (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (proj : RequestSpec.Params parts → RequestSpec.Params ep.parts)
    (encodeResp : ∀ {c p}, ep.Resp c (proj p) → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (ep.Resp c (proj p)))
    (summary : Option String) :
    Endpoint.BorrowStays (S := S)
      (Endpoint.mk ep.guard parts method status RawResp respCodec
        (fun c p ↦ ep.Resp c (proj p)) encodeResp decodeResp
        (fun c p ↦ ep.usage c (proj p))
        (fun s c hc p r ↦ ep.next s c hc (proj p) r) summary) where
  stay s c hc p r hu := h.stay s c hc (proj p) r hu

/-- Focusing an endpoint with state-preserving `update := fun s _ ↦ s` preserves `BorrowStays`. -/
instance instBorrowStaysFocusConst {S P : Type} (preview : P → Option S)
    (ep : Endpoint S S) [h : ep.BorrowStays] :
    (ep.focus preview (fun s _ ↦ s)).BorrowStays :=
  BorrowStays.focus preview (fun s _ ↦ s) (fun _ _ _ ↦ rfl) h

end Endpoint

/-! ## Verb constructors -/

/-- Read-only (`.borrow`) endpoint constructor for any HTTP verb, status, and response type
over an arbitrary state space `S` (preserving state `s`). -/
@[reducible] def Verb {S : Type} (method : Std.Http.Method) (status : Std.Http.Status)
    (resp : Type) [codec : HttpResponseCodec status resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S where
  guard := guard
  parts := []
  method := method
  status := status
  RawResp := resp
  respCodec := codec
  Resp _ _ := resp
  encodeResp r := r
  decodeResp r := .ok r
  usage _ _ := .borrow
  next s _ _ _ _ := s

/-- `GET` returning `200 OK`. -/
abbrev Get {S : Type} (resp : Type) [HttpResponseCodec .ok resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .get .ok resp guard

/-- `POST` returning `200 OK`. -/
abbrev Post {S : Type} (resp : Type) [HttpResponseCodec .ok resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .post .ok resp guard

/-- `POST` returning `201 Created`. -/
abbrev PostCreated {S : Type} (resp : Type) [HttpResponseCodec .created resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .post .created resp guard

/-- `POST` returning `204 No Content`. -/
abbrev PostNoContent {S : Type} (resp : Type := Unit) [HttpResponseCodec .noContent resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .post .noContent resp guard

/-- `PUT` returning `200 OK`. -/
abbrev Put {S : Type} (resp : Type) [HttpResponseCodec .ok resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .put .ok resp guard

/-- `PATCH` returning `200 OK`. -/
abbrev Patch {S : Type} (resp : Type) [HttpResponseCodec .ok resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .patch .ok resp guard

/-- `DELETE` returning `200 OK`. -/
abbrev Delete {S : Type} (resp : Type) [HttpResponseCodec .ok resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .delete .ok resp guard

/-- `DELETE` returning `204 No Content`. -/
abbrev DeleteNoContent {S : Type} (resp : Type := Unit) [HttpResponseCodec .noContent resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .delete .noContent resp guard

/-- Read-only (`.borrow`) endpoint constructor whose response type `Resp : guard.Ctx → Type`
depends on the guard's extracted context, inferring `RawResp`, `encodeResp`, and `decodeResp`
automatically via `WireRep`. -/
@[reducible] def VerbDep {S : Type} (method : Std.Http.Method) (status : Std.Http.Status)
    (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [wire : ∀ c, WireRep (Resp c) RawResp]
    [codec : HttpResponseCodec status RawResp] : Endpoint S S where
  guard := guard
  parts := []
  method := method
  status := status
  RawResp := RawResp
  respCodec := codec
  Resp c _ := Resp c
  encodeResp {c _} r := (wire c).toRaw r
  decodeResp {c _} raw := (wire c).ofRaw raw
  usage _ _ := .borrow
  next s _ _ _ _ := s

/-- Dependent `GET` returning `200 OK`. -/
abbrev GetDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .ok RawResp] : Endpoint S S :=
  VerbDep .get .ok guard Resp

/-- Dependent `POST` returning `200 OK`. -/
abbrev PostDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .ok RawResp] : Endpoint S S :=
  VerbDep .post .ok guard Resp

/-- Dependent `POST` returning `201 Created`. -/
abbrev PostCreatedDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .created RawResp] : Endpoint S S :=
  VerbDep .post .created guard Resp

/-- Dependent `PUT` returning `200 OK`. -/
abbrev PutDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .ok RawResp] : Endpoint S S :=
  VerbDep .put .ok guard Resp

/-- Dependent `PATCH` returning `200 OK`. -/
abbrev PatchDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .ok RawResp] : Endpoint S S :=
  VerbDep .patch .ok guard Resp

/-- Dependent `DELETE` returning `200 OK`. -/
abbrev DeleteDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .ok RawResp] : Endpoint S S :=
  VerbDep .delete .ok guard Resp

/-- Stateful transition endpoint constructor with explicit parts, usage policy, and
next-state function. -/
@[reducible] def Transition {S_in S_out : Type}
    (method : Std.Http.Method) (parts : List RoutePart)
    (status : Std.Http.Status) (resp : Type) [codec : HttpResponseCodec status resp]
    (usage : TokenUsage)
    (next : S_in → RequestSpec.Params parts → resp → S_out)
    (guard : StateGuard S_in := StateGuard.any S_in) :
    Endpoint S_in S_out where
  guard := guard
  parts := parts
  method := method
  status := status
  RawResp := resp
  respCodec := codec
  Resp _ _ := resp
  encodeResp r := r
  decodeResp r := .ok r
  usage _ _ := usage
  next s _ _ p r := next s p r

end PolyFunServer.Api
