module

public import PolyFunServer.Api.Error
public import PolyFunServer.Api.Cookie

/-!
# Typed HTTP response codecs

`HttpResponseCodec status resp` encodes and decodes HTTP responses at a statically
chosen status code `status`, together with a static `ResponseSchema` descriptor for
API introspection. `LawfulHttpResponseCodec` certifies lossless round-tripping.

## Built-in lawful instances

* `Unit` at `.noContent` (204 No Content, empty body).
* `PlainText` at any status (`text/plain; charset=utf-8`).
* Any `[HasSchema α]` at any status (low-priority default JSON codec).
* `Except E α` at any `SuccessStatus` with `[HasSchema E]`, `[ErrorStatus E]`, and
  `[HttpResponseCodec status α]` (2xx decodes `.ok`, non-2xx decodes `.error`).
* `WithHeader name α resp` attaching a typed response header on top of any response codec.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-- Static description of an endpoint's response wire representation for introspection. -/
inductive ResponseSchema : Type where
  /-- Empty response body (e.g. `204 No Content`). -/
  | empty
  /-- JSON response body conforming to `schema`. -/
  | json (schema : Schema)
  /-- UTF-8 plain text response body (`text/plain; charset=utf-8`). -/
  | plainText
  /-- Response augmented with a typed header. -/
  | withHeader (name : String) (atom : Scalar) (inner : ResponseSchema)
  /-- Response augmented with a typed `Set-Cookie` header. -/
  | withSetCookie (name : String) (atom : Scalar) (inner : ResponseSchema)
  /-- Negotiated response returning either JSON or plain text. -/
  | negotiated (jsonSchema : Schema)
  /-- Fallible response returning either a typed error schema (non-2xx) or `okSchema` (2xx). -/
  | fallible (errSchema : Schema) (okSchema : ResponseSchema)
  deriving Repr

/-- Proof witness that an HTTP status is a 2xx success status. -/
class SuccessStatus (status : Std.Http.Status) : Prop where
  /-- `isSuccessStatus status` evaluates to `true`. -/
  isSuccess : isSuccessStatus status = true

instance : SuccessStatus .ok where isSuccess := rfl
instance : SuccessStatus .created where isSuccess := rfl
instance : SuccessStatus .accepted where isSuccess := rfl
instance : SuccessStatus .nonAuthoritativeInformation where isSuccess := rfl
instance : SuccessStatus .noContent where isSuccess := rfl
instance : SuccessStatus .resetContent where isSuccess := rfl
instance : SuccessStatus .partialContent where isSuccess := rfl
instance : SuccessStatus .multiStatus where isSuccess := rfl
instance : SuccessStatus .alreadyReported where isSuccess := rfl
instance : SuccessStatus .imUsed where isSuccess := rfl

/-- Codec converting a typed response value `resp` to and from `HttpResponse HttpBody`
at expected status `status`. -/
class HttpResponseCodec (status : Std.Http.Status) (resp : Type) where
  /-- Encode a typed response into an HTTP wire response. -/
  encodeResp : resp → HttpResponse HttpBody
  /-- Decode an HTTP wire response back into `resp`. -/
  decodeResp : HttpResponse HttpBody → Except DecodeError resp
  /-- Static wire descriptor for documentation and introspection. -/
  describe : ResponseSchema

/-- Lawfulness witness that `decodeResp ∘ encodeResp = .ok`. -/
class LawfulHttpResponseCodec (status : Std.Http.Status) (resp : Type)
    [inst : HttpResponseCodec status resp] : Prop where
  /-- Decoding an encoded response always recovers the original value. -/
  decode_encode : ∀ r : resp, inst.decodeResp (inst.encodeResp r) = .ok r

/-- Newtype for UTF-8 plain-text HTTP responses (`text/plain; charset=utf-8`). -/
structure PlainText where
  /-- Underlying UTF-8 string content. -/
  text : String
  deriving DecidableEq, BEq, Repr

instance : Coe String PlainText := ⟨PlainText.mk⟩

/-- Wrapper attaching a typed HTTP header `name` of type `α` to an inner response `resp`. -/
structure WithHeader (name : String) (α : Type) [HasAtom α] (resp : Type) where
  /-- Typed header value. -/
  headerVal : α
  /-- Underlying response payload. -/
  body : resp
  deriving DecidableEq, BEq, Repr

/-- `204 No Content` empty response codec for `Unit`. -/
instance instHttpResponseCodecNoContentUnit : HttpResponseCodec .noContent Unit where
  encodeResp _ := ⟨.noContent, [], .empty⟩
  decodeResp resp :=
    if statusCodeEq resp.status .noContent then
      match resp.body with
      | .empty => .ok ()
      | _ => .error (.parseError "empty body" "non-empty")
    else
      .error (.parseError "status 204" s!"{resp.status.toCode}")
  describe := .empty

instance instLawfulHttpResponseCodecNoContentUnit :
    LawfulHttpResponseCodec .noContent Unit where
  decode_encode
    | () => by simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp]

/-- UTF-8 plain-text response codec at any status (`text/plain; charset=utf-8`). -/
instance instHttpResponseCodecPlainText (status : Std.Http.Status) :
    HttpResponseCodec status PlainText where
  encodeResp p := ⟨status, [], .raw "text/plain; charset=utf-8" p.text.toUTF8⟩
  decodeResp resp :=
    if statusCodeEq resp.status status then
      match resp.body with
      | .raw ct bytes =>
        if mediaTypeEssence ct == "text/plain" then
          match String.fromUTF8? bytes with
          | some s => .ok ⟨s⟩
          | none => .error (.parseError "valid UTF-8" "invalid bytes")
        else
          .error (.parseError "text/plain" ct)
      | _ => .error (.parseError "raw text body" "non-raw")
    else
      .error (.parseError s!"status {status.toCode}" s!"{resp.status.toCode}")
  describe := .plainText

instance instLawfulHttpResponseCodecPlainText (status : Std.Http.Status) :
    LawfulHttpResponseCodec status PlainText where
  decode_encode p := by
    simp only [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp, statusCodeEq_self,
      ↓reduceIte, String.toUTF8_eq_toByteArray, String.fromUTF8?, p.text.isValidUTF8, ↓reduceDIte]
    have hct : (mediaTypeEssence "text/plain; charset=utf-8" == "text/plain") = true := by decide
    simp [hct]

/-- Default JSON response codec for any `[HasSchema α]` at any status. -/
instance (priority := low) instHttpResponseCodecJson (status : Std.Http.Status)
    (α : Type) [ia : HasSchema α] : HttpResponseCodec status α where
  encodeResp a := ⟨status, [], .json (HasSchema.encodeJson a)⟩
  decodeResp resp :=
    if statusCodeEq resp.status status then
      match resp.body with
      | .json j => HasSchema.decodeJson j
      | _ => .error (.parseError "json body" "non-json")
    else
      .error (.parseError s!"status {status.toCode}" s!"{resp.status.toCode}")
  describe := .json ia.schema

instance (priority := low) instLawfulHttpResponseCodecJson (status : Std.Http.Status)
    (α : Type) [HasSchema α] [LawfulHasSchema α] : LawfulHttpResponseCodec status α where
  decode_encode a := by
    simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp,
      LawfulHasSchema.decodeJson_encodeJson]

/-- Fallible response codec for `Except E α`; lawful whenever `SuccessStatus status` holds. -/
instance (priority := high) instHttpResponseCodecExcept (status : Std.Http.Status)
    (E α : Type) [ie : HasSchema E] [es : ErrorStatus E]
    [ia : HttpResponseCodec status α] :
    HttpResponseCodec status (Except E α) where
  encodeResp
    | .ok a => ia.encodeResp a
    | .error e => ⟨es.toStatus e, [], .json (HasSchema.encodeJson e)⟩
  decodeResp resp :=
    if isSuccessStatus resp.status then
      (ia.decodeResp resp).map .ok
    else
      match resp.body with
      | .json j => do
        let e ← HasSchema.decodeJson (α := E) j
        if statusCodeEq resp.status (es.toStatus e) then
          pure (.error e)
        else
          .error (.parseError s!"status {(es.toStatus e).toCode}" s!"{resp.status.toCode}")
      | _ => .error (.parseError "json error body" "non-json")
  describe := .fallible ie.schema ia.describe

/-- Helper property: encoding a response preserves the expected HTTP status. -/
class PreservesStatus (status : Std.Http.Status) (resp : Type)
    [inst : HttpResponseCodec status resp] : Prop where
  /-- Every encoded response carries `status`. -/
  status_eq : ∀ r : resp, (inst.encodeResp r).status = status

instance : PreservesStatus .noContent Unit where
  status_eq _ := rfl

instance (status : Std.Http.Status) : PreservesStatus status PlainText where
  status_eq _ := rfl

instance (priority := low) (status : Std.Http.Status) (α : Type) [HasSchema α] :
    PreservesStatus status α where
  status_eq _ := rfl

instance (priority := high) instLawfulHttpResponseCodecExcept (status : Std.Http.Status)
    [hs : SuccessStatus status] (E α : Type)
    [ie : HasSchema E] [LawfulHasSchema E] [es : ErrorStatus E]
    [ia : HttpResponseCodec status α] [la : LawfulHttpResponseCodec status α]
    [ps : PreservesStatus status α] :
    LawfulHttpResponseCodec status (Except E α) where
  decode_encode
    | .ok a => by
      simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp, ps.status_eq,
        hs.isSuccess, la.decode_encode, Except.map]
    | .error e => by
      simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp, es.status_nonSuccess,
        LawfulHasSchema.decodeJson_encodeJson, bind, Except.bind, pure, Except.pure]

/-- Response codec attaching a typed header `name` on top of an inner `HttpResponseCodec`. -/
instance instHttpResponseCodecWithHeader (status : Std.Http.Status)
    (name : String) (α : Type) [ia : HasAtom α] (resp : Type)
    [ir : HttpResponseCodec status resp] :
    HttpResponseCodec status (WithHeader name α resp) where
  encodeResp w :=
    let inner := ir.encodeResp w.body
    { inner with
      headers := (normalizeHeaderName name, HasAtom.encodeText w.headerVal) :: inner.headers }
  decodeResp resp :=
    match extractHeader resp.headers name with
    | none => .error (.missingField name)
    | some (raw, remaining) => do
      let hv ← HasAtom.decodeText raw
      let inner ← ir.decodeResp { resp with headers := remaining }
      pure ⟨hv, inner⟩
  describe := .withHeader (normalizeHeaderName name) ia.scalar ir.describe

/-- Wrapper attaching a typed `Set-Cookie` header to an inner response `resp`. -/
structure WithSetCookie (name : String) (α : Type) [HasAtom α]
    (attrs : CookieAttrs := {}) (resp : Type) where
  /-- Typed cookie value (percent-encoded on the wire). -/
  cookieVal : α
  /-- Underlying response payload. -/
  body : resp
  deriving DecidableEq, BEq, Repr

/-- Proof witness that a cookie name satisfies `validCookieName`. -/
class ValidCookieName (name : String) : Prop where
  /-- `validCookieName name` evaluates to `true`. -/
  valid : validCookieName name = true

instance (name : String) [Decidable (validCookieName name = true)] :
    Decidable (ValidCookieName name) :=
  if h : validCookieName name = true then isTrue ⟨h⟩ else isFalse (fun ⟨hv⟩ ↦ h hv)

/-- Response codec attaching a typed `Set-Cookie` header `name` on top of an inner codec. -/
instance instHttpResponseCodecWithSetCookie (status : Std.Http.Status)
    (name : String) (α : Type) [ia : HasAtom α] (attrs : CookieAttrs) (resp : Type)
    [ir : HttpResponseCodec status resp] :
    HttpResponseCodec status (WithSetCookie name α attrs resp) where
  encodeResp w :=
    let inner := ir.encodeResp w.body
    let sc : SetCookie := { name := name, value := HasAtom.encodeText w.cookieVal, attrs := attrs }
    { inner with headers := ("set-cookie", sc.encodeHeader) :: inner.headers }
  decodeResp resp :=
    match extractMatchingSetCookie resp.headers name with
    | none => .error (.missingField s!"set-cookie:{name}")
    | some (scVal, remaining) => do
      let cv ← HasAtom.decodeText (α := α) scVal
      let inner ← ir.decodeResp { resp with headers := remaining }
      pure ⟨cv, inner⟩
  describe := .withSetCookie name ia.scalar ir.describe

instance instLawfulHttpResponseCodecWithSetCookie (status : Std.Http.Status)
    (name : String) [hn : ValidCookieName name]
    (α : Type) [ia : HasAtom α] [LawfulHasAtom α] (attrs : CookieAttrs) (resp : Type)
    [ir : HttpResponseCodec status resp] [lr : LawfulHttpResponseCodec status resp] :
    LawfulHttpResponseCodec status (WithSetCookie name α attrs resp) where
  decode_encode w := by
    simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp,
      extractMatchingSetCookie_cons_self
        (sc := { name := name, value := HasAtom.encodeText w.cookieVal, attrs := attrs }) hn.valid,
      LawfulHasAtom.decodeText_encodeText, lr.decode_encode, bind, Except.bind, pure, Except.pure]

instance instPreservesStatusWithSetCookie (status : Std.Http.Status)
    (name : String) (α : Type) [HasAtom α] (attrs : CookieAttrs) (resp : Type)
    [ir : HttpResponseCodec status resp] [ps : PreservesStatus status resp] :
    PreservesStatus status (WithSetCookie name α attrs resp) where
  status_eq w := ps.status_eq w.body

instance instLawfulHttpResponseCodecWithHeader (status : Std.Http.Status)
    (name : String) (α : Type) [ia : HasAtom α] [LawfulHasAtom α] (resp : Type)
    [ir : HttpResponseCodec status resp] [lr : LawfulHttpResponseCodec status resp] :
    LawfulHttpResponseCodec status (WithHeader name α resp) where
  decode_encode w := by
    simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp,
      LawfulHasAtom.decodeText_encodeText, lr.decode_encode, bind, Except.bind, pure, Except.pure]

instance instPreservesStatusWithHeader (status : Std.Http.Status)
    (name : String) (α : Type) [HasAtom α] (resp : Type)
    [ir : HttpResponseCodec status resp] [ps : PreservesStatus status resp] :
    PreservesStatus status (WithHeader name α resp) where
  status_eq w := ps.status_eq w.body

/-! ## Response refinement and unified status/dependent response specs -/

/-- Refine an `HttpResponseCodec status α` by a decidable predicate `P : α → Prop`, keeping the
static wire `ResponseSchema` unchanged and validating `P` on decode. -/
@[instance_reducible] def HttpResponseCodec.refine {status : Std.Http.Status} {α : Type}
    (base : HttpResponseCodec status α) (P : α → Prop) [DecidablePred P] :
    HttpResponseCodec status { x : α // P x } where
  encodeResp x := base.encodeResp x.val
  decodeResp resp := do
    let a ← base.decodeResp resp
    if h : P a then pure ⟨a, h⟩
    else .error (.parseError "refinement" "predicate not satisfied")
  describe := base.describe

/-- Lawfulness of `HttpResponseCodec.refine`. -/
theorem LawfulHttpResponseCodec.refine {status : Std.Http.Status} {α : Type}
    (base : HttpResponseCodec status α) (hl : @LawfulHttpResponseCodec status α base)
    (P : α → Prop) [DecidablePred P] :
    @LawfulHttpResponseCodec status { x : α // P x } (base.refine P) :=
  @LawfulHttpResponseCodec.mk status { x : α // P x } (base.refine P) fun x ↦ by
    simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp,
      hl.decode_encode, x.property, bind, Except.bind, pure, Except.pure]

instance instLawfulHttpResponseCodecRefine {status : Std.Http.Status} {α : Type}
    (base : HttpResponseCodec status α) [hl : @LawfulHttpResponseCodec status α base]
    (P : α → Prop) [DecidablePred P] :
    @LawfulHttpResponseCodec status { x : α // P x } (base.refine P) :=
  LawfulHttpResponseCodec.refine base hl P

/-- Tags a static or state-dependent response specification with a non-default HTTP status code. -/
structure StatusSpec (status : Std.Http.Status) (Spec : Type 1) : Type 1 where
  /-- Wrapped response type or state-indexed response family. -/
  spec : Spec

/-- Attach an explicit HTTP `status` to a static or state-dependent response specification. -/
abbrev WithStatus (st : Std.Http.Status) {Spec : Type 1} (spec : Spec) : StatusSpec st Spec :=
  ⟨spec⟩

/-- `201 Created` status wrapper for static or state-dependent response specifications. -/
abbrev Created {Spec : Type 1} (spec : Spec) : StatusSpec .created Spec := ⟨spec⟩

/-- `202 Accepted` status wrapper for static or state-dependent response specifications. -/
abbrev Accepted {Spec : Type 1} (spec : Spec) : StatusSpec .accepted Spec := ⟨spec⟩

/-- `204 No Content` status wrapper (defaults to `Unit`). -/
abbrev NoContent (α : Type := Unit) : StatusSpec .noContent Type := ⟨α⟩

/-- Response type family separating state/parameter-independent responses (`.const`) from
`(state, params)`-dependent responses (`.dep`). -/
inductive RespFamily (S P : Type) : Type 1 where
  /-- Response type independent of state `s : S` and request parameters `p : P`. -/
  | const (α : Type)
  /-- Response type depending on state `s : S` and/or request parameters `p : P`. -/
  | dep (F : S → P → Type)

namespace RespFamily

/-- Evaluate a `RespFamily` at input state `s` and decoded request parameters `p`. -/
@[reducible] def eval {S P : Type} : RespFamily S P → S → P → Type
  | .const α, _, _ => α
  | .dep F, s, p => F s p

/-- Pull a `RespFamily` back along a parameter projection `proj : P' → P`. -/
@[reducible] def comapParams {S P P' : Type} (proj : P' → P) :
    RespFamily S P → RespFamily S P'
  | .const α => .const α
  | .dep F => .dep fun s p' ↦ F s (proj p')

/-- Wire response codec bundle indexed by `RespFamily`: `.const` holds a single codec with
no state or parameter arguments. -/
@[reducible] def Codec {S P : Type} (status : Std.Http.Status) : RespFamily S P → Type
  | .const α => HttpResponseCodec status α
  | .dep F => ∀ (s : S) (p : P), HttpResponseCodec status (F s p)

/-- Project the codec for a specific `(state, params)` pair. -/
@[reducible] def Codec.at {S P : Type} {status : Std.Http.Status} :
    {rf : RespFamily S P} → rf.Codec status → (s : S) → (p : P) →
      HttpResponseCodec status (rf.eval s p)
  | .const _, c, _, _ => c
  | .dep _, c, s, p => c s p

/-- Pull a `Codec` bundle back along a parameter projection `proj : P' → P`. -/
@[reducible] def Codec.comapParams {S P P' : Type} {status : Std.Http.Status}
    (proj : P' → P) : {rf : RespFamily S P} → rf.Codec status → (rf.comapParams proj).Codec status
  | .const _, c => c
  | .dep _, c => fun s p' ↦ c s (proj p')

/-- Decode a response directly from a `.const R` codec without state or parameter values. -/
def Codec.decodeConst {S P R : Type} {status : Std.Http.Status} :
    {rf : RespFamily S P} → rf.Codec status → rf = .const R →
      HttpResponse HttpBody → Except DecodeError R
  | .const _, c, h, resp => (RespFamily.const.inj h ▸ c).decodeResp resp
  | .dep _, _, h, _ => nomatch h

/-- Round-trip lawfulness for a `RespFamily.Codec` bundle. -/
@[reducible] def Codec.Lawful {S P : Type} {status : Std.Http.Status} :
    {rf : RespFamily S P} → rf.Codec status → Prop
  | .const _, c => @LawfulHttpResponseCodec status _ c
  | .dep _, c => ∀ s p, @LawfulHttpResponseCodec status _ (c s p)

/-- Project lawfulness for a specific `(state, params)` pair. -/
theorem Codec.Lawful.at {S P : Type} {status : Std.Http.Status}
    {rf : RespFamily S P} {c : rf.Codec status} (hl : c.Lawful) (s : S) (p : P) :
    @LawfulHttpResponseCodec status (rf.eval s p) (c.at s p) := by
  cases rf with
  | const _ => exact hl
  | dep _ => exact hl s p

/-- Pulling a lawful `Codec` bundle back along `proj` preserves lawfulness. -/
theorem Codec.Lawful.comapParams {S P P' : Type} {status : Std.Http.Status}
    (proj : P' → P) {rf : RespFamily S P} {c : rf.Codec status} (hl : c.Lawful) :
    (c.comapParams proj).Lawful := by
  cases rf with
  | const _ => exact hl
  | dep _ => exact fun s p' ↦ hl s (proj p')

/-- Decoding an encoded `.const R` response recovers `r` without state or parameter values. -/
theorem Codec.decodeConst_encodeResp {S P R : Type} {status : Std.Http.Status}
    {rf : RespFamily S P} {c : rf.Codec status} (hl : c.Lawful)
    (h : rf = .const R) (s : S) (p : P) (r : R) :
    c.decodeConst h ((c.at s p).encodeResp (cast (congrArg (fun f ↦ f.eval s p) h.symm) r)) =
      .ok r := by
  cases rf with
  | const _ => cases h; exact hl.decode_encode r
  | dep _ => cases h

/-- Typeclass wrapper for `RespFamily.Codec.Lawful`. -/
class LawfulRespCodec {S P : Type} {status : Std.Http.Status}
    {rf : RespFamily S P} (c : rf.Codec status) : Prop where
  /-- Every codec in the bundle satisfies `LawfulHttpResponseCodec`. -/
  lawful : c.Lawful

instance {S P α : Type} {status : Std.Http.Status} (c : HttpResponseCodec status α)
    [hl : @LawfulHttpResponseCodec status α c] :
    LawfulRespCodec (S := S) (P := P) (rf := .const α) c where
  lawful := hl

instance {S P : Type} {status : Std.Http.Status} {F : S → P → Type}
    (c : ∀ s p, HttpResponseCodec status (F s p))
    [hl : ∀ s p, @LawfulHttpResponseCodec status (F s p) (c s p)] :
    LawfulRespCodec (rf := .dep F) c where
  lawful := hl

end RespFamily

/-- Uniform resolution from a verb's response argument (static `α`, dependent `S → Type`, or
`StatusSpec`-wrapped variant) to its `RespFamily`, static `ResponseSchema`, and codec bundle. -/
class EndpointResp (S : Type) {Spec : Type 1} (spec : Spec)
    (status : outParam Std.Http.Status) where
  /-- Response family separating static `.const` from state-dependent `.dep`. -/
  respFamily : RespFamily S PUnit
  /-- Static wire schema descriptor for introspection. -/
  respSchema : ResponseSchema
  /-- HTTP response codec bundle matching `respFamily`. -/
  codec : respFamily.Codec status

attribute [reducible] EndpointResp.respFamily

/-- Response type indexed by input state `s : S`. -/
abbrev EndpointResp.Resp {S : Type} {Spec : Type 1} (spec : Spec) {status : Std.Http.Status}
    [r : EndpointResp S spec status] (s : S) : Type :=
  r.respFamily.eval s PUnit.unit

/-- Lawfulness witness for every codec produced by an `EndpointResp`. -/
class LawfulEndpointResp (S : Type) {Spec : Type 1} (spec : Spec) {status : Std.Http.Status}
    [r : EndpointResp S spec status] : Prop where
  /-- The underlying `RespFamily.Codec` bundle is lawful. -/
  lawful : r.codec.Lawful

/-- Static `200 OK` response specification `α`. -/
@[reducible] instance instEndpointRespStatic (S : Type) (α : Type) [c : HttpResponseCodec .ok α] :
    EndpointResp S α .ok where
  respFamily := .const α
  respSchema := c.describe
  codec := c

instance instLawfulEndpointRespStatic (S : Type) (α : Type) [HttpResponseCodec .ok α]
    [l : LawfulHttpResponseCodec .ok α] : LawfulEndpointResp S α where
  lawful := l

/-- State-dependent `200 OK` response specification `F : S → Type`. -/
@[reducible] instance instEndpointRespDep (S : Type) [Inhabited S] (F : S → Type)
    [c : ∀ s, HttpResponseCodec .ok (F s)] : EndpointResp S F .ok where
  respFamily := .dep fun s _ ↦ F s
  respSchema := (c default).describe
  codec := fun s _ ↦ c s

instance instLawfulEndpointRespDep (S : Type) [Inhabited S] (F : S → Type)
    [∀ s, HttpResponseCodec .ok (F s)] [l : ∀ s, LawfulHttpResponseCodec .ok (F s)] :
    LawfulEndpointResp S F where
  lawful := fun s _ ↦ l s

/-- Static response specification wrapped in `StatusSpec st α`. -/
@[reducible] instance instEndpointRespStatusStatic (S : Type) (st : Std.Http.Status) (α : Type)
    [c : HttpResponseCodec st α] : EndpointResp S (@StatusSpec.mk st Type α) st where
  respFamily := .const α
  respSchema := c.describe
  codec := c

instance instLawfulEndpointRespStatusStatic (S : Type) (st : Std.Http.Status) (α : Type)
    [HttpResponseCodec st α] [l : LawfulHttpResponseCodec st α] :
    LawfulEndpointResp S (@StatusSpec.mk st Type α) where
  lawful := l

/-- State-dependent response specification wrapped in `StatusSpec st F`. -/
@[reducible] instance instEndpointRespStatusDep (S : Type) [Inhabited S] (st : Std.Http.Status)
    (F : S → Type) [c : ∀ s, HttpResponseCodec st (F s)] :
    EndpointResp S (@StatusSpec.mk st (S → Type) F) st where
  respFamily := .dep fun s _ ↦ F s
  respSchema := (c default).describe
  codec := fun s _ ↦ c s

instance instLawfulEndpointRespStatusDep (S : Type) [Inhabited S] (st : Std.Http.Status)
    (F : S → Type) [∀ s, HttpResponseCodec st (F s)]
    [l : ∀ s, LawfulHttpResponseCodec st (F s)] :
    LawfulEndpointResp S (@StatusSpec.mk st (S → Type) F) where
  lawful := fun s _ ↦ l s

end PolyFunServer.Api
