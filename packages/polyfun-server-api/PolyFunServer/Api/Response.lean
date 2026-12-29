module

public import PolyFunServer.Api.Error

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
  /-- Response augmented with a typed header and optional scalar constraints. -/
  | withHeader (name : String) (atom : Scalar) (inner : ResponseSchema)
      (constraints : ScalarConstraints := {})
  /-- Response augmented with a typed `Set-Cookie` header and optional scalar constraints. -/
  | withSetCookie (name : String) (atom : Scalar) (inner : ResponseSchema)
      (constraints : ScalarConstraints := {})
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
instance : ToString PlainText := ⟨PlainText.text⟩
instance : Inhabited PlainText := ⟨⟨""⟩⟩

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
  describe := .withHeader (normalizeHeaderName name) ia.scalar ir.describe ia.constraints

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

/-! ## Response refinement and `Type 0` status tags -/

/-- Type-directed target for `Endpoint.refine`, allowing refinement directly inside `Except E Ok`,
`WithHeader`, and leaf response types without wrapping domain error values. -/
class RefineTarget (R : Type) (Payload : outParam Type) where
  /-- Refined response type carrying predicate `Q` over `Payload`. -/
  Refined : (Payload → Prop) → Type
  /-- Forget the refinement witness back to the wire response type `R`. -/
  toRaw : ∀ {Q : Payload → Prop}, Refined Q → R
  /-- Validate `Q` on a decoded wire response value `R`. -/
  ofRaw : ∀ (Q : Payload → Prop) [DecidablePred Q], R → Except DecodeError (Refined Q)
  /-- `ofRaw` always recovers any encoded `Refined Q` value. -/
  ofRaw_toRaw : ∀ (Q : Payload → Prop) [DecidablePred Q] (x : Refined Q),
    ofRaw Q (toRaw x) = .ok x

@[reducible] instance (priority := high) instRefineTargetExcept
    (E Ok Payload : Type) [rt : RefineTarget Ok Payload] :
    RefineTarget (Except E Ok) Payload where
  Refined Q := Except E (rt.Refined Q)
  toRaw | .ok x => .ok (rt.toRaw x) | .error e => .error e
  ofRaw Q _
    | .error e => .ok (.error e)
    | .ok a => (rt.ofRaw Q a).map .ok
  ofRaw_toRaw Q _ x := by cases x with | error _ => rfl | ok v => simp [rt.ofRaw_toRaw, Except.map]

@[reducible] instance (priority := high) instRefineTargetWithHeader
    (name : String) (α : Type) [HasAtom α] (R Payload : Type) [rt : RefineTarget R Payload] :
    RefineTarget (WithHeader name α R) Payload where
  Refined Q := WithHeader name α (rt.Refined Q)
  toRaw w := ⟨w.headerVal, rt.toRaw w.body⟩
  ofRaw Q _ w := (rt.ofRaw Q w.body).map (WithHeader.mk w.headerVal)
  ofRaw_toRaw Q _ w := by simp [rt.ofRaw_toRaw, Except.map]

@[reducible] instance (priority := low) instRefineTargetId (R : Type) : RefineTarget R R where
  Refined Q := { x : R // Q x }
  toRaw x := x.val
  ofRaw Q _ a :=
    if h : Q a then .ok ⟨a, h⟩
    else .error (.parseError "refinement" "predicate not satisfied")
  ofRaw_toRaw Q _ x := by simp [x.property]

/-- Refine an `HttpResponseCodec status R` through its `RefineTarget`, keeping the static wire
`ResponseSchema` unchanged and validating `Q` on decode. -/
@[instance_reducible] def HttpResponseCodec.refineTarget {status : Std.Http.Status}
    {R Payload : Type} [rt : RefineTarget R Payload] (base : HttpResponseCodec status R)
    (Q : Payload → Prop) [DecidablePred Q] :
    HttpResponseCodec status (rt.Refined Q) where
  encodeResp x := base.encodeResp (rt.toRaw x)
  decodeResp resp := do
    let r ← base.decodeResp resp
    rt.ofRaw Q r
  describe := base.describe

/-- Lawfulness of `HttpResponseCodec.refineTarget`. -/
theorem LawfulHttpResponseCodec.refineTarget {status : Std.Http.Status} {R Payload : Type}
    [rt : RefineTarget R Payload] (base : HttpResponseCodec status R)
    (hl : @LawfulHttpResponseCodec status R base)
    (Q : Payload → Prop) [DecidablePred Q] :
    @LawfulHttpResponseCodec status (rt.Refined Q) (base.refineTarget Q) :=
  @LawfulHttpResponseCodec.mk status (rt.Refined Q) (base.refineTarget Q) fun x ↦ by
    simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp,
      hl.decode_encode, rt.ofRaw_toRaw, bind, Except.bind]

instance instLawfulHttpResponseCodecRefineTarget {status : Std.Http.Status} {R Payload : Type}
    [rt : RefineTarget R Payload] (base : HttpResponseCodec status R)
    [hl : @LawfulHttpResponseCodec status R base]
    (Q : Payload → Prop) [DecidablePred Q] :
    @LawfulHttpResponseCodec status (rt.Refined Q) (base.refineTarget Q) :=
  LawfulHttpResponseCodec.refineTarget base hl Q

/-- Tags a response type `α` with an explicit HTTP status code in `Type 0`. -/
structure StatusTag (status : Std.Http.Status) (α : Type) : Type where
  /-- Underlying response payload type witness. -/
  val : α
  deriving DecidableEq, BEq, Repr

/-- Attach an explicit HTTP `status` to a response type `α`. -/
abbrev WithStatus (st : Std.Http.Status) (α : Type) : Type := StatusTag st α

/-- `201 Created` status tag for a response type `α`. -/
abbrev Created (α : Type) : Type := StatusTag .created α

/-- `202 Accepted` status tag for a response type `α`. -/
abbrev Accepted (α : Type) : Type := StatusTag .accepted α

/-- `204 No Content` status tag (defaults to `Unit`). -/
abbrev NoContent (α : Type := Unit) : Type := StatusTag .noContent α

/-- Peels a `StatusTag` off a static response type (including inside `Except` and `WithHeader`)
so handlers return the unwrapped type while encoding at the tagged HTTP status. -/
class UnwrapStatus (T : Type) (status : outParam Std.Http.Status) (Out : outParam Type) : Prop

instance (priority := high) instUnwrapStatusTag (st : Std.Http.Status) (α : Type) :
    UnwrapStatus (StatusTag st α) st α := ⟨⟩

@[nolint unusedArguments]
instance (priority := high) instUnwrapStatusExcept (E T : Type) (st : Std.Http.Status)
    (Out : Type) [UnwrapStatus T st Out] : UnwrapStatus (Except E T) st (Except E Out) := ⟨⟩

@[nolint unusedArguments]
instance (priority := high) instUnwrapStatusWithHeader (name : String) (β : Type) [HasAtom β]
    (T : Type) (st : Std.Http.Status) (Out : Type) [UnwrapStatus T st Out] :
    UnwrapStatus (WithHeader name β T) st (WithHeader name β Out) := ⟨⟩

instance (priority := low) instUnwrapStatusDefault (T : Type) : UnwrapStatus T .ok T := ⟨⟩

/-- State-indexed counterpart to `UnwrapStatus` for dependent response families `F : S → Type`. -/
class UnwrapStatusFamily (S : Type) (F : S → Type)
    (status : outParam Std.Http.Status) (Out : outParam (S → Type)) : Prop

instance (priority := high) instUnwrapStatusFamilyTag (S : Type) (st : Std.Http.Status)
    (G : S → Type) : UnwrapStatusFamily S (fun s ↦ StatusTag st (G s)) st G := ⟨⟩

@[nolint unusedArguments]
instance (priority := high) instUnwrapStatusFamilyExcept (S E : Type) (G : S → Type)
    (st : Std.Http.Status) (Out : S → Type) [UnwrapStatusFamily S G st Out] :
    UnwrapStatusFamily S (fun s ↦ Except E (G s)) st (fun s ↦ Except E (Out s)) := ⟨⟩

@[nolint unusedArguments]
instance (priority := high) instUnwrapStatusFamilyWithHeader (S : Type) (name : String)
    (β : Type) [HasAtom β] (G : S → Type) (st : Std.Http.Status) (Out : S → Type)
    [UnwrapStatusFamily S G st Out] :
    UnwrapStatusFamily S (fun s ↦ WithHeader name β (G s)) st
      (fun s ↦ WithHeader name β (Out s)) := ⟨⟩

instance (priority := low) instUnwrapStatusFamilyDefault (S : Type) (F : S → Type) :
    UnwrapStatusFamily S F .ok F := ⟨⟩

/-- Value-independent static `ResponseSchema` descriptor for a response type `resp` at `status`. -/
class HasResponseSchema (status : Std.Http.Status) (resp : Type) where
  /-- Static wire schema descriptor. -/
  responseSchema : ResponseSchema

instance (priority := high) : HasResponseSchema .noContent Unit := ⟨.empty⟩
instance (priority := high) (st : Std.Http.Status) : HasResponseSchema st PlainText :=
  ⟨.plainText⟩

@[nolint unusedArguments]
instance (priority := high) (st : Std.Http.Status) (E α : Type)
    [ie : HasSchema E] [ErrorStatus E] [ia : HasResponseSchema st α] :
    HasResponseSchema st (Except E α) :=
  ⟨.fallible ie.schema ia.responseSchema⟩

instance (priority := high) (st : Std.Http.Status) (name : String) (α : Type) [ia : HasAtom α]
    (resp : Type) [ir : HasResponseSchema st resp] :
    HasResponseSchema st (WithHeader name α resp) :=
  ⟨.withHeader (normalizeHeaderName name) ia.scalar ir.responseSchema ia.constraints⟩

instance (priority := default) (st : Std.Http.Status) (α : Type) [ia : HasSchema α] :
    HasResponseSchema st α :=
  ⟨.json ia.schema⟩

instance (priority := low) (st : Std.Http.Status) (α : Type) (P : α → Prop)
    [ia : HasResponseSchema st α] : HasResponseSchema st { x : α // P x } :=
  ⟨ia.responseSchema⟩

/-- Value-independent `ResponseSchema` descriptor for a dependent family `F : S → Type`,
requiring no `[Inhabited S]`. -/
class HasResponseSchemaFamily (S : Type) (status : Std.Http.Status) (F : S → Type) where
  /-- Static wire schema descriptor. -/
  responseSchema : ResponseSchema

@[nolint unusedArguments]
instance (priority := high) (S E : Type) (st : Std.Http.Status) (G : S → Type)
    [ie : HasSchema E] [ErrorStatus E] [ig : HasResponseSchemaFamily S st G] :
    HasResponseSchemaFamily S st (fun s ↦ Except E (G s)) :=
  ⟨.fallible ie.schema ig.responseSchema⟩

instance (priority := high) (S : Type) (st : Std.Http.Status) (name : String) (α : Type)
    [ia : HasAtom α] (G : S → Type) [ig : HasResponseSchemaFamily S st G] :
    HasResponseSchemaFamily S st (fun s ↦ WithHeader name α (G s)) :=
  ⟨.withHeader (normalizeHeaderName name) ia.scalar ig.responseSchema ia.constraints⟩

/-- Wrap a `.json` `ResponseSchema` while leaving non-JSON schemas unchanged. -/
def ResponseSchema.mapJson (f : Schema → Schema) : ResponseSchema → ResponseSchema
  | .json sch => .json (f sch)
  | other => other

instance (priority := default + 2) (S : Type) (st : Std.Http.Status) (α : Type)
    [ia : HasResponseSchema st α] : HasResponseSchemaFamily S st (fun _ ↦ α) :=
  ⟨ia.responseSchema⟩

instance (priority := default + 1) (S : Type) (st : Std.Http.Status) (G : S → Type)
    (P : ∀ s, G s → Prop) [ig : HasResponseSchemaFamily S st G] :
    HasResponseSchemaFamily S st (fun s ↦ { x : G s // P s x }) :=
  ⟨ig.responseSchema⟩

instance (priority := default + 1) (S : Type) (st : Std.Http.Status) (G : S → Type)
    [ig : HasResponseSchemaFamily S st G] :
    HasResponseSchemaFamily S st (fun s ↦ List (G s)) :=
  ⟨ig.responseSchema.mapJson .array⟩

instance (priority := default + 1) (S : Type) (st : Std.Http.Status) (G : S → Type)
    [ig : HasResponseSchemaFamily S st G] :
    HasResponseSchemaFamily S st (fun s ↦ Array (G s)) :=
  ⟨ig.responseSchema.mapJson .array⟩

instance (priority := default + 1) (S : Type) (st : Std.Http.Status) (G : S → Type)
    [ig : HasResponseSchemaFamily S st G] :
    HasResponseSchemaFamily S st (fun s ↦ Option (G s)) :=
  ⟨ig.responseSchema.mapJson .option⟩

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
`StatusTag`-wrapped variants) to its `RespFamily`, static `ResponseSchema`, and codec bundle. -/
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

/-- Static response specification (unwrapping any `StatusTag` inside `Except`/`WithHeader`/etc.). -/
@[reducible, nolint unusedArguments] instance instEndpointRespStatic (S : Type) (α : Type)
    {st : Std.Http.Status} {Out : Type} [UnwrapStatus α st Out]
    [hs : HasResponseSchema st Out] [c : HttpResponseCodec st Out] :
    EndpointResp S α st where
  respFamily := .const Out
  respSchema := hs.responseSchema
  codec := c

instance instLawfulEndpointRespStatic (S : Type) (α : Type)
    {st : Std.Http.Status} {Out : Type} [UnwrapStatus α st Out]
    [HasResponseSchema st Out] [HttpResponseCodec st Out]
    [l : LawfulHttpResponseCodec st Out] : LawfulEndpointResp S α where
  lawful := l

/-- State-dependent response specification `F : S → Type` (no `[Inhabited S]` required). -/
@[reducible, nolint unusedArguments] instance instEndpointRespDep (S : Type) (F : S → Type)
    {st : Std.Http.Status} {Out : S → Type} [UnwrapStatusFamily S F st Out]
    [hs : HasResponseSchemaFamily S st Out] [c : ∀ s, HttpResponseCodec st (Out s)] :
    EndpointResp S F st where
  respFamily := .dep fun s _ ↦ Out s
  respSchema := hs.responseSchema
  codec := fun s _ ↦ c s

instance instLawfulEndpointRespDep (S : Type) (F : S → Type)
    {st : Std.Http.Status} {Out : S → Type} [UnwrapStatusFamily S F st Out]
    [HasResponseSchemaFamily S st Out] [∀ s, HttpResponseCodec st (Out s)]
    [l : ∀ s, LawfulHttpResponseCodec st (Out s)] : LawfulEndpointResp S F where
  lawful := fun s _ ↦ l s

end PolyFunServer.Api
