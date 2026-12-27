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
* `Except E α` at any `SuccessStatus` with `[HttpErrorCodec E]` and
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

/-- Wrapper attaching a typed HTTP header `name` of type `α` to an inner response `resp`. -/
structure WithHeader (name : String) (α : Type) [HasAtom α] (resp : Type) where
  /-- Typed header value. -/
  headerVal : α
  /-- Underlying response payload. -/
  body : resp
  deriving Repr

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
        let normCt := asciiToLower ct
        if normCt == "text/plain; charset=utf-8" || normCt == "text/plain" then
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
    have hct : (asciiToLower "text/plain; charset=utf-8" == "text/plain; charset=utf-8" ||
        asciiToLower "text/plain; charset=utf-8" == "text/plain") = true := by decide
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
    (E α : Type)
    [ie : HttpErrorCodec E] [ia : HttpResponseCodec status α] :
    HttpResponseCodec status (Except E α) where
  encodeResp
    | .ok a => ia.encodeResp a
    | .error e => ⟨ie.toStatus e, [], .json (HasSchema.encodeJson e)⟩
  decodeResp resp :=
    if isSuccessStatus resp.status then
      (ia.decodeResp resp).map .ok
    else
      match resp.body with
      | .json j => do
        let e ← HasSchema.decodeJson (α := E) j
        if statusCodeEq resp.status (ie.toStatus e) then
          pure (.error e)
        else
          .error (.parseError s!"status {(ie.toStatus e).toCode}" s!"{resp.status.toCode}")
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
    [ie : HttpErrorCodec E] [le : LawfulHttpErrorCodec E]
    [ia : HttpResponseCodec status α] [la : LawfulHttpResponseCodec status α]
    [ps : PreservesStatus status α] :
    LawfulHttpResponseCodec status (Except E α) where
  decode_encode
    | .ok a => by
      simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp, ps.status_eq,
        hs.isSuccess, la.decode_encode, Except.map]
    | .error e => by
      simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp, le.status_nonSuccess,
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

end PolyFunServer.Api
