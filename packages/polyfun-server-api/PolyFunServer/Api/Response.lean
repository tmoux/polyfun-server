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
  /-- Response augmented with a typed `Set-Cookie` header. -/
  | withSetCookie (name : String) (atom : Scalar) (inner : ResponseSchema)
  /-- Negotiated response returning either JSON or plain text. -/
  | negotiated (jsonSchema : Schema)
  /-- Dynamic status/header/body response. -/
  | custom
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

/-- Wrapper attaching a typed `Set-Cookie` header to an inner response `resp`. -/
structure WithSetCookie (name : String) (α : Type) [HasAtom α]
    (attrs : CookieAttrs := {}) (resp : Type) where
  /-- Typed cookie value (percent-encoded on the wire). -/
  cookieVal : α
  /-- Underlying response payload. -/
  body : resp
  deriving Repr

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

/-- Dynamic response carrying arbitrary HTTP status, headers, and body. Does intentionally not
implement `PreservesStatus`, preventing accidental nesting inside `Except E CustomResponse`. -/
structure CustomResponse where
  /-- HTTP status code to emit. -/
  status : Std.Http.Status
  /-- Response headers. -/
  headers : List (String × String) := []
  /-- Response body payload. -/
  body : HttpBody := .empty
  deriving Repr

/-- Pass-through response codec for `CustomResponse` (mounted at `.ok` by convention). -/
instance instHttpResponseCodecCustomResponse : HttpResponseCodec .ok CustomResponse where
  encodeResp c := ⟨c.status, c.headers, c.body⟩
  decodeResp resp := .ok ⟨resp.status, resp.headers, resp.body⟩
  describe := .custom

instance instLawfulHttpResponseCodecCustomResponse :
    LawfulHttpResponseCodec .ok CustomResponse where
  decode_encode _ := rfl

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

/-! ## Wire representation erasure and refinement (`WireRep`) -/

/-- Relates a refined domain response type `Refined` (such as a dependent subtype
`{ x : α // P x }` or `Except E { x : α // P x }`) to its static wire type `Raw`,
allowing dependent endpoints to infer `RawResp`, `encodeResp`, and `decodeResp`
automatically.

Note: the low-priority `instWireRepId` fallback matches any type with `Raw = Refined`, so
forgetting a `[DecidablePred P]` instance on a subtype falls back to `Raw = { x // P x }`
and surfaces a missing `HttpResponseCodec` error for the subtype. -/
class WireRep (Refined : Type) (Raw : outParam Type) where
  /-- Erase a refined value to its static wire type. -/
  toRaw : Refined → Raw
  /-- Validate and reconstruct a refined value from a decoded wire value. -/
  ofRaw : Raw → Except DecodeError Refined

/-- Lawfulness witness that `ofRaw ∘ toRaw = .ok`. -/
class LawfulWireRep (Refined : Type) {Raw : Type} [inst : WireRep Refined Raw] : Prop where
  /-- Reconstructing an erased value always recovers the original refined value. -/
  ofRaw_toRaw : ∀ r : Refined, inst.ofRaw (inst.toRaw r) = .ok r

attribute [simp] LawfulWireRep.ofRaw_toRaw

/-- Low-priority identity wire representation for unrefined response types. -/
instance (priority := low) instWireRepId (α : Type) : WireRep α α where
  toRaw a := a
  ofRaw a := .ok a

instance (priority := low) instLawfulWireRepId (α : Type) : LawfulWireRep α where
  ofRaw_toRaw _ := rfl

/-- Wire representation for any decidable subtype `{ x : α // P x }`, composing with
an inner `WireRep α Raw`. -/
instance instWireRepSubtype {α Raw : Type} (P : α → Prop) [DecidablePred P]
    [inner : WireRep α Raw] : WireRep { x : α // P x } Raw where
  toRaw x := inner.toRaw x.val
  ofRaw raw := do
    let a ← inner.ofRaw raw
    if h : P a then
      pure ⟨a, h⟩
    else
      .error (.parseError "refinement" "predicate not satisfied")

instance instLawfulWireRepSubtype {α Raw : Type} (P : α → Prop) [DecidablePred P]
    [inner : WireRep α Raw] [LawfulWireRep α] : LawfulWireRep { x : α // P x } where
  ofRaw_toRaw x := by
    simp [WireRep.toRaw, WireRep.ofRaw, x.property, bind, Except.bind, pure, Except.pure]

/-- Wire representation lifting a refined payload through `Option ·`. -/
instance instWireRepOption {Refined Raw : Type} [inner : WireRep Refined Raw] :
    WireRep (Option Refined) (Option Raw) where
  toRaw o := o.map inner.toRaw
  ofRaw
    | none => .ok none
    | some raw => (inner.ofRaw raw).map some

instance instLawfulWireRepOption {Refined Raw : Type} [inner : WireRep Refined Raw]
    [LawfulWireRep Refined] : LawfulWireRep (Option Refined) where
  ofRaw_toRaw
    | none => rfl
    | some r => by simp [WireRep.toRaw, WireRep.ofRaw, Except.map]

/-- Wire representation lifting a refined element type through `List ·`. -/
instance instWireRepList {Refined Raw : Type} [inner : WireRep Refined Raw] :
    WireRep (List Refined) (List Raw) where
  toRaw xs := xs.map inner.toRaw
  ofRaw xs := xs.mapM inner.ofRaw

instance instLawfulWireRepList {Refined Raw : Type} [inner : WireRep Refined Raw]
    [LawfulWireRep Refined] : LawfulWireRep (List Refined) where
  ofRaw_toRaw xs := by
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [WireRep.toRaw, WireRep.ofRaw, List.map_cons, List.mapM_cons] at ih ⊢
      simp [ih, bind, Except.bind, pure, Except.pure]

/-- Wire representation lifting a refined success payload through `Except E ·`. -/
instance instWireRepExcept {E Refined Raw : Type}
    [inner : WireRep Refined Raw] : WireRep (Except E Refined) (Except E Raw) where
  toRaw
    | .error e => .error e
    | .ok r => .ok (inner.toRaw r)
  ofRaw
    | .error e => .ok (.error e)
    | .ok raw => (inner.ofRaw raw).map .ok

instance instLawfulWireRepExcept {E Refined Raw : Type}
    [inner : WireRep Refined Raw] [LawfulWireRep Refined] :
    LawfulWireRep (Except E Refined) where
  ofRaw_toRaw
    | .error _ => rfl
    | .ok r => by simp [WireRep.toRaw, WireRep.ofRaw, Except.map]

/-- Wire representation lifting a refined body through `WithHeader name α ·`. -/
instance instWireRepWithHeader {name : String} {α Refined Raw : Type}
    [HasAtom α] [inner : WireRep Refined Raw] :
    WireRep (WithHeader name α Refined) (WithHeader name α Raw) where
  toRaw w := ⟨w.headerVal, inner.toRaw w.body⟩
  ofRaw w := (inner.ofRaw w.body).map (WithHeader.mk w.headerVal)

instance instLawfulWireRepWithHeader {name : String} {α Refined Raw : Type}
    [HasAtom α] [inner : WireRep Refined Raw] [LawfulWireRep Refined] :
    LawfulWireRep (WithHeader name α Refined) where
  ofRaw_toRaw w := by
    simp [WireRep.toRaw, WireRep.ofRaw, Except.map]

/-- Wire representation lifting a refined body through `WithSetCookie name α attrs ·`. -/
instance instWireRepWithSetCookie {name : String} {α Refined Raw : Type}
    [HasAtom α] {attrs : CookieAttrs} [inner : WireRep Refined Raw] :
    WireRep (WithSetCookie name α attrs Refined) (WithSetCookie name α attrs Raw) where
  toRaw w := ⟨w.cookieVal, inner.toRaw w.body⟩
  ofRaw w := (inner.ofRaw w.body).map (WithSetCookie.mk w.cookieVal)

instance instLawfulWireRepWithSetCookie {name : String} {α Refined Raw : Type}
    [HasAtom α] {attrs : CookieAttrs} [inner : WireRep Refined Raw] [LawfulWireRep Refined] :
    LawfulWireRep (WithSetCookie name α attrs Refined) where
  ofRaw_toRaw w := by
    simp [WireRep.toRaw, WireRep.ofRaw, Except.map]

end PolyFunServer.Api
