module

public import PolyFunServer.Auth.Http.Bearer
public import PolyFunServer.Http.App

/-!
# Flat, `RespFamily`-driven session clients and `ServiceClient`

Provides `SessionClientError`, `HttpClientError`, `toServiceWireHandler`, `SessionHandle`,
`Endpoint.callSession`/`callHandleRecover`, `FlatSessionClientT`, and `ServiceClient`.
-/

@[expose] public section

namespace PolyFunServer.Auth

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Http

/-- Default error type returned by pure-wire `ServiceClient` calls. -/
inductive SessionClientError : Type where
  /-- Protocol-level authentication or routing rejection (`401`/`403`/`404`/`405`/`409`). -/
  | auth (err : AuthError String RouteError)
  /-- Wire response failed to decode into the endpoint's expected typed response. -/
  | decode (status : Std.Http.Status) (err : DecodeError)
  deriving BEq, Repr

/-- Error type returned by `IO` `HttpClient`-backed `ServiceClient` calls. -/
inductive HttpClientError : Type where
  /-- Low-level TCP or HTTP/1.1 transport failure. -/
  | transport (err : TransportError)
  /-- Protocol-level authentication or routing error (`401`/`403`/`404`/`405`/`409`). -/
  | auth (err : AuthError String RouteError)
  /-- Server returned `429 Too Many Requests` with optional `retry-after`. -/
  | rateLimited (retryAfter : Option String)
  /-- Response payload failed typed decoding (or unexpected HTTP status). -/
  | decode (status : Std.Http.Status) (err : DecodeError)
  deriving Repr

/-- Lift an `HttpClient` to a wire handler surfacing transport failures and `429 Retry-After`. -/
@[simps]
def _root_.PolyFunServer.Http.HttpClient.toServiceWireHandler (c : HttpClient) :
    Handler (ExceptT HttpClientError IO) (HttpWire HttpBody) where
  toFun req := ExceptT.mk do
    match ← c.send req with
    | .error err => pure (.error (.transport err))
    | .ok resp =>
      if resp.status.toCode == 429 then
        pure (.error (.rateLimited (lookupHeader resp.headers "retry-after")))
      else pure (.ok resp)

/-- Client-side session handle indexing an opaque wire token by statically known state `state`. -/
structure SessionHandle {S : Type} (Tok : Type) (state : S) where
  /-- Current wire token (`none` before the first token-minting transition). -/
  token : Option Tok

instance {S Tok : Type} {s : S} [DecidableEq Tok] : DecidableEq (SessionHandle Tok s) :=
  fun a b ↦ decidable_of_iff (a.token = b.token) ⟨by cases a; cases b; simp, congrArg _⟩
instance {S Tok : Type} {s : S} [Repr Tok] : Repr (SessionHandle Tok s) := ⟨(reprPrec ·.token)⟩

/-- Create an unauthenticated initial handle carrying no token at state `s`. -/
def SessionHandle.init {S : Type} (Tok : Type) (s : S) : SessionHandle Tok s := ⟨none⟩

/-- Wrap an already-obtained wire token at state `s`. -/
def SessionHandle.ofToken {S Tok : Type} (s : S) (tok : Tok) : SessionHandle Tok s := ⟨some tok⟩

/-! ## Low-level endpoint invocation and rotated-token recovery -/

section LowLevel

variable {S_in S_out Tok err : Type} {m : Type → Type v} [Monad m]
variable (ep : Endpoint S_in S_out)
variable (onAuth : AuthError String RouteError → err)
variable (onDecode : Std.Http.Status → DecodeError → err)
variable (sessClient : Handler m
  (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))

/-- Invoke a stateful endpoint, retaining rotated tokens on decode failure and rejecting missing
successor tokens on `.consume`/`.spawn`. -/
def _root_.PolyFunServer.Api.Endpoint.callSession (tok? : Option Tok) (s : S_in)
    (p : RequestSpec.Params ep.parts) (pfx : List String := []) :
    m (Except err (ep.Resp s p) × Option Tok) := do
  match ← sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ with
  | .error authErr => pure (.error (onAuth authErr), tok?)
  | .ok ⟨bodyResp, newTok?⟩ =>
    if ep.transition.usage.mintsToken && newTok?.isNone then
      pure (.error (onAuth (.badToken "missing successor session token")), tok?)
    else
      let nextTok? := newTok?.or tok?
      match ep.decodeResponse s p bodyResp with
      | .ok typedResp => pure (.ok typedResp, nextTok?)
      | .error decErr => pure (.error (onDecode bodyResp.status decErr), nextTok?)

/-- Effectful response recovery law for `.borrow` endpoints under `Endpoint.callSession`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_map_ok [LawfulMonad m] [hl : ep.Lawful]
    (hmint : ep.transition.usage.mintsToken = false)
    (tok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (k : m (ep.Resp s p × Option Tok)) (pfx : List String := [])
    (hok : sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ =
      (fun x ↦ .ok ⟨ep.encodeResponse x.1, x.2⟩) <$> k) :
    ep.callSession onAuth onDecode sessClient tok? s p pfx =
      (fun x ↦ (.ok x.1, x.2.or tok?)) <$> k := by
  simp only [Endpoint.callSession, hok, hmint, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1; funext ⟨resp, newTok?⟩
  simp [Endpoint.decodeResponse, Endpoint.encodeResponse, (hl.respCodecLawful.at s p).decode_encode]

/-- Pure-step response recovery law for `Endpoint.callSession`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_ok [LawfulMonad m] [hl : ep.Lawful]
    (tok? newTok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (resp : ep.Resp s p) (pfx : List String := [])
    (hnew : ep.transition.usage.mintsToken = true → newTok?.isSome = true)
    (hok : sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ =
      pure (.ok ⟨ep.encodeResponse resp, newTok?⟩)) :
    ep.callSession onAuth onDecode sessClient tok? s p pfx = pure (.ok resp, newTok?.or tok?) := by
  cases newTok? with
  | none =>
    cases hm : ep.transition.usage.mintsToken
    · simp [Endpoint.callSession, hok, hm, Endpoint.decodeResponse, Endpoint.encodeResponse,
        (hl.respCodecLawful.at s p).decode_encode]
    · simp [hm] at hnew
  | some t =>
    simp [Endpoint.callSession, hok, Endpoint.decodeResponse, Endpoint.encodeResponse,
      (hl.respCodecLawful.at s p).decode_encode]

/-- Auth-error propagation law for `Endpoint.callSession`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_error [LawfulMonad m]
    (tok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (authErr : AuthError String RouteError) (pfx : List String := [])
    (herr : sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ = pure (.error authErr)) :
    ep.callSession onAuth onDecode sessClient tok? s p pfx =
      pure (.error (onAuth authErr), tok?) := by
  simp [Endpoint.callSession, herr]

/-- Invoke an endpoint on a `SessionHandle Tok s`, retaining rotated tokens on decode failure. -/
def _root_.PolyFunServer.Api.Endpoint.callHandleRecover
    {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) :
    m (Except (err × Option Tok)
      ((r : ep.Resp s p) × SessionHandle Tok (ep.transition.next s p r))) := do
  let (res, nextTok?) ← ep.callSession onAuth onDecode sessClient h.token s p pfx
  match res with
  | .error e => pure (.error (e, nextTok?))
  | .ok r => pure (.ok ⟨r, ⟨nextTok?⟩⟩)

/-- End-to-end `callHandleRecover` round-trip over `bearerServerMiddleware`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callHandleRecover_bearerServer_ok
    {S TokErr : Type} [LawfulMonad m] [ep.Lawful]
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) [tokCodec.Lawful]
    (hDistinct : normalizeHeaderName cfg.newTokenHeader ≠ normalizeHeaderName cfg.authErrorHeader)
    (srv : Handler m (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    {s : S_in} (h : SessionHandle Tok s) (newTok? : Option Tok)
    (p : RequestSpec.Params ep.parts) (resp : ep.Resp s p) (pfx : List String := [])
    (hNoAuth : lookupHeader (ep.encodeRequestWithPrefix pfx p).headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, h.token = some t → (tokCodec.toText t).toList.head? ≠ some ' ')
    (hTokSize : ∀ t, h.token = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false)
    (hNewTokSize : ∀ t, newTok? = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false)
    (hNoErr : lookupHeader (ep.encodeResponse resp).headers cfg.authErrorHeader = none)
    (hNoTok : lookupHeader (ep.encodeResponse resp).headers cfg.newTokenHeader = none)
    (hnew : ep.transition.usage.mintsToken = true → newTok?.isSome = true)
    (hok : srv ⟨h.token, ep.encodeRequestWithPrefix pfx p⟩ =
      pure (.ok ⟨ep.encodeResponse resp, newTok?⟩)) :
    ep.callHandleRecover onAuth onDecode
        ((bearerClientMiddleware cfg tokCodec).apply
          ((bearerServerMiddleware api cfg tokCodec).apply srv)) h p pfx =
      pure (.ok ⟨resp, ⟨newTok?.or h.token⟩⟩) := by
  have hcall := ep.callSession_ok onAuth onDecode
    ((bearerClientMiddleware cfg tokCodec).apply
      ((bearerServerMiddleware api cfg tokCodec).apply srv))
    h.token newTok? s p resp pfx hnew (by
    rw [← Middleware.apply_andThen]
    exact bearerClient_apply_bearerServer_ok api cfg tokCodec hDistinct srv
      ⟨h.token, ep.encodeRequestWithPrefix pfx p⟩ ⟨ep.encodeResponse resp, newTok?⟩
      hNoAuth hNoLeadSp hTokSize hNewTokSize hNoErr hNoTok hok)
  simp [Endpoint.callHandleRecover, hcall]

end LowLevel

/-! ## Flat `RespFamily`-driven `ServiceClient` -/

/-- Token input for a flat client call (`.borrow` takes `Tok`; minting calls take `Option Tok`). -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.ClientTokIn (Tok : Type) : TokenUsage → Type
  | .borrow => Tok | .consume | .spawn => Option Tok

/-- Flat return type (`.borrow` returns `R`; `.consume`/`.spawn` return `R × Tok`). -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.ClientResp (Tok R : Type) : TokenUsage → Type
  | .borrow => R | .consume | .spawn => R × Tok

/-- Normalize a `ClientTokIn` into an optional bearer token. -/
def tokInToOption {Tok : Type} : (u : TokenUsage) → Endpoint.ClientTokIn Tok u → Option Tok
  | .borrow, t => some t | .consume, t? | .spawn, t? => t?

/-- Finish a flat client call, requiring a successor token on minting transitions (`.borrow`
ignores `newTok?`). -/
def finishFlatClient {Tok err R : Type}
    (onAuth : AuthError String RouteError → err) (val : R) (newTok? : Option Tok) :
    (u : TokenUsage) → Except err (Endpoint.ClientResp Tok R u)
  | .borrow => .ok val
  | .consume | .spawn =>
    match newTok? with
    | some t => .ok (val, t)
    | none => .error (onAuth (.badToken "missing successor session token"))

/-- Execute one flat session request. On decode failure after `.consume`/`.spawn`, any rotated
successor token is discarded; use `Endpoint.callHandleRecover` when recovery is required. -/
def callFlatCore {A B Tok err R : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B) (dec : HttpResponse HttpBody → Except DecodeError R)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tokIn : Endpoint.ClientTokIn Tok ep.transition.usage)
    (p : RequestSpec.Params ep.parts) (pfx : List String) :
    m (Except err (Endpoint.ClientResp Tok R ep.transition.usage)) :=
  ExceptT.run do
    let acc? ← sessClient
      ⟨tokInToOption ep.transition.usage tokIn, ep.encodeRequestWithPrefix pfx p⟩
    let ⟨resp, newTok?⟩ ← ExceptT.mk (pure (acc?.mapError onAuth))
    let val ← ExceptT.mk (pure ((dec resp).mapError (onDecode resp.status)))
    ExceptT.mk (pure (finishFlatClient onAuth val newTok? ep.transition.usage))

/-- Flat session client type: `.const` omits context; `.dep F` takes unindexed `a : A` validated
on decode rather than sent on the wire. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.FlatSessionClientT
    (m : Type → Type v) (Tok err : Type) {S_in S_out A B : Type}
    (_ : StateOptic S_in S_out A B) (ep : Endpoint A B) : Type v :=
  match ep.respFamily with
  | .const R =>
    Endpoint.ClientTokIn Tok ep.transition.usage →
      Endpoint.ParamHandlerT (fun β ↦ m (Except err β)) ep.parts
        (fun _ ↦ Endpoint.ClientResp Tok R ep.transition.usage)
  | .dep F =>
    Endpoint.ClientTokIn Tok ep.transition.usage → (a : A) →
      Endpoint.ParamHandlerT (fun β ↦ m (Except err β)) ep.parts
        (fun p ↦ Endpoint.ClientResp Tok (F a p) ep.transition.usage)

/-- Derive a flat session client for a single endpoint without casts or dummy states. -/
def _root_.PolyFunServer.Api.Endpoint.toFlatSessionClient {S_in S_out A B Tok err : Type}
    {m : Type → Type v} [Monad m] (ep : Endpoint A B) (optic : StateOptic S_in S_out A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (pfx : List String := []) : Endpoint.FlatSessionClientT m Tok err optic ep :=
  match hrf : ep.respFamily with
  | .const _ => by
    simp only [Endpoint.FlatSessionClientT, hrf]
    exact fun tokIn ↦ Endpoint.mkParam (m := fun β ↦ m (Except err β)) fun p ↦
      callFlatCore ep (ep.decodeResponseConst hrf) onAuth onDecode sessClient tokIn p pfx
  | .dep _ => by
    simp only [Endpoint.FlatSessionClientT, hrf]
    exact fun tokIn a ↦ Endpoint.mkParam (m := fun β ↦ m (Except err β)) fun p ↦
      callFlatCore ep (by simpa [Endpoint.Resp, hrf] using ep.decodeResponse a p)
        onAuth onDecode sessClient tokIn p pfx

/-- Derive a flat session client tree over an `ApiSpec`. -/
def _root_.PolyFunServer.Api.ApiSpec.toFlatSessionClientAux {P Q Tok err : Type}
    {m : Type → Type v} [Monad m]
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    ∀ {S_in S_out : Type} (api : ApiSpec S_in S_out)
      (tr : ∀ {A B : Type}, StateOptic S_in S_out A B → StateOptic P Q A B), List String →
      api.MapAlt fun o e ↦ Endpoint.FlatSessionClientT m Tok err (tr o) e
  | _, _, .empty, _, _ => PUnit.unit
  | _, _, .ep e, tr, pfx => e.toFlatSessionClient (tr StateOptic.id) onAuth onDecode sessClient pfx
  | _, _, .alt l r, tr, pfx =>
    ⟨l.toFlatSessionClientAux onAuth onDecode sessClient tr pfx,
     r.toFlatSessionClientAux onAuth onDecode sessClient tr pfx⟩
  | _, _, .prefixPath segs inner, tr, pfx =>
    inner.toFlatSessionClientAux onAuth onDecode sessClient tr (pfx ++ segs)
  | _, _, .focusOptic p u _ inner, tr, pfx | _, _, .focus p u inner, tr, pfx =>
    inner.toFlatSessionClientAux onAuth onDecode sessClient
      (fun o ↦ tr (StateOptic.comp (StateOptic.ofPair p u) o)) pfx

/-- Derive a flat public client for a stateless endpoint. -/
def _root_.PolyFunServer.Api.Endpoint.toFlatPublicClient {err : Type} {m : Type → Type v}
    [Monad m] (ep : Endpoint PUnit PUnit) (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody)) (pfx : List String := []) :
    ep.HandlerT (fun β ↦ m (Except err β)) :=
  let call (s : PUnit) := Endpoint.mkParam (m := fun β ↦ m (Except err β)) fun p ↦ ExceptT.run do
    let resp ← wire (ep.encodeRequestWithPrefix pfx p)
    ExceptT.mk (pure ((ep.decodeResponse s p resp).mapError (onDecode resp.status)))
  match hcp : ep.ctxPass with
  | .elide heq => by
    simpa [Endpoint.HandlerT, Endpoint.HandlerT.aux, hcp] using call (heq ▸ PUnit.unit)
  | .pass => by
    simpa [Endpoint.HandlerT, Endpoint.HandlerT.aux, hcp] using call

/-- Derive a flat public client tree over a focus-free `ApiSpec PUnit PUnit`. -/
def _root_.PolyFunServer.Api.ApiSpec.toFlatPublicClientAux {err : Type} {m : Type → Type v}
    [Monad m] (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody)) :
    (api : ApiSpec PUnit PUnit) → (pfx : List String) →
    (hff : api.isFocusFree = true := by rfl) → api.ServerT (fun β ↦ m (Except err β))
  | .empty, _, _ => PUnit.unit
  | .ep e, pfx, _ => e.toFlatPublicClient onDecode wire pfx
  | .alt l r, pfx, hff => by
    simp only [ApiSpec.isFocusFree, Bool.and_eq_true] at hff
    exact ⟨l.toFlatPublicClientAux onDecode wire pfx hff.1,
           r.toFlatPublicClientAux onDecode wire pfx hff.2⟩
  | .prefixPath segs inner, pfx, hff =>
    inner.toFlatPublicClientAux onDecode wire (pfx ++ segs) hff
  | .focusOptic _ _ _ _, _, hff | .focus _ _ _, _, hff => by simp [ApiSpec.isFocusFree] at hff

/-- Unified typed HTTP client joining public and session route records via `ServiceJoin`.
Use `Endpoint.callHandleRecover` if you must retain rotated tokens on decode failure. -/
abbrev ServiceClient (m : Type → Type v) (Tok err : Type)
    {G₁ G₂ : Type 1} {S : Type} [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S]
    [sj : ServiceJoin.{v} G₁ G₂ S] (pubRoutes : G₁) (sessRoutes : G₂) : Type v :=
  sj.Joined pubRoutes sessRoutes
    (fun _ ep ↦ ep.HandlerT (fun β ↦ m (Except err β)))
    (Endpoint.FlatSessionClientT m Tok err)

/-- Build a `ServiceClient` from named `ApiGroup`s and a wire handler in `ExceptT err m`. -/
def ServiceClient.ofGroups {G₁ G₂ : Type 1} {S Tok err : Type}
    [inst₁ : ApiGroup.{v} G₁ PUnit PUnit] [inst₂ : ApiGroup.{v} G₂ S S]
    [sj : ServiceJoin.{v} G₁ G₂ S]
    {m : Type → Type v} [Monad m] (pubRoutes : G₁) (sessRoutes : G₂)
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by rfl) :
    ServiceClient m Tok err pubRoutes sessRoutes :=
  sj.mkJoined
    (inst₁.ofAlt ((HasApiSpec.toApiSpec pubRoutes).toFlatPublicClientAux onDecode wire [] hff))
    (inst₂.ofAlt ((HasApiSpec.toApiSpec sessRoutes).toFlatSessionClientAux
      onAuth onDecode ((bearerClientMiddleware cfg tokCodec).apply wire) id []))

/-- Build a `ServiceClient` from a pure `Handler m (HttpWire HttpBody)`. -/
def ServiceClient.ofPureWire {G₁ G₂ : Type 1} {S Tok : Type}
    [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S] [ServiceJoin.{v} G₁ G₂ S]
    {m : Type → Type v} [Monad m] (pubRoutes : G₁) (sessRoutes : G₂)
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by rfl) :
    ServiceClient m Tok SessionClientError pubRoutes sessRoutes :=
  ServiceClient.ofGroups pubRoutes sessRoutes cfg tokCodec
    SessionClientError.auth SessionClientError.decode (wire.mapTarget ExceptT.lift) hff

/-- Derive a typed `IO` `ServiceClient` for a `VerifiedServiceGroup` over an `HttpClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.client
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (http : HttpClient) (bearer : BearerConfig := {}) :
    ServiceClient IO Tok HttpClientError pubRoutes sessRoutes :=
  ServiceClient.ofGroups pubRoutes sessRoutes bearer tokCodec
    HttpClientError.auth HttpClientError.decode http.toServiceWireHandler svc.publicFocusFree

/-- Build an `HttpApp` and return a zero-socket in-memory `ServiceClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.testClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (app : HttpApp) (bearer : BearerConfig := {}) :
    IO (ServiceClient IO Tok HttpClientError pubRoutes sessRoutes) := do
  pure (svc.client tokCodec (← HttpClient.ofApp app) bearer)

end PolyFunServer.Auth
