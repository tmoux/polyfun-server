module

public import Std.Sync.Mutex
public import PolyFunServer.Auth.Http.Cookie
public import PolyFunServer.Http.App

/-!
# Flat, `RespFamily`-driven session clients, `SessionStore`, and `ServiceClient`

Provides `SessionClientError`, `AuthClientError` (aliased to `PolyFunServer.Http.HttpClientError`),
`SessionHandle`, `SessionStore` (`memory`, `atomicFile`), `Endpoint.callSessionDecode`,
`Endpoint.callSession`/`callHandleRecover`, `ServiceClient`, and `StoredServiceClient`.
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
abbrev AuthClientError : Type :=
  PolyFunServer.Http.HttpClientError (AuthError String RouteError)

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

/-- Invoke a stateful endpoint using an arbitrary response decoder `dec`, firing `onNewTok` as
soon as a successor token is received (even if `dec` subsequently fails), retaining rotated tokens,
and rejecting missing successor tokens on `.consume`/`.spawn`. -/
def _root_.PolyFunServer.Api.Endpoint.callSessionDecode {R : Type}
    (dec : HttpResponse HttpBody → Except DecodeError R)
    (tok? : Option Tok) (p : RequestSpec.Params ep.parts) (pfx : List String := [])
    (onNewTok : Tok → m Unit := fun _ ↦ pure ()) :
    m (Except err R × Option Tok) := do
  match ← sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ with
  | .error authErr => pure (.error (onAuth authErr), tok?)
  | .ok ⟨bodyResp, newTok?⟩ =>
    if ep.transition.usage.mintsToken && newTok?.isNone then
      pure (.error (onAuth (.badToken "missing successor session token")), tok?)
    else
      if let some t := newTok? then onNewTok t
      let nextTok? := newTok?.or tok?
      match dec bodyResp with
      | .ok typedResp => pure (.ok typedResp, nextTok?)
      | .error decErr => pure (.error (onDecode bodyResp.status decErr), nextTok?)

/-- Invoke a stateful endpoint, retaining rotated tokens on decode failure and rejecting missing
successor tokens on `.consume`/`.spawn`. -/
def _root_.PolyFunServer.Api.Endpoint.callSession (tok? : Option Tok) (s : S_in)
    (p : RequestSpec.Params ep.parts) (pfx : List String := []) :
    m (Except err (ep.Resp s p) × Option Tok) :=
  ep.callSessionDecode onAuth onDecode sessClient (ep.decodeResponse s p) tok? p pfx

/-- Effectful response recovery law for `.borrow` endpoints under `Endpoint.callSession`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_map_ok [LawfulMonad m] [hl : ep.Lawful]
    (hmint : ep.transition.usage.mintsToken = false)
    (tok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (k : m (ep.Resp s p × Option Tok)) (pfx : List String := [])
    (hok : sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ =
      (fun x ↦ .ok ⟨ep.encodeResponse x.1, x.2⟩) <$> k) :
    ep.callSession onAuth onDecode sessClient tok? s p pfx =
      (fun x ↦ (.ok x.1, x.2.or tok?)) <$> k := by
  simp only [Endpoint.callSession, Endpoint.callSessionDecode, hok, hmint, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1; funext ⟨resp, newTok?⟩
  cases newTok? <;>
    simp [Endpoint.decodeResponse, Endpoint.encodeResponse,
      (hl.respCodecLawful.at s p).decode_encode]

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
    · simp [Endpoint.callSession, Endpoint.callSessionDecode, hok, hm, Endpoint.decodeResponse,
        Endpoint.encodeResponse, (hl.respCodecLawful.at s p).decode_encode]
    · simp [hm] at hnew
  | some t =>
    simp [Endpoint.callSession, Endpoint.callSessionDecode, hok, Endpoint.decodeResponse,
      Endpoint.encodeResponse, (hl.respCodecLawful.at s p).decode_encode]

/-- Auth-error propagation law for `Endpoint.callSession`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_error [LawfulMonad m]
    (tok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (authErr : AuthError String RouteError) (pfx : List String := [])
    (herr : sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ = pure (.error authErr)) :
    ep.callSession onAuth onDecode sessClient tok? s p pfx =
      pure (.error (onAuth authErr), tok?) := by
  simp [Endpoint.callSession, Endpoint.callSessionDecode, herr]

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

/-- Normalize a `ClientTokIn` into an optional session token. -/
def tokInToOption {Tok : Type} : (u : TokenUsage) → Endpoint.ClientTokIn Tok u → Option Tok
  | .borrow, t => some t | .consume, t? | .spawn, t? => t?

/-- Finish a flat client call, pairing the minted token on `.consume`/`.spawn`. -/
def pairFlatResult {Tok err R : Type}
    (onAuth : AuthError String RouteError → err) (val : R) (nextTok? : Option Tok) :
    (u : TokenUsage) → Except err (Endpoint.ClientResp Tok R u)
  | .borrow => .ok val
  | .consume | .spawn =>
    match nextTok? with
    | some t => .ok (val, t)
    | none => .error (onAuth (.badToken "missing successor session token"))

/-- Execute one flat session request via `Endpoint.callSessionDecode`. -/
def callFlatSession {A B Tok err R : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B) (dec : HttpResponse HttpBody → Except DecodeError R)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tokIn : Endpoint.ClientTokIn Tok ep.transition.usage)
    (p : RequestSpec.Params ep.parts) (pfx : List String) :
    m (Except err (Endpoint.ClientResp Tok R ep.transition.usage)) := do
  match ← ExceptT.run (ep.callSessionDecode onAuth onDecode sessClient dec
      (tokInToOption ep.transition.usage tokIn) p pfx) with
  | .error e => pure (.error e)
  | .ok (res, nextTok?) => pure (res.bind fun v ↦ pairFlatResult onAuth v nextTok? _)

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
      callFlatSession ep (ep.decodeResponseConst hrf) onAuth onDecode sessClient tokIn p pfx
  | .dep _ => by
    simp only [Endpoint.FlatSessionClientT, hrf]
    exact fun tokIn a ↦ Endpoint.mkParam (m := fun β ↦ m (Except err β)) fun p ↦
      callFlatSession ep (by simpa [Endpoint.Resp, hrf] using ep.decodeResponse a p)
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

/-- Unified typed HTTP client joining public and session route records via `ServiceJoin`.
Use `Endpoint.callHandleRecover` or `StoredServiceClient` to retain rotated tokens on decode
failure. -/
abbrev ServiceClient (m : Type → Type v) (Tok err : Type)
    {G₁ G₂ : Type 1} {S : Type} [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S]
    [sj : ServiceJoin.{v} G₁ G₂ S] (pubRoutes : G₁) (sessRoutes : G₂) : Type v :=
  sj.Joined pubRoutes sessRoutes
    (fun _ ep ↦ ep.HandlerT (fun β ↦ m (Except err β)))
    (Endpoint.FlatSessionClientT m Tok err)

/-- Build a `ServiceClient` from named `ApiGroup`s, a transport middleware, and a wire handler. -/
def ServiceClient.ofMiddleware {G₁ G₂ : Type 1} {S Tok err : Type}
    [inst₁ : ApiGroup.{v} G₁ PUnit PUnit] [inst₂ : ApiGroup.{v} G₂ S S]
    [sj : ServiceJoin.{v} G₁ G₂ S]
    {m : Type → Type v} [Monad m] (pubRoutes : G₁) (sessRoutes : G₂)
    (mw : Middleware
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)
      (HttpWire HttpBody))
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) :
    ServiceClient m Tok err pubRoutes sessRoutes :=
  sj.mkJoined
    (inst₁.ofAlt ((HasApiSpec.toApiSpec pubRoutes).toFlatPublicClientAux onDecode wire [] hff))
    (inst₂.ofAlt ((HasApiSpec.toApiSpec sessRoutes).toFlatSessionClientAux
      onAuth onDecode (mw.apply wire) id []))

/-- Build a `ServiceClient` from named `ApiGroup`s and a wire handler in `ExceptT err m`. -/
def ServiceClient.ofGroups {G₁ G₂ : Type 1} {S Tok err : Type}
    [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S] [ServiceJoin.{v} G₁ G₂ S]
    {m : Type → Type v} [Monad m] (pubRoutes : G₁) (sessRoutes : G₂)
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) :
    ServiceClient m Tok err pubRoutes sessRoutes :=
  ServiceClient.ofMiddleware pubRoutes sessRoutes (bearerClientMiddleware cfg tokCodec)
    onAuth onDecode wire hff

/-- Build a cookie-authenticated `ServiceClient` from named `ApiGroup`s and a wire handler. -/
def ServiceClient.ofCookie {G₁ G₂ : Type 1} {S Tok err : Type}
    [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S] [ServiceJoin.{v} G₁ G₂ S]
    {m : Type → Type v} [Monad m] (pubRoutes : G₁) (sessRoutes : G₂)
    (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) :
    ServiceClient m Tok err pubRoutes sessRoutes :=
  ServiceClient.ofMiddleware pubRoutes sessRoutes (cookieClientMiddleware cfg tokCodec)
    onAuth onDecode wire hff

/-- Build a `ServiceClient` from a pure `Handler m (HttpWire HttpBody)`. -/
def ServiceClient.ofPureWire {G₁ G₂ : Type 1} {S Tok : Type}
    [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S] [ServiceJoin.{v} G₁ G₂ S]
    {m : Type → Type v} [Monad m] (pubRoutes : G₁) (sessRoutes : G₂)
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) :
    ServiceClient m Tok SessionClientError pubRoutes sessRoutes :=
  ServiceClient.ofGroups pubRoutes sessRoutes cfg tokCodec
    SessionClientError.auth SessionClientError.decode (wire.mapTarget ExceptT.lift) hff

/-- Derive a typed `IO` `ServiceClient` for a `VerifiedServiceGroup` over an `HttpClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.client
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (http : HttpClient) (bearer : BearerConfig := {}) :
    ServiceClient IO Tok AuthClientError pubRoutes sessRoutes :=
  ServiceClient.ofGroups pubRoutes sessRoutes bearer tokCodec
    HttpClientError.auth HttpClientError.decode http.toTypedWireHandler svc.publicFocusFree

/-- Derive a loopback `IO` `ServiceClient` targeting `127.0.0.1:port`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.loopbackClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (port : UInt16) (bearer : BearerConfig := {}) :
    ServiceClient IO Tok AuthClientError pubRoutes sessRoutes :=
  svc.client tokCodec (HttpClient.loopback port) bearer

/-- Bracket an `IO` action with a pooled loopback `ServiceClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.withLoopbackClient
    {α S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (port : UInt16)
    (f : ServiceClient IO Tok AuthClientError pubRoutes sessRoutes → IO α)
    (bearer : BearerConfig := {}) : IO α :=
  HttpClient.withLoopbackPool port fun http ↦ f (svc.client tokCodec http bearer)

/-- Build an `HttpApp` and return a zero-socket in-memory `ServiceClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.testClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (app : HttpApp) (bearer : BearerConfig := {}) :
    IO (ServiceClient IO Tok AuthClientError pubRoutes sessRoutes) := do
  pure (svc.client tokCodec (← HttpClient.ofApp app) bearer)

/-- Derive a cookie-authenticated `IO` `ServiceClient` over an `HttpClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.cookieClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (http : HttpClient) (cookie : CookieConfig := {}) :
    ServiceClient IO Tok AuthClientError pubRoutes sessRoutes :=
  ServiceClient.ofCookie pubRoutes sessRoutes cookie tokCodec
    HttpClientError.auth HttpClientError.decode http.toTypedWireHandler svc.publicFocusFree

/-- Derive a loopback cookie-authenticated `IO` `ServiceClient` targeting `127.0.0.1:port`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.loopbackCookieClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (port : UInt16) (cookie : CookieConfig := {}) :
    ServiceClient IO Tok AuthClientError pubRoutes sessRoutes :=
  svc.cookieClient tokCodec (HttpClient.loopback port) cookie

/-- Bracket an `IO` action with a pooled loopback cookie-authenticated `ServiceClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.withLoopbackCookieClient
    {α S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (port : UInt16)
    (f : ServiceClient IO Tok AuthClientError pubRoutes sessRoutes → IO α)
    (cookie : CookieConfig := {}) : IO α :=
  HttpClient.withLoopbackPool port fun http ↦ f (svc.cookieClient tokCodec http cookie)

/-- Build an `HttpApp` and return a zero-socket in-memory cookie `ServiceClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.testCookieClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (app : HttpApp) (cookie : CookieConfig := {}) :
    IO (ServiceClient IO Tok AuthClientError pubRoutes sessRoutes) := do
  pure (svc.cookieClient tokCodec (← HttpClient.ofApp app) cookie)

/-! ## `SessionStore`-backed clients with automatic `.consume` rotation persistence -/

/-- Client-side persistence backend for an opaque session token `Tok`. Never clears automatically
on any domain state; callers invoke `clear` explicitly (e.g. after logout). -/
structure SessionStore (m : Type → Type v) (Tok : Type) where
  /-- Load the currently persisted session token, if any. -/
  load : m (Option Tok)
  /-- Persist a newly minted or rotated session token. -/
  save : Tok → m Unit
  /-- Explicitly remove any persisted session token. -/
  clear : m Unit

namespace SessionStore

/-- Thread-safe in-memory `SessionStore` backed by a `Std.Mutex (Option Tok)`. -/
def memory {Tok : Type} (initial : Option Tok := none) : IO (SessionStore IO Tok) := do
  let ref : Std.Mutex (Option Tok) ← Std.Mutex.new initial
  pure
    { load := ref.atomically get
      save := fun tok ↦ ref.atomically (set (some tok))
      clear := ref.atomically (set (none : Option Tok)) }

/-- Owner-only (`0600`) atomic file-backed `SessionStore`. Writes inside an exclusive `0700`
temporary directory before atomic rename so no non-owner process can open the temp file before
permissions apply. Concurrent cross-process `save` calls are last-writer-wins. -/
def atomicFile {Tok : Type} (path : System.FilePath) (tokCodec : TokenTextCodec Tok) :
    SessionStore IO Tok where
  load := do
    let raw? ←
      try pure (some (← IO.FS.readFile path))
      catch
        | .noFileOrDirectory .. => pure none
        | err => throw err
    let some raw := raw? | return none
    let txt := raw.trimAscii.toString
    if txt.isEmpty then
      throw (IO.userError s!"corrupted session token in {path}: empty token file")
    match tokCodec.ofText txt with
    | .ok tok => pure (some tok)
    | .error e => throw (IO.userError s!"corrupted session token in {path}: {e}")
  save tok := do
    let tag := base64UrlEncode (← IO.getRandomBytes 8)
    let tmpDir : System.FilePath := s!"{path.toString}.tmpd.{tag}"
    let tmp := tmpDir / "tok"
    IO.FS.createDir tmpDir
    try
      IO.setAccessRights tmpDir { user := { read := true, write := true, execution := true } }
      IO.FS.writeFile tmp ""
      IO.setAccessRights tmp { user := { read := true, write := true } }
      IO.FS.writeFile tmp (tokCodec.toText tok)
      IO.FS.rename tmp path
      IO.FS.removeDir tmpDir
    catch err =>
      try IO.FS.removeFile tmp catch _ => pure ()
      try IO.FS.removeDir tmpDir catch _ => pure ()
      throw err
  clear :=
    try IO.FS.removeFile path
    catch
      | .noFileOrDirectory .. => pure ()
      | err => throw err

end SessionStore

/-- Stored-session return type: `.borrow`/`.consume` return `R`; `.spawn` returns `R × Tok`
without overwriting the stored parent token. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.StoredResp (Tok R : Type) : TokenUsage → Type
  | .borrow | .consume => R
  | .spawn => R × Tok

/-- Finish a stored-session call, returning the child token on `.spawn`. -/
def pairStoredResult {Tok err R : Type}
    (onAuth : AuthError String RouteError → err) (val : R) (nextTok? : Option Tok) :
    (u : TokenUsage) → Except err (Endpoint.StoredResp Tok R u)
  | .borrow | .consume => .ok val
  | .spawn =>
    match nextTok? with
    | some t => .ok (val, t)
    | none => .error (onAuth (.badToken "missing successor session token"))

/-- Execute one stored-session request. On `.consume`, always calls `store.save` on any server-
returned successor token BEFORE decoding `bodyResp` (preserving rotated tokens across decode errors
and domain `Except.error` values). On `.spawn`, never overwrites `store`. -/
def callStoredSession {A B Tok err R : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B) (dec : HttpResponse HttpBody → Except DecodeError R)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (store : SessionStore m Tok)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (p : RequestSpec.Params ep.parts) (pfx : List String) :
    m (Except err (Endpoint.StoredResp Tok R ep.transition.usage)) := do
  let tok? ← store.load
  let onNewTok : Tok → ExceptT err m Unit :=
    match ep.transition.usage with
    | .consume => fun t ↦ ExceptT.lift (store.save t)
    | .borrow | .spawn => fun _ ↦ pure ()
  match ← ExceptT.run (ep.callSessionDecode onAuth onDecode sessClient dec tok? p pfx onNewTok) with
  | .error e => pure (.error e)
  | .ok (res, nextTok?) => pure (res.bind fun v ↦ pairStoredResult onAuth v nextTok? _)

/-- Stored-session client endpoint type (loads session token from `SessionStore` automatically). -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.StoredSessionClientT
    (m : Type → Type v) (Tok err : Type) {S_in S_out A B : Type}
    (_ : StateOptic S_in S_out A B) (ep : Endpoint A B) : Type v :=
  match ep.respFamily with
  | .const R =>
    Endpoint.ParamHandlerT (fun β ↦ m (Except err β)) ep.parts
      (fun _ ↦ Endpoint.StoredResp Tok R ep.transition.usage)
  | .dep F =>
    (a : A) → Endpoint.ParamHandlerT (fun β ↦ m (Except err β)) ep.parts
      (fun p ↦ Endpoint.StoredResp Tok (F a p) ep.transition.usage)

/-- Derive a stored-session client for a single endpoint. -/
def _root_.PolyFunServer.Api.Endpoint.toStoredSessionClient {S_in S_out A B Tok err : Type}
    {m : Type → Type v} [Monad m] (ep : Endpoint A B) (optic : StateOptic S_in S_out A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (store : SessionStore m Tok)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (pfx : List String := []) : Endpoint.StoredSessionClientT m Tok err optic ep :=
  match hrf : ep.respFamily with
  | .const _ => by
    simp only [Endpoint.StoredSessionClientT, hrf]
    exact Endpoint.mkParam (m := fun β ↦ m (Except err β)) fun p ↦
      callStoredSession ep (ep.decodeResponseConst hrf) onAuth onDecode store sessClient p pfx
  | .dep _ => by
    simp only [Endpoint.StoredSessionClientT, hrf]
    exact fun a ↦ Endpoint.mkParam (m := fun β ↦ m (Except err β)) fun p ↦
      callStoredSession ep (by simpa [Endpoint.Resp, hrf] using ep.decodeResponse a p)
        onAuth onDecode store sessClient p pfx

/-- Derive a stored-session client tree over an `ApiSpec`. -/
def _root_.PolyFunServer.Api.ApiSpec.toStoredSessionClientAux {P Q Tok err : Type}
    {m : Type → Type v} [Monad m]
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (store : SessionStore m Tok)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    ∀ {S_in S_out : Type} (api : ApiSpec S_in S_out)
      (tr : ∀ {A B : Type}, StateOptic S_in S_out A B → StateOptic P Q A B), List String →
      api.MapAlt fun o e ↦ Endpoint.StoredSessionClientT m Tok err (tr o) e
  | _, _, .empty, _, _ => PUnit.unit
  | _, _, .ep e, tr, pfx =>
    e.toStoredSessionClient (tr StateOptic.id) onAuth onDecode store sessClient pfx
  | _, _, .alt l r, tr, pfx =>
    ⟨l.toStoredSessionClientAux onAuth onDecode store sessClient tr pfx,
     r.toStoredSessionClientAux onAuth onDecode store sessClient tr pfx⟩
  | _, _, .prefixPath segs inner, tr, pfx =>
    inner.toStoredSessionClientAux onAuth onDecode store sessClient tr (pfx ++ segs)
  | _, _, .focusOptic p u _ inner, tr, pfx | _, _, .focus p u inner, tr, pfx =>
    inner.toStoredSessionClientAux onAuth onDecode store sessClient
      (fun o ↦ tr (StateOptic.comp (StateOptic.ofPair p u) o)) pfx

/-- Unified typed HTTP client backed by a `SessionStore` that loads tokens automatically and
persists rotated `.consume` tokens even on decode or domain errors. -/
abbrev StoredServiceClient (m : Type → Type v) (Tok err : Type)
    {G₁ G₂ : Type 1} {S : Type} [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S]
    [sj : ServiceJoin.{v} G₁ G₂ S] (pubRoutes : G₁) (sessRoutes : G₂) : Type v :=
  sj.Joined pubRoutes sessRoutes
    (fun _ ep ↦ ep.HandlerT (fun β ↦ m (Except err β)))
    (Endpoint.StoredSessionClientT m Tok err)

/-- Build a `StoredServiceClient` from named `ApiGroup`s, a middleware, a `SessionStore`, and a
wire handler. -/
def StoredServiceClient.ofMiddleware {G₁ G₂ : Type 1} {S Tok err : Type}
    [inst₁ : ApiGroup.{v} G₁ PUnit PUnit] [inst₂ : ApiGroup.{v} G₂ S S]
    [sj : ServiceJoin.{v} G₁ G₂ S]
    {m : Type → Type v} [Monad m] (pubRoutes : G₁) (sessRoutes : G₂)
    (mw : Middleware
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)
      (HttpWire HttpBody))
    (store : SessionStore m Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) :
    StoredServiceClient m Tok err pubRoutes sessRoutes :=
  sj.mkJoined
    (inst₁.ofAlt ((HasApiSpec.toApiSpec pubRoutes).toFlatPublicClientAux onDecode wire [] hff))
    (inst₂.ofAlt ((HasApiSpec.toApiSpec sessRoutes).toStoredSessionClientAux
      onAuth onDecode store (mw.apply wire) id []))

/-- Build a `StoredServiceClient` from named `ApiGroup`s, a `SessionStore`, and a wire handler. -/
def StoredServiceClient.ofGroups {G₁ G₂ : Type 1} {S Tok err : Type}
    [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S] [ServiceJoin.{v} G₁ G₂ S]
    {m : Type → Type v} [Monad m] (pubRoutes : G₁) (sessRoutes : G₂)
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) (store : SessionStore m Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) :
    StoredServiceClient m Tok err pubRoutes sessRoutes :=
  StoredServiceClient.ofMiddleware pubRoutes sessRoutes (bearerClientMiddleware cfg tokCodec)
    store onAuth onDecode wire hff

/-- Build a cookie-authenticated `StoredServiceClient` from named `ApiGroup`s and a store. -/
def StoredServiceClient.ofCookie {G₁ G₂ : Type 1} {S Tok err : Type}
    [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S] [ServiceJoin.{v} G₁ G₂ S]
    {m : Type → Type v} [Monad m] (pubRoutes : G₁) (sessRoutes : G₂)
    (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok) (store : SessionStore m Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) :
    StoredServiceClient m Tok err pubRoutes sessRoutes :=
  StoredServiceClient.ofMiddleware pubRoutes sessRoutes (cookieClientMiddleware cfg tokCodec)
    store onAuth onDecode wire hff

/-- Derive an `IO` `StoredServiceClient` over an `HttpClient` and `SessionStore`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.sessionClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (store : SessionStore IO Tok)
    (http : HttpClient) (bearer : BearerConfig := {}) :
    StoredServiceClient IO Tok AuthClientError pubRoutes sessRoutes :=
  StoredServiceClient.ofGroups pubRoutes sessRoutes bearer tokCodec store
    HttpClientError.auth HttpClientError.decode http.toTypedWireHandler svc.publicFocusFree

/-- Derive a loopback `IO` `StoredServiceClient` targeting `127.0.0.1:port`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.loopbackSessionClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (store : SessionStore IO Tok)
    (port : UInt16) (bearer : BearerConfig := {}) :
    StoredServiceClient IO Tok AuthClientError pubRoutes sessRoutes :=
  svc.sessionClient tokCodec store (HttpClient.loopback port) bearer

/-- Bracket an `IO` action with a pooled loopback `StoredServiceClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.withLoopbackSessionClient
    {α S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (store : SessionStore IO Tok) (port : UInt16)
    (f : StoredServiceClient IO Tok AuthClientError pubRoutes sessRoutes → IO α)
    (bearer : BearerConfig := {}) : IO α :=
  HttpClient.withLoopbackPool port fun http ↦ f (svc.sessionClient tokCodec store http bearer)

/-- Build an `HttpApp` and return an in-memory `StoredServiceClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.testSessionClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (store : SessionStore IO Tok)
    (app : HttpApp) (bearer : BearerConfig := {}) :
    IO (StoredServiceClient IO Tok AuthClientError pubRoutes sessRoutes) := do
  pure (svc.sessionClient tokCodec store (← HttpClient.ofApp app) bearer)

/-- Derive a cookie-authenticated `IO` `StoredServiceClient` over an `HttpClient` and store. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.cookieSessionClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (store : SessionStore IO Tok)
    (http : HttpClient) (cookie : CookieConfig := {}) :
    StoredServiceClient IO Tok AuthClientError pubRoutes sessRoutes :=
  StoredServiceClient.ofCookie pubRoutes sessRoutes cookie tokCodec store
    HttpClientError.auth HttpClientError.decode http.toTypedWireHandler svc.publicFocusFree

/-- Derive a loopback cookie-authenticated `IO` `StoredServiceClient` targeting `127.0.0.1:port`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.loopbackCookieSessionClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (store : SessionStore IO Tok)
    (port : UInt16) (cookie : CookieConfig := {}) :
    StoredServiceClient IO Tok AuthClientError pubRoutes sessRoutes :=
  svc.cookieSessionClient tokCodec store (HttpClient.loopback port) cookie

/-- Bracket an `IO` action with a pooled loopback cookie `StoredServiceClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.withLoopbackCookieSessionClient
    {α S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (store : SessionStore IO Tok) (port : UInt16)
    (f : StoredServiceClient IO Tok AuthClientError pubRoutes sessRoutes → IO α)
    (cookie : CookieConfig := {}) : IO α :=
  HttpClient.withLoopbackPool port fun http ↦
    f (svc.cookieSessionClient tokCodec store http cookie)

/-- Build an `HttpApp` and return an in-memory cookie `StoredServiceClient`. -/
def _root_.PolyFunServer.Api.VerifiedServiceGroup.testCookieSessionClient
    {S Tok : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (tokCodec : TokenTextCodec Tok) (store : SessionStore IO Tok)
    (app : HttpApp) (cookie : CookieConfig := {}) :
    IO (StoredServiceClient IO Tok AuthClientError pubRoutes sessRoutes) := do
  pure (svc.cookieSessionClient tokCodec store (← HttpClient.ofApp app) cookie)

/-- Flat or paired typed client type for a `VerifiedServiceGroup`. -/
abbrev _root_.PolyFunServer.Api.VerifiedServiceGroup.Client
    {S : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (_svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (Tok : Type) (m : Type → Type := IO) (err : Type := AuthClientError) : Type :=
  ServiceClient m Tok err pubRoutes sessRoutes

/-- Flat or paired `SessionStore`-backed client type for a `VerifiedServiceGroup`. -/
abbrev _root_.PolyFunServer.Api.VerifiedServiceGroup.SessionClient
    {S : Type} {G₁ G₂ : Type 1} [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S]
    [ServiceJoin.{0} G₁ G₂ S] {pubRoutes : G₁} {sessRoutes : G₂}
    (_svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (Tok : Type) (m : Type → Type := IO) (err : Type := AuthClientError) : Type :=
  StoredServiceClient m Tok err pubRoutes sessRoutes

end PolyFunServer.Auth
