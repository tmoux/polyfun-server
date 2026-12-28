module

public import PolyFunServer.Auth.Http.Bearer

/-!
# Derived curried and record-named session HTTP clients

Derives typed session HTTP clients directly from `Endpoint`, `ApiSpec` (via `ApiSpec.MapAlt`),
and `ApiGroup` (field-named record projection eliminating positional `:<|>` destructuring),
threading accumulated `prefixPath` segments automatically on every outgoing request.
-/

@[expose] public section

namespace PolyFunServer.Auth

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api

/-- Default error type returned by a derived session HTTP client call. -/
inductive SessionClientError : Type where
  /-- Protocol-level authentication or routing rejection (`401`/`403`/`404`/`405`/`409`). -/
  | auth (err : AuthError String RouteError)
  /-- Wire response failed to decode into the endpoint's expected typed response. -/
  | decode (status : Std.Http.Status) (err : DecodeError)
  deriving BEq, Repr

/-- Curried session HTTP client type for a single endpoint `ep`. Returns
`m (Except err Resp × Option Tok)`, always preserving any rotated successor token even when
response decoding fails. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.SessionClientT {S_in S_out : Type}
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError)
    (ep : Endpoint S_in S_out) : Type v :=
  Option Tok → ep.HandlerT (fun α ↦ m (Except err α × Option Tok))

/-- Invoke a single stateful endpoint through a bearer-wrapped `StatelessF` client handler. -/
def _root_.PolyFunServer.Api.Endpoint.callSession {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) :
    m (Except err (ep.Resp s p) × Option Tok) := do
  match ← sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ with
  | .error authErr => pure (.error (onAuth authErr), tok?)
  | .ok ⟨bodyResp, newTok?⟩ =>
    let nextTok? := newTok?.or tok?
    match ep.decodeResponse s p bodyResp with
    | .ok typedResp => pure (.ok typedResp, nextTok?)
    | .error decErr => pure (.error (onDecode bodyResp.status decErr), nextTok?)

/-- Effectful response recovery law for `Endpoint.callSession`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_map_ok {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (ep : Endpoint S_in S_out) [hl : ep.Lawful]
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (k : m (ep.Resp s p × Option Tok))
    (pfx : List String := [])
    (hok : sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ =
      (fun x ↦ .ok ⟨ep.encodeResponse x.1, x.2⟩) <$> k) :
    ep.callSession onAuth onDecode sessClient tok? s p pfx =
      (fun x ↦ (.ok x.1, x.2.or tok?)) <$> k := by
  simp only [Endpoint.callSession, hok, map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1; funext ⟨resp, newTok?⟩
  simp [Endpoint.decodeResponse, Endpoint.encodeResponse,
    (hl.respCodecLawful s p).decode_encode]

/-- Pure-step specialization of `Endpoint.callSession_map_ok`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_ok {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (ep : Endpoint S_in S_out) [hl : ep.Lawful]
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? newTok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (resp : ep.Resp s p) (pfx : List String := [])
    (hok : sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ =
      pure (.ok ⟨ep.encodeResponse resp, newTok?⟩)) :
    ep.callSession onAuth onDecode sessClient tok? s p pfx = pure (.ok resp, newTok?.or tok?) := by
  simpa using ep.callSession_map_ok onAuth onDecode sessClient tok? s p
    (pure (resp, newTok?)) pfx (by simpa using hok)

/-- Auth-error propagation law for `Endpoint.callSession`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_error {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (authErr : AuthError String RouteError) (pfx : List String := [])
    (herr : sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ = pure (.error authErr)) :
    ep.callSession onAuth onDecode sessClient tok? s p pfx =
      pure (.error (onAuth authErr), tok?) := by
  simp [Endpoint.callSession, herr]

/-- Helper deriving a curried session client indexed explicitly by `CtxPass S_in`. -/
def _root_.PolyFunServer.Api.Endpoint.toSessionClientOfStatelessAux {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (pfx : List String) : (cp : CtxPass S_in) →
    Option Tok → Endpoint.HandlerT.aux (fun α ↦ m (Except err α × Option Tok)) ep cp
  | .elide heq, tok? =>
    Endpoint.mkParam (m := fun α ↦ m (Except err α × Option Tok)) fun p ↦
      ep.callSession onAuth onDecode sessClient tok? (heq ▸ PUnit.unit) p pfx
  | .pass, tok? =>
    fun s ↦ Endpoint.mkParam (m := fun α ↦ m (Except err α × Option Tok)) fun p ↦
      ep.callSession onAuth onDecode sessClient tok? s p pfx

/-- Derive a curried session HTTP client for a single endpoint `ep`. -/
def _root_.PolyFunServer.Api.Endpoint.toSessionClientOfStateless {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (pfx : List String := []) :
    ep.SessionClientT m Tok err :=
  ep.toSessionClientOfStatelessAux onAuth onDecode sessClient pfx ep.ctxPass

private theorem invokeGuardAux_toSessionClientOfStatelessAux {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (pfx : List String) (cp : CtxPass S_in) (tok? : Option Tok)
    (s : S_in) (p : RequestSpec.Params ep.parts) :
    Endpoint.invokeGuardAux cp
      (ep.toSessionClientOfStatelessAux onAuth onDecode sessClient pfx cp tok?) s p =
      ep.callSession onAuth onDecode sessClient tok? s p pfx := by
  cases cp with
  | elide heq =>
    cases heq; cases s
    exact Endpoint.invokeParam_mkParam _ p
  | pass =>
    exact Endpoint.invokeParam_mkParam _ p

/-- Invoking a derived curried session client via `Endpoint.invokeGuard` equals `callSession`. -/
theorem _root_.PolyFunServer.Api.Endpoint.invokeGuard_toSessionClientOfStateless
    {S_in S_out Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) :
    Endpoint.invokeGuard
      (ep.toSessionClientOfStateless onAuth onDecode sessClient pfx tok?) s p =
      ep.callSession onAuth onDecode sessClient tok? s p pfx :=
  invokeGuardAux_toSessionClientOfStatelessAux ep onAuth onDecode sessClient pfx ep.ctxPass
    tok? s p

/-- Derive a curried session HTTP client for a single endpoint `ep` from a wire handler. -/
def _root_.PolyFunServer.Api.Endpoint.toSessionClientWith {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler m (HttpWire HttpBody)) (pfx : List String := []) :
    ep.SessionClientT m Tok err :=
  ep.toSessionClientOfStateless onAuth onDecode
    ((bearerClientMiddleware cfg tokCodec).apply wire) pfx

/-- **End-to-end bearer HTTP session client round-trip on accepted responses.** -/
theorem _root_.PolyFunServer.Api.Endpoint.invokeGuard_toSessionClientWith_bearerServer_ok
    {S S_in S_out Tok TokErr err : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec S S) (ep : Endpoint S_in S_out) [hl : ep.Lawful]
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) [tokCodec.Lawful]
    (hDistinct : normalizeHeaderName cfg.newTokenHeader ≠ normalizeHeaderName cfg.authErrorHeader)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (srv : Handler m (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    (tok? newTok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (resp : ep.Resp s p) (pfx : List String := [])
    (hNoAuth : lookupHeader (ep.encodeRequestWithPrefix pfx p).headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, tok? = some t → (tokCodec.toText t).toList.head? ≠ some ' ')
    (hNoErr : lookupHeader (ep.encodeResponse resp).headers cfg.authErrorHeader = none)
    (hNoTok : lookupHeader (ep.encodeResponse resp).headers cfg.newTokenHeader = none)
    (hok : srv ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ =
      pure (.ok ⟨ep.encodeResponse resp, newTok?⟩)) :
    Endpoint.invokeGuard
      (ep.toSessionClientWith cfg tokCodec onAuth onDecode
        ((bearerServerMiddleware api cfg tokCodec).apply srv) pfx tok?) s p =
      pure (.ok resp, newTok?.or tok?) := by
  dsimp only [Endpoint.toSessionClientWith]
  rw [Endpoint.invokeGuard_toSessionClientOfStateless (pfx := pfx)]
  apply ep.callSession_ok onAuth onDecode _ tok? newTok? s p resp pfx
  rw [← Middleware.apply_andThen]
  exact bearerClient_apply_bearerServer_ok api cfg tokCodec hDistinct srv
    ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ ⟨ep.encodeResponse resp, newTok?⟩
    hNoAuth hNoLeadSp hNoErr hNoTok hok

/-- Derive a curried session HTTP client for a single endpoint `ep` using `SessionClientError`. -/
def _root_.PolyFunServer.Api.Endpoint.toSessionClient {S_in S_out Tok : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody)) (pfx : List String := []) :
    ep.SessionClientT m Tok SessionClientError :=
  ep.toSessionClientWith cfg tokCodec SessionClientError.auth SessionClientError.decode wire pfx

/-- Curried session HTTP client bundle mirroring the `:<|>` tree structure of `api`,
built via `ApiSpec.MapAlt`. -/
abbrev _root_.PolyFunServer.Api.ApiSpec.SessionClientT {S_in S_out : Type}
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError)
    (api : ApiSpec S_in S_out) : Type v :=
  api.MapAlt fun _ ep ↦ Endpoint.SessionClientT m Tok err ep

/-- Derive a curried session HTTP client bundle from a `StatelessF` client handler, threading
accumulated `prefixPath` segments to every leaf endpoint. -/
def _root_.PolyFunServer.Api.ApiSpec.toSessionClientOfStateless {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (api : ApiSpec S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (pfx : List String := []) :
    api.SessionClientT m Tok err :=
  match api with
  | .empty => PUnit.unit
  | .ep e => e.toSessionClientOfStateless onAuth onDecode sessClient pfx
  | .alt l r =>
    ⟨l.toSessionClientOfStateless onAuth onDecode sessClient pfx,
     r.toSessionClientOfStateless onAuth onDecode sessClient pfx⟩
  | .prefixPath segs inner =>
    inner.toSessionClientOfStateless onAuth onDecode sessClient (pfx ++ segs)
  | .focusOptic _ _ _ inner =>
    inner.toSessionClientOfStateless onAuth onDecode sessClient pfx
  | .focus _ _ inner =>
    inner.toSessionClientOfStateless onAuth onDecode sessClient pfx

/-- Derive a curried session HTTP client bundle with custom error mappers. -/
def _root_.PolyFunServer.Api.ApiSpec.toSessionClientWith {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (api : ApiSpec S_in S_out) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler m (HttpWire HttpBody)) :
    api.SessionClientT m Tok err :=
  api.toSessionClientOfStateless onAuth onDecode
    ((bearerClientMiddleware cfg tokCodec).apply wire)

/-- Derive a curried session HTTP client bundle using `SessionClientError`. -/
def _root_.PolyFunServer.Api.ApiSpec.toSessionClient {S_in S_out Tok : Type}
    {m : Type → Type v} [Monad m]
    (api : ApiSpec S_in S_out) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody)) :
    api.SessionClientT m Tok SessionClientError :=
  api.toSessionClientWith cfg tokCodec SessionClientError.auth SessionClientError.decode wire

/-! ## Record-named session clients for `ApiGroup` -/

/-- Named session HTTP client record for a route group `g`. -/
abbrev _root_.PolyFunServer.Api.ApiGroup.SessionClient {G : Type 1} {S_in S_out : Type}
    [inst : ApiGroup.{v} G S_in S_out]
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError) (g : G) : Type v :=
  inst.Record g fun _ ep ↦ Endpoint.SessionClientT m Tok err ep

/-- Derive a named `ApiGroup.SessionClient` from a `StatelessF` client handler. -/
def _root_.PolyFunServer.Api.ApiGroup.toSessionClientOfStateless
    {G : Type 1} {S_in S_out Tok err : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    ApiGroup.SessionClient m Tok err g :=
  inst.ofAlt ((HasApiSpec.toApiSpec g).toSessionClientOfStateless onAuth onDecode sessClient)

/-- Derive a named `ApiGroup.SessionClient` from a wire handler with custom error mappers. -/
def _root_.PolyFunServer.Api.ApiGroup.toSessionClientWith
    {G : Type 1} {S_in S_out Tok err : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler m (HttpWire HttpBody)) :
    ApiGroup.SessionClient m Tok err g :=
  ApiGroup.toSessionClientOfStateless g onAuth onDecode
    ((bearerClientMiddleware cfg tokCodec).apply wire)

/-- Derive a named `ApiGroup.SessionClient` using `SessionClientError`. -/
def _root_.PolyFunServer.Api.ApiGroup.toSessionClient
    {G : Type 1} {S_in S_out Tok : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody)) :
    ApiGroup.SessionClient m Tok SessionClientError g :=
  ApiGroup.toSessionClientWith g cfg tokCodec SessionClientError.auth SessionClientError.decode wire

end PolyFunServer.Auth
