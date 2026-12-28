module

public import PolyFunServer.Auth.Http.Bearer

/-!
# Unified state-tracked session clients, `SessionT`, and `ServiceClient`

Consolidates session HTTP client derivation into one flat, curried, `Transition`-driven interface:

* `SessionClientError`: default error sum (`.auth` / `.decode`).
* `SessionHandle Tok s`: opaque wire token indexed by statically known protocol state `s`.
* `SessionT Tok err m s`: `ReaderT (SessionHandle Tok s) (ExceptT err m)` helper.
* `Endpoint.callSession` + round-trip and error laws.
* `Endpoint.HandleRespFor`, `Endpoint.packHandleResp`, `Endpoint.HandleRespAux`, `WithFocus`:
  cast-free return types where `.borrow` returns `ep.Resp a p` directly and `.consume`/`.spawn`
  return `(r : ep.Resp a p) × SessionHandle Tok (put (ep.transition.next a p r))`.
* `Endpoint.callHandleRecover` (retaining rotated tokens on decode failure) + round-trip theorem.
* `ApiSpec.toSessionClient*`, `ApiGroup.SessionClient`, `ApiGroup.toSessionClient*`.
* `ApiGroup.toPublicClient` and `ServiceClient` pairing flat public and session clients.
-/

@[expose] public section

namespace PolyFunServer.Auth

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api

/-- Default error type returned by derived session HTTP client calls. -/
inductive SessionClientError : Type where
  /-- Protocol-level authentication or routing rejection (`401`/`403`/`404`/`405`/`409`). -/
  | auth (err : AuthError String RouteError)
  /-- Wire response failed to decode into the endpoint's expected typed response. -/
  | decode (status : Std.Http.Status) (err : DecodeError)
  deriving BEq, Repr

/-- Client-side session handle indexing an opaque wire token by its statically known
protocol state `state`. -/
structure SessionHandle {S : Type} (Tok : Type) (state : S) where
  /-- Current wire token (`none` before the first token-minting transition). -/
  token : Option Tok

instance {S Tok : Type} {s : S} [DecidableEq Tok] : DecidableEq (SessionHandle Tok s) :=
  fun a b ↦ decidable_of_iff (a.token = b.token) ⟨by cases a; cases b; simp, congrArg _⟩

instance {S Tok : Type} {s : S} [Repr Tok] : Repr (SessionHandle Tok s) where
  reprPrec h n := reprPrec h.token n

namespace SessionHandle

/-- Create an unauthenticated initial handle carrying no token at state `s`. -/
def init {S : Type} (Tok : Type) (s : S) : SessionHandle Tok s := ⟨none⟩

/-- Wrap an already-obtained wire token at state `s`. -/
def ofToken {S Tok : Type} (s : S) (tok : Tok) : SessionHandle Tok s := ⟨some tok⟩

end SessionHandle

/-- Monad transformer threading an immutable state-indexed `SessionHandle Tok s` over
`ExceptT err m`. -/
abbrev SessionT {S : Type} (Tok err : Type) (m : Type → Type v) (s : S) : Type → Type v :=
  ReaderT (SessionHandle Tok s) (ExceptT err m)

namespace SessionT

/-- Run a `SessionT` computation starting from `h`. -/
def run {S Tok err α : Type} {m : Type → Type v} {s : S}
    (h : SessionHandle Tok s) (act : SessionT Tok err m s α) : m (Except err α) :=
  (ReaderT.run act h).run

/-- Enter a nested `SessionT` block indexed by a newly obtained handle `h'`. -/
def enter {S Tok err α : Type} {m : Type → Type v} {s s' : S}
    (h' : SessionHandle Tok s') (act : SessionT Tok err m s' α) : SessionT Tok err m s α :=
  ReaderT.mk fun _ ↦ ReaderT.run act h'

end SessionT

/-- Curried auto-parameter wrapper ensuring focus-validity proof synthesis runs after all
explicit endpoint arguments are applied. Note that route-group bindings passed to client
derivers using `:= by rfl` auto-params should be declared as `abbrev` rather than `def`. -/
@[reducible] def WithFocus {α : Type} (o : Option α)
    (m : Type → Type v) (β : Type) : Type v :=
  (_ : o.isSome = true := by rfl) → m β

/-! ## Low-level endpoint invocation and recovery -/

/-- Invoke a single stateful endpoint through a bearer-wrapped `StatelessF` client handler,
always preserving any rotated successor token even when response decoding fails. Fails closed
with `onAuth (.badToken ...)` when a minting endpoint (`.consume` / `.spawn`) returns no
successor token, preventing stale/burned token reuse under a successor state index. -/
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
    if ep.transition.usage.mintsToken && newTok?.isNone then
      pure (.error (onAuth (.badToken "missing successor session token")), tok?)
    else
      let nextTok? := newTok?.or tok?
      match ep.decodeResponse s p bodyResp with
      | .ok typedResp => pure (.ok typedResp, nextTok?)
      | .error decErr => pure (.error (onDecode bodyResp.status decErr), nextTok?)

/-- Effectful response recovery law for `.borrow` endpoints under `Endpoint.callSession`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_map_ok {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (ep : Endpoint S_in S_out) [hl : ep.Lawful]
    (hmint : ep.transition.usage.mintsToken = false)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? : Option Tok) (s : S_in) (p : RequestSpec.Params ep.parts)
    (k : m (ep.Resp s p × Option Tok)) (pfx : List String := [])
    (hok : sessClient ⟨tok?, ep.encodeRequestWithPrefix pfx p⟩ =
      (fun x ↦ .ok ⟨ep.encodeResponse x.1, x.2⟩) <$> k) :
    ep.callSession onAuth onDecode sessClient tok? s p pfx =
      (fun x ↦ (.ok x.1, x.2.or tok?)) <$> k := by
  simp only [Endpoint.callSession, hok, hmint, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1; funext ⟨resp, newTok?⟩
  simp [Endpoint.decodeResponse, Endpoint.encodeResponse,
    (hl.respCodecLawful.at s p).decode_encode]

/-- Pure-step response recovery law for `Endpoint.callSession` (requiring a successor token
when `ep.transition.usage.mintsToken = true`). -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_ok {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (ep : Endpoint S_in S_out) [hl : ep.Lawful]
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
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

/-! ## Cast-free `Transition`-driven return types -/

/-- Return type of invoking `ep` through focus result `some (a, put)`, driven by `TokenUsage`:
`.borrow` yields `ep.Resp a p` directly; `.consume`/`.spawn` pair it with the successor
`SessionHandle`. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.HandleRespFor {A B : Type}
    (ep : Endpoint A B) (Tok : Type) {S_out : Type}
    (a : A) (put : B → S_out) (p : RequestSpec.Params ep.parts) : TokenUsage → Type
  | .borrow => ep.Resp a p
  | .consume | .spawn => (r : ep.Resp a p) × SessionHandle Tok (put (ep.transition.next a p r))

/-- Pack `(r, nextTok?)` into `ep.HandleRespFor Tok a put p u` without casts. -/
def _root_.PolyFunServer.Api.Endpoint.packHandleResp {A B : Type}
    (ep : Endpoint A B) (Tok : Type) {S_out : Type}
    (a : A) (put : B → S_out) (p : RequestSpec.Params ep.parts)
    (r : ep.Resp a p) (nextTok? : Option Tok) :
    (u : TokenUsage) → ep.HandleRespFor Tok a put p u
  | .borrow => r
  | .consume => ⟨r, ⟨nextTok?⟩⟩
  | .spawn => ⟨r, ⟨nextTok?⟩⟩

/-- `Transition`-driven response type for an evaluated `optic.focus s` result. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.HandleRespAux {A B : Type}
    (ep : Endpoint A B) (Tok : Type) {S_out : Type}
    (p : RequestSpec.Params ep.parts) : Option (A × (B → S_out)) → Type
  | none => PEmpty
  | some (a, put) => ep.HandleRespFor Tok a put p ep.transition.usage

/-- `Transition`-driven response type for invoking `ep` through `optic` at state `s`. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.HandleResp {S_in S_out A B : Type}
    (ep : Endpoint A B) (Tok : Type) (optic : StateOptic S_in S_out A B)
    (s : S_in) (p : RequestSpec.Params ep.parts) : Type :=
  ep.HandleRespAux Tok p (optic.focus s)

/-- Always-paired `(resp, nextHandle)` response type used by `callHandleRecover`. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.HandlePairAux {A B : Type}
    (ep : Endpoint A B) (Tok : Type) {S_out : Type}
    (p : RequestSpec.Params ep.parts) : Option (A × (B → S_out)) → Type
  | none => PEmpty
  | some (a, put) => (r : ep.Resp a p) × SessionHandle Tok (put (ep.transition.next a p r))

/-- Auxiliary worker for `Endpoint.callOpticHandleRecover`. -/
def _root_.PolyFunServer.Api.Endpoint.callOpticHandleRecoverAux
    {S_in S_out A B Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (pfx : List String) {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts) :
    (o : Option (A × (B → S_out))) → o.isSome = true →
    m (Except (err × Option Tok) (ep.HandlePairAux Tok p o))
  | none, hv => nomatch hv
  | some (a, _put), _ => do
    let (res, nextTok?) ← ep.callSession onAuth onDecode sessClient h.token a p pfx
    match res with
    | .error e => pure (.error (e, nextTok?))
    | .ok r => pure (.ok ⟨r, ⟨nextTok?⟩⟩)

/-- Invoke a mounted endpoint through `optic` on a `SessionHandle Tok s`, retaining any rotated
token in `.error (err, nextTok?)` on response decode failure. -/
def _root_.PolyFunServer.Api.Endpoint.callOpticHandleRecover
    {S_in S_out A B Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B) (optic : StateOptic S_in S_out A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) (hValid : (optic.focus s).isSome = true := by rfl) :
    m (Except (err × Option Tok) (ep.HandlePairAux Tok p (optic.focus s))) :=
  ep.callOpticHandleRecoverAux onAuth onDecode sessClient pfx h p (optic.focus s) hValid

/-- Invoke a single endpoint on a `SessionHandle Tok s`, preserving rotated tokens on decode
failure. -/
def _root_.PolyFunServer.Api.Endpoint.callHandleRecover
    {S_in S_out Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) :
    m (Except (err × Option Tok) (ep.HandlePairAux Tok p (StateOptic.id.focus s))) :=
  ep.callOpticHandleRecover StateOptic.id onAuth onDecode sessClient h p pfx rfl

/-- End-to-end `callHandleRecover` round-trip over `bearerServerMiddleware`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callHandleRecover_bearerServer_ok
    {S S_in S_out Tok TokErr err : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec S S) (ep : Endpoint S_in S_out) [hl : ep.Lawful]
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) [tokCodec.Lawful]
    (hDistinct : normalizeHeaderName cfg.newTokenHeader ≠ normalizeHeaderName cfg.authErrorHeader)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (srv : Handler m (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    {s : S_in} (h : SessionHandle Tok s) (newTok? : Option Tok)
    (p : RequestSpec.Params ep.parts) (resp : ep.Resp s p) (pfx : List String := [])
    (hNoAuth : lookupHeader (ep.encodeRequestWithPrefix pfx p).headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, h.token = some t → (tokCodec.toText t).toList.head? ≠ some ' ')
    (hNoErr : lookupHeader (ep.encodeResponse resp).headers cfg.authErrorHeader = none)
    (hNoTok : lookupHeader (ep.encodeResponse resp).headers cfg.newTokenHeader = none)
    (hnew : ep.transition.usage.mintsToken = true → newTok?.isSome = true)
    (hok : srv ⟨h.token, ep.encodeRequestWithPrefix pfx p⟩ =
      pure (.ok ⟨ep.encodeResponse resp, newTok?⟩)) :
    ep.callHandleRecover onAuth onDecode
        ((bearerClientMiddleware cfg tokCodec).apply
          ((bearerServerMiddleware api cfg tokCodec).apply srv)) h p pfx =
      pure (.ok ⟨resp, ⟨newTok?.or h.token⟩⟩) := by
  have hcall : ep.callSession onAuth onDecode
      ((bearerClientMiddleware cfg tokCodec).apply
        ((bearerServerMiddleware api cfg tokCodec).apply srv))
      h.token s p pfx = pure (.ok resp, newTok?.or h.token) := by
    apply ep.callSession_ok onAuth onDecode _ h.token newTok? s p resp pfx hnew
    rw [← Middleware.apply_andThen]
    exact bearerClient_apply_bearerServer_ok api cfg tokCodec hDistinct srv
      ⟨h.token, ep.encodeRequestWithPrefix pfx p⟩ ⟨ep.encodeResponse resp, newTok?⟩
      hNoAuth hNoLeadSp hNoErr hNoTok hok
  simp [Endpoint.callHandleRecover, Endpoint.callOpticHandleRecover,
    Endpoint.callOpticHandleRecoverAux, StateOptic.id, hcall]

/-- Auxiliary worker for `Endpoint.callOpticHandle` returning `HandleRespAux`. -/
def _root_.PolyFunServer.Api.Endpoint.callOpticHandleAux
    {S_in S_out A B Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (pfx : List String) {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts) :
    (o : Option (A × (B → S_out))) → o.isSome = true →
    ExceptT err m (ep.HandleRespAux Tok p o)
  | none, hv => nomatch hv
  | some (a, put), _ => do
    let (res, nextTok?) ← ep.callSession onAuth onDecode sessClient h.token a p pfx
    match res with
    | .error e => throw e
    | .ok r => pure (ep.packHandleResp Tok a put p r nextTok? ep.transition.usage)

/-- Invoke a mounted endpoint through `optic` in `ExceptT err m`, returning `ep.Resp` directly
on `.borrow` and `(r, nextHandle)` on `.consume`/`.spawn`.

Note: on response decode failure for `.consume`/`.spawn`, `ExceptT` throws `e` and drops the
rotated successor token; callers that must retain rotated tokens across decode errors should use
`Endpoint.callOpticHandleRecover` or `Endpoint.callHandleRecover`. -/
def _root_.PolyFunServer.Api.Endpoint.callOpticHandle
    {S_in S_out A B Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B) (optic : StateOptic S_in S_out A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) (hValid : (optic.focus s).isSome = true := by rfl) :
    ExceptT err m (ep.HandleResp Tok optic s p) :=
  ep.callOpticHandleAux onAuth onDecode sessClient pfx h p (optic.focus s) hValid

/-! ## Unified curried session clients (`ApiSpec` and `ApiGroup`) -/

/-- Curried, `Transition`-driven session HTTP client function type for a mounted endpoint `ep`. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.SessionClientT
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError)
    {S_in S_out A B : Type} (optic : StateOptic S_in S_out A B) (ep : Endpoint A B) : Type v :=
  ∀ {s : S_in}, SessionHandle Tok s →
    Endpoint.ParamHandlerT (WithFocus (optic.focus s) (ExceptT err m)) ep.parts
      (fun p ↦ ep.HandleRespAux Tok p (optic.focus s))

/-- Derive a curried, `Transition`-driven session client for a single mounted endpoint. -/
def _root_.PolyFunServer.Api.Endpoint.toSessionClientOfStateless
    {S_in S_out A B Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B) (optic : StateOptic S_in S_out A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (pfx : List String := []) : ep.SessionClientT m Tok err optic :=
  fun h ↦
    Endpoint.mkParam (m := WithFocus (optic.focus _) (ExceptT err m)) fun p hValid ↦
      ep.callOpticHandle optic onAuth onDecode sessClient h p pfx hValid

/-- Invoking a derived curried session client equals `Endpoint.callOpticHandle`. -/
theorem _root_.PolyFunServer.Api.Endpoint.invokeParam_toSessionClientOfStateless
    {S_in S_out A B Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B) (optic : StateOptic S_in S_out A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) (hValid : (optic.focus s).isSome = true := by rfl) :
    Endpoint.invokeParam
        (ep.toSessionClientOfStateless optic onAuth onDecode sessClient pfx h) p hValid =
      ep.callOpticHandle optic onAuth onDecode sessClient h p pfx hValid :=
  congrFun (Endpoint.invokeParam_mkParam _ p) hValid

/-- Derive a `MapAlt`-shaped unified session client tree using a polymorphic optic transformer. -/
def _root_.PolyFunServer.Api.ApiSpec.toSessionClientAux
    {P Q Tok err : Type} {m : Type → Type v} [Monad m]
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    ∀ {S_in S_out : Type} (api : ApiSpec S_in S_out)
      (tr : ∀ {A B : Type}, StateOptic S_in S_out A B → StateOptic P Q A B),
      List String →
      api.MapAlt fun o e ↦ Endpoint.SessionClientT m Tok err (tr o) e
  | _, _, .empty, _, _ => PUnit.unit
  | _, _, .ep e, tr, pfx =>
    e.toSessionClientOfStateless (tr StateOptic.id) onAuth onDecode sessClient pfx
  | _, _, .alt l r, tr, pfx =>
    ⟨l.toSessionClientAux onAuth onDecode sessClient tr pfx,
     r.toSessionClientAux onAuth onDecode sessClient tr pfx⟩
  | _, _, .prefixPath segs inner, tr, pfx =>
    inner.toSessionClientAux onAuth onDecode sessClient tr (pfx ++ segs)
  | _, _, .focusOptic p u _ inner, tr, pfx =>
    inner.toSessionClientAux onAuth onDecode sessClient
      (fun o ↦ tr (StateOptic.comp (StateOptic.ofPair p u) o)) pfx
  | _, _, .focus p u inner, tr, pfx =>
    inner.toSessionClientAux onAuth onDecode sessClient
      (fun o ↦ tr (StateOptic.comp (StateOptic.ofPair p u) o)) pfx

/-- Derive a `MapAlt`-shaped unified session client tree from a `StatelessF` handler.
Requires `api.borrowSafe = true` so `.borrow` endpoints cannot silently mutate state behind an
unchanged `SessionHandle Tok s`. -/
def _root_.PolyFunServer.Api.ApiSpec.toSessionClientOfStateless
    {S_in S_out Tok err : Type} {m : Type → Type v} [Monad m]
    (api : ApiSpec S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (_hb : api.borrowSafe = true := by decide) :
    api.MapAlt (Endpoint.SessionClientT m Tok err) :=
  api.toSessionClientAux onAuth onDecode sessClient id []

/-- Named unified session HTTP client record for a route group `g`.

Note: on response decode failure for `.consume`/`.spawn` routes, `ExceptT` drops any rotated
successor token; use `Endpoint.callOpticHandleRecover` / `Endpoint.callHandleRecover` when
token recovery across decode failures is required. -/
abbrev _root_.PolyFunServer.Api.ApiGroup.SessionClient {G : Type 1} {S_in S_out : Type}
    [inst : ApiGroup.{v} G S_in S_out]
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError) (g : G) : Type v :=
  inst.Record g (Endpoint.SessionClientT m Tok err)

/-- Derive a named `ApiGroup.SessionClient` from a `StatelessF` handler in `ExceptT err m`.
Requires `(HasApiSpec.toApiSpec g).borrowSafe = true` (declare route groups as `abbrev`). -/
def _root_.PolyFunServer.Api.ApiGroup.toSessionClientOfStateless
    {G : Type 1} {S_in S_out Tok err : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (hb : (HasApiSpec.toApiSpec g).borrowSafe = true := by decide) :
    ApiGroup.SessionClient m Tok err g :=
  inst.ofAlt ((HasApiSpec.toApiSpec g).toSessionClientOfStateless onAuth onDecode sessClient hb)

/-- Derive a named `ApiGroup.SessionClient` from a wire handler in `ExceptT err m`. -/
def _root_.PolyFunServer.Api.ApiGroup.toSessionClientWith
    {G : Type 1} {S_in S_out Tok err : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (hb : (HasApiSpec.toApiSpec g).borrowSafe = true := by decide) :
    ApiGroup.SessionClient m Tok err g :=
  ApiGroup.toSessionClientOfStateless g onAuth onDecode
    ((bearerClientMiddleware cfg tokCodec).apply wire) hb

/-- Derive a named `ApiGroup.SessionClient` from a pure `Handler m (HttpWire HttpBody)` using
`SessionClientError`. -/
def _root_.PolyFunServer.Api.ApiGroup.toSessionClient
    {G : Type 1} {S_in S_out Tok : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody))
    (hb : (HasApiSpec.toApiSpec g).borrowSafe = true := by decide) :
    ApiGroup.SessionClient m Tok SessionClientError g :=
  ApiGroup.toSessionClientWith g cfg tokCodec SessionClientError.auth SessionClientError.decode
    (wire.mapTarget ExceptT.lift) hb

/-! ## Flat public client and unified `ServiceClient` -/

/-- Derive the parameterized `ExceptT err m` client function for a stateless endpoint `ep`. -/
@[inline] def callPublicParam {err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint PUnit PUnit) (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody)) (pfx : List String) :
    Endpoint.ParamHandlerT (ExceptT err m) ep.parts (ep.Resp PUnit.unit) :=
  Endpoint.mkParam (m := ExceptT err m) fun p ↦ do
    let resp ← wire (ep.encodeRequestWithPrefix pfx p)
    match ep.decodeResponse PUnit.unit p resp with
    | .ok val => pure val
    | .error e => throw (onDecode resp.status e)

/-- Auxiliary worker deriving a flat public-endpoint handler in `ExceptT err m`. -/
def _root_.PolyFunServer.Api.Endpoint.callPublicAux {err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint PUnit PUnit)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (pfx : List String) : (cp : CtxPass PUnit) → Endpoint.HandlerT.aux (ExceptT err m) ep cp
  | .elide _ => callPublicParam ep onDecode wire pfx
  | .pass => fun _ ↦ callPublicParam ep onDecode wire pfx

/-- Derive a flat `ExceptT err m` client function for a stateless endpoint `ep`. -/
def _root_.PolyFunServer.Api.Endpoint.callPublic {err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint PUnit PUnit)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (pfx : List String := []) : ep.HandlerT (ExceptT err m) :=
  ep.callPublicAux onDecode wire pfx ep.ctxPass

/-- Derive a flat public-API `ServerT (ExceptT err m)` client tree (no double `Except`). -/
def _root_.PolyFunServer.Api.ApiSpec.toPublicClientAux {err : Type}
    {m : Type → Type v} [Monad m]
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody)) :
    (api : ApiSpec PUnit PUnit) → (pfx : List String) →
    (hff : api.isFocusFree = true := by rfl) → api.ServerT (ExceptT err m)
  | .empty, _, _ => PUnit.unit
  | .ep e, pfx, _ => e.callPublic onDecode wire pfx
  | .alt l r, pfx, hff => by
    simp only [ApiSpec.isFocusFree, Bool.and_eq_true] at hff
    exact ⟨l.toPublicClientAux onDecode wire pfx hff.1,
           r.toPublicClientAux onDecode wire pfx hff.2⟩
  | .prefixPath segs inner, pfx, hff => inner.toPublicClientAux onDecode wire (pfx ++ segs) hff
  | .focusOptic _ _ _ _, _, hff | .focus _ _ _, _, hff => by simp [ApiSpec.isFocusFree] at hff

/-- Derive a named flat public client record `ApiGroup.Server (ExceptT err m) g`.
Declare `g` as `abbrev` so the default `hff := by rfl` proof reduces automatically. -/
def _root_.PolyFunServer.Api.ApiGroup.toPublicClient
    {G : Type 1} {err : Type} [inst : ApiGroup.{v} G PUnit PUnit]
    {m : Type → Type v} [Monad m]
    (g : G) (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec g).isFocusFree = true := by rfl) :
    ApiGroup.Server (ExceptT err m) g :=
  inst.ofAlt ((HasApiSpec.toApiSpec g).toPublicClientAux onDecode wire [] hff)

/-- Unified typed HTTP client pairing a flat public client and a state-tracked session client
over a shared wire handler.

Note: `session` throws in `ExceptT err m` and drops rotated successor tokens on decode failure
for `.consume`/`.spawn` endpoints; use `Endpoint.callOpticHandleRecover` /
`Endpoint.callHandleRecover` when rotated-token recovery on decode errors is required. -/
structure ServiceClient (m : Type → Type v) (Tok err : Type)
    {G₁ G₂ : Type 1} {S : Type}
    [inst₁ : ApiGroup.{v} G₁ PUnit PUnit] [inst₂ : ApiGroup.{v} G₂ S S]
    (pubRoutes : G₁) (sessRoutes : G₂) : Type v where
  /-- Flat public-route client record returning `ExceptT err m`. -/
  pub : ApiGroup.Server (ExceptT err m) pubRoutes
  /-- State-tracked, `Transition`-driven session-route client record. -/
  session : ApiGroup.SessionClient m Tok err sessRoutes

namespace ServiceClient

/-- Construct a `ServiceClient` from named public and session `ApiGroup`s and a wire handler in
`ExceptT err m`. Declare `pubRoutes` and `sessRoutes` as `abbrev` so the default `hff` and `hb`
proofs reduce automatically. -/
def ofGroups {G₁ G₂ : Type 1} {S Tok err : Type}
    [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S]
    {m : Type → Type v} [Monad m]
    (pubRoutes : G₁) (sessRoutes : G₂)
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by rfl)
    (hb : (HasApiSpec.toApiSpec sessRoutes).borrowSafe = true := by decide) :
    ServiceClient m Tok err pubRoutes sessRoutes where
  pub := ApiGroup.toPublicClient pubRoutes onDecode wire hff
  session := ApiGroup.toSessionClientWith sessRoutes cfg tokCodec onAuth onDecode wire hb

/-- Construct a `ServiceClient` from a pure `Handler m (HttpWire HttpBody)` using
`SessionClientError`. Declare `pubRoutes` and `sessRoutes` as `abbrev` so the default `hff` and
`hb` proofs reduce automatically. -/
def ofPureWire {G₁ G₂ : Type 1} {S Tok : Type}
    [ApiGroup.{v} G₁ PUnit PUnit] [ApiGroup.{v} G₂ S S]
    {m : Type → Type v} [Monad m]
    (pubRoutes : G₁) (sessRoutes : G₂)
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody))
    (hff : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by rfl)
    (hb : (HasApiSpec.toApiSpec sessRoutes).borrowSafe = true := by decide) :
    ServiceClient m Tok SessionClientError pubRoutes sessRoutes :=
  ofGroups pubRoutes sessRoutes cfg tokCodec SessionClientError.auth SessionClientError.decode
    (wire.mapTarget ExceptT.lift) hff hb

end ServiceClient

end PolyFunServer.Auth
