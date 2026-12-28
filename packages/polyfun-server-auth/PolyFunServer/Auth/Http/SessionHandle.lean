module

public import PolyFunServer.Auth.Http.SessionClient

/-!
# Compile-time state-tracked session client handles (`SessionHandle`)

Tracks the statically expected protocol state of an opaque wire token in client code through
composed `StateOptic`s with zero proof obligations in `HandleResp`:

* `SessionHandle Tok s`: wraps `token : Option Tok` at statically known state `s`.
* `Endpoint.callOpticHandle` / `Endpoint.callOpticHandleRecover`: focuses outer state `s` via
  `optic : StateOptic S_in S_out A B`, checks `hValid : (optic.focus s).isSome = true := by rfl`,
  and returns `(resp, SessionHandle Tok (put (ep.transition.next a p r)))`.
* `Endpoint.callHandle` / `Endpoint.callHandleRecover`: single-endpoint specializations with
  `StateOptic.id`.
* `Endpoint.callBorrowHandle`: read-only specialization requiring `ep.transition.usage = .borrow`
  and returning `m (Except err (ep.Resp s p))`.
* `ApiGroup.HandleClient`, `ApiGroup.HandleClientFlat`, `ApiGroup.toHandleClientWith`,
  `ApiGroup.toHandleClient`, `ApiGroup.toHandleClientFlat`: named state-tracked client bundles.
-/

@[expose] public section

namespace PolyFunServer.Auth

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api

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

/-- Helper computing the `(response, nextHandle)` sigma type from an evaluated
`optic.focus s` result with no proof arguments in the return type. -/
abbrev _root_.PolyFunServer.Api.Endpoint.HandleRespAux {A B : Type}
    (ep : Endpoint A B) (Tok : Type) {S_out : Type}
    (p : RequestSpec.Params ep.parts) : Option (A × (B → S_out)) → Type
  | none => PEmpty
  | some (a, put) => (r : ep.Resp a p) × SessionHandle Tok (put (ep.transition.next a p r))

/-- Response-and-next-handle type for invoking `ep` through `optic` at state `s`. -/
abbrev _root_.PolyFunServer.Api.Endpoint.HandleResp {S_in S_out A B : Type}
    (ep : Endpoint A B) (Tok : Type) (optic : StateOptic S_in S_out A B)
    (s : S_in) (p : RequestSpec.Params ep.parts) : Type :=
  ep.HandleRespAux Tok p (optic.focus s)

/-- Auxiliary worker for `Endpoint.callOpticHandleRecover` dispatching on `optic.focus s`. -/
def _root_.PolyFunServer.Api.Endpoint.callOpticHandleRecoverAux
    {S_in S_out A B Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (pfx : List String) {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts) :
    (o : Option (A × (B → S_out))) → o.isSome = true →
    m (Except (err × Option Tok) (ep.HandleRespAux Tok p o))
  | none, hv => nomatch hv
  | some (a, _put), _ => do
    let (res, nextTok?) ← ep.callSession onAuth onDecode sessClient h.token a p pfx
    match res with
    | .error e => pure (.error (e, nextTok?))
    | .ok r => pure (.ok ⟨r, ⟨nextTok?⟩⟩)

/-- Invoke a mounted endpoint through `optic` on a `SessionHandle Tok s`, preserving any rotated
token returned by the server in `.error (err, nextTok?)` even if response decoding fails. -/
def _root_.PolyFunServer.Api.Endpoint.callOpticHandleRecover
    {S_in S_out A B Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B) (optic : StateOptic S_in S_out A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) (hValid : (optic.focus s).isSome = true := by rfl) :
    m (Except (err × Option Tok) (ep.HandleResp Tok optic s p)) :=
  ep.callOpticHandleRecoverAux onAuth onDecode sessClient pfx h p (optic.focus s) hValid

/-- Invoke a mounted endpoint through `optic` on a `SessionHandle Tok s`, returning the typed
response paired with a successor handle. -/
def _root_.PolyFunServer.Api.Endpoint.callOpticHandle
    {S_in S_out A B Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint A B) (optic : StateOptic S_in S_out A B)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) (hValid : (optic.focus s).isSome = true := by rfl) :
    m (Except err (ep.HandleResp Tok optic s p)) :=
  (·.mapError Prod.fst) <$>
    ep.callOpticHandleRecover optic onAuth onDecode sessClient h p pfx hValid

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
    m (Except (err × Option Tok) (ep.HandleResp Tok StateOptic.id s p)) :=
  ep.callOpticHandleRecover StateOptic.id onAuth onDecode sessClient h p pfx rfl

/-- Invoke a single endpoint using a compile-time state-tracked `SessionHandle Tok s`. -/
def _root_.PolyFunServer.Api.Endpoint.callHandle
    {S_in S_out Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) :
    m (Except err (ep.HandleResp Tok StateOptic.id s p)) :=
  (·.mapError Prod.fst) <$> ep.callHandleRecover onAuth onDecode sessClient h p pfx

/-- Invoke a strictly read-only (`.borrow`) endpoint on a `SessionHandle Tok s` without changing
the handle's statically tracked state. Rejects `.consume` and `.spawn` endpoints at compile time
via `hBorrow`. -/
def _root_.PolyFunServer.Api.Endpoint.callBorrowHandle {S Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S S)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (pfx : List String := []) (hBorrow : ep.transition.usage = .borrow := by rfl) :
    m (Except err (ep.Resp s p)) := do
  let _ := hBorrow
  let (res, _) ← ep.callSession onAuth onDecode sessClient h.token s p pfx
  pure res

/-- **End-to-end `SessionHandle` round-trip over `bearerServerMiddleware`.** -/
theorem _root_.PolyFunServer.Api.Endpoint.callHandle_bearerServer_ok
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
    (hok : srv ⟨h.token, ep.encodeRequestWithPrefix pfx p⟩ =
      pure (.ok ⟨ep.encodeResponse resp, newTok?⟩)) :
    ep.callHandleRecover onAuth onDecode
        ((bearerClientMiddleware cfg tokCodec).apply
          ((bearerServerMiddleware api cfg tokCodec).apply srv))
        h p pfx =
      pure (.ok ⟨resp, ⟨newTok?.or h.token⟩⟩) := by
  have hcall : ep.callSession onAuth onDecode
      ((bearerClientMiddleware cfg tokCodec).apply
        ((bearerServerMiddleware api cfg tokCodec).apply srv))
      h.token s p pfx = pure (.ok resp, newTok?.or h.token) := by
    apply ep.callSession_ok onAuth onDecode _ h.token newTok? s p resp pfx
    rw [← Middleware.apply_andThen]
    exact bearerClient_apply_bearerServer_ok api cfg tokCodec hDistinct srv
      ⟨h.token, ep.encodeRequestWithPrefix pfx p⟩ ⟨ep.encodeResponse resp, newTok?⟩
      hNoAuth hNoLeadSp hNoErr hNoTok hok
  simp [Endpoint.callHandleRecover, Endpoint.callOpticHandleRecover,
    Endpoint.callOpticHandleRecoverAux, StateOptic.id, hcall]

/-- Optic-indexed state-tracked client function type for a mounted endpoint `ep`. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.HandleClientT
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError)
    {S_in S_out A B : Type} (optic : StateOptic S_in S_out A B) (ep : Endpoint A B) : Type v :=
  ∀ {s : S_in} (_ : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (_ : (optic.focus s).isSome = true := by rfl),
    m (Except err (ep.HandleRespAux Tok p (optic.focus s)))

/-- Flattened optic-indexed state-tracked client function type returning `ExceptT err m`. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.HandleClientFlatT
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError)
    {S_in S_out A B : Type} (optic : StateOptic S_in S_out A B) (ep : Endpoint A B) : Type v :=
  ∀ {s : S_in} (_ : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (_ : (optic.focus s).isSome = true := by rfl),
    ExceptT err m (ep.HandleRespAux Tok p (optic.focus s))

/-- Named state-tracked client record for a route group `g`. -/
abbrev _root_.PolyFunServer.Api.ApiGroup.HandleClient {G : Type 1} {S_in S_out : Type}
    [inst : ApiGroup.{v} G S_in S_out]
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError) (g : G) : Type v :=
  inst.Record g (Endpoint.HandleClientT m Tok err)

/-- Named flattened state-tracked client record returning `ExceptT err m` directly. -/
abbrev _root_.PolyFunServer.Api.ApiGroup.HandleClientFlat {G : Type 1} {S_in S_out : Type}
    [inst : ApiGroup.{v} G S_in S_out]
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError) (g : G) : Type v :=
  inst.Record g (Endpoint.HandleClientFlatT m Tok err)

/-- Derive a `MapAlt`-shaped state-tracked client tree using a polymorphic optic transformer
`tr` so nested `focusOptic` / `focus` nodes compose definitionally with `MapAlt`. -/
def _root_.PolyFunServer.Api.ApiSpec.toHandleClientAux
    {P Q Tok err : Type} {m : Type → Type v} [Monad m]
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    ∀ {S_in S_out : Type} (api : ApiSpec S_in S_out)
      (tr : ∀ {A B : Type}, StateOptic S_in S_out A B → StateOptic P Q A B),
      List String →
      api.MapAlt fun o e ↦ Endpoint.HandleClientT m Tok err (tr o) e
  | _, _, .empty, _, _ => PUnit.unit
  | _, _, .ep e, tr, pfx => fun h p hValid ↦
    e.callOpticHandle (tr StateOptic.id) onAuth onDecode sessClient h p pfx hValid
  | _, _, .alt l r, tr, pfx =>
    ⟨l.toHandleClientAux onAuth onDecode sessClient tr pfx,
     r.toHandleClientAux onAuth onDecode sessClient tr pfx⟩
  | _, _, .prefixPath segs inner, tr, pfx =>
    inner.toHandleClientAux onAuth onDecode sessClient tr (pfx ++ segs)
  | _, _, .focusOptic p u _ inner, tr, pfx =>
    inner.toHandleClientAux onAuth onDecode sessClient
      (fun o ↦ tr (StateOptic.comp (StateOptic.ofPair p u) o)) pfx
  | _, _, .focus p u inner, tr, pfx =>
    inner.toHandleClientAux onAuth onDecode sessClient
      (fun o ↦ tr (StateOptic.comp (StateOptic.ofPair p u) o)) pfx

/-- Derive a `MapAlt`-shaped state-tracked client tree from a `StatelessF` client handler. -/
def _root_.PolyFunServer.Api.ApiSpec.toHandleClientOfStateless
    {S_in S_out Tok err : Type} {m : Type → Type v} [Monad m]
    (api : ApiSpec S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    api.MapAlt (Endpoint.HandleClientT m Tok err) :=
  api.toHandleClientAux onAuth onDecode sessClient id []

/-- Derive a `MapAlt`-shaped flattened state-tracked client tree using a polymorphic optic
transformer `tr`. -/
def _root_.PolyFunServer.Api.ApiSpec.toHandleClientFlatAux
    {P Q Tok err : Type} {m : Type → Type v} [Monad m]
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    ∀ {S_in S_out : Type} (api : ApiSpec S_in S_out)
      (tr : ∀ {A B : Type}, StateOptic S_in S_out A B → StateOptic P Q A B),
      List String →
      api.MapAlt fun o e ↦ Endpoint.HandleClientFlatT m Tok err (tr o) e
  | _, _, .empty, _, _ => PUnit.unit
  | _, _, .ep e, tr, pfx => fun h p hValid ↦ do
    match ← e.callOpticHandle (tr StateOptic.id) onAuth onDecode sessClient h p pfx hValid with
    | .error errVal => throw errVal
    | .ok res => pure res
  | _, _, .alt l r, tr, pfx =>
    ⟨l.toHandleClientFlatAux onAuth onDecode sessClient tr pfx,
     r.toHandleClientFlatAux onAuth onDecode sessClient tr pfx⟩
  | _, _, .prefixPath segs inner, tr, pfx =>
    inner.toHandleClientFlatAux onAuth onDecode sessClient tr (pfx ++ segs)
  | _, _, .focusOptic p u _ inner, tr, pfx =>
    inner.toHandleClientFlatAux onAuth onDecode sessClient
      (fun o ↦ tr (StateOptic.comp (StateOptic.ofPair p u) o)) pfx
  | _, _, .focus p u inner, tr, pfx =>
    inner.toHandleClientFlatAux onAuth onDecode sessClient
      (fun o ↦ tr (StateOptic.comp (StateOptic.ofPair p u) o)) pfx

/-- Derive a `MapAlt`-shaped flattened state-tracked client tree from a `StatelessF` handler in
`ExceptT err m`. -/
def _root_.PolyFunServer.Api.ApiSpec.toHandleClientFlatOfStateless
    {S_in S_out Tok err : Type} {m : Type → Type v} [Monad m]
    (api : ApiSpec S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler (ExceptT err m)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    api.MapAlt (Endpoint.HandleClientFlatT m Tok err) :=
  api.toHandleClientFlatAux onAuth onDecode sessClient id []

/-- Derive a named `ApiGroup.HandleClient` from a wire handler with custom error mappers. -/
def _root_.PolyFunServer.Api.ApiGroup.toHandleClientWith
    {G : Type 1} {S_in S_out Tok err : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler m (HttpWire HttpBody)) :
    ApiGroup.HandleClient m Tok err g :=
  inst.ofAlt ((HasApiSpec.toApiSpec g).toHandleClientOfStateless onAuth onDecode
    ((bearerClientMiddleware cfg tokCodec).apply wire))

/-- Derive a named flattened `ApiGroup.HandleClientFlat` from a wire handler in `ExceptT err m`. -/
def _root_.PolyFunServer.Api.ApiGroup.toHandleClientFlat
    {G : Type 1} {S_in S_out Tok err : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody)) :
    ApiGroup.HandleClientFlat m Tok err g :=
  inst.ofAlt ((HasApiSpec.toApiSpec g).toHandleClientFlatOfStateless onAuth onDecode
    ((bearerClientMiddleware cfg tokCodec).apply wire))

/-- Derive a named `ApiGroup.HandleClient` using `SessionClientError`. -/
def _root_.PolyFunServer.Api.ApiGroup.toHandleClient
    {G : Type 1} {S_in S_out Tok : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody)) :
    ApiGroup.HandleClient m Tok SessionClientError g :=
  ApiGroup.toHandleClientWith g cfg tokCodec SessionClientError.auth SessionClientError.decode wire

end PolyFunServer.Auth
