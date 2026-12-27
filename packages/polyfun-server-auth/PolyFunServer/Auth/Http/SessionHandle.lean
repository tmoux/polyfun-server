module

public import PolyFunServer.Auth.Http.SessionClient

/-!
# Compile-time state-tracked session client handles (`SessionHandle`)

Tracks the statically expected protocol state of an opaque wire token in client code with
zero call-site guard annotations:

* `SessionHandle Tok s`: wraps `token : Option Tok` at statically known state `s`.
* `Endpoint.callHandle`: checks `hValid : (ep.guard.check s).isSome = true := by rfl`,
  computes the guard context automatically from `(ep, s)`, and returns the typed response paired
  with a `SessionHandle Tok (ep.next ...)` carrying the rotated token.
* `Endpoint.callHandleRecover`: preserves any rotated token returned by the server as
  `Except (err × Option Tok) _` even if response decoding fails after a `.consume` transition
  burned the old token.
* `Endpoint.callBorrowHandle`: read-only specialization requiring `ep.usage c p = .borrow`
  (preventing accidental use on `.consume` or `.spawn` endpoints).
* `Endpoint.callHandle_bearerServer_ok`: end-to-end round-trip law over `bearerServerMiddleware`.
* `Endpoint.HandleClientT`, `Endpoint.HandleClientFlatT`, `ApiGroup.HandleClient`,
  `ApiGroup.HandleClientFlat`, `ApiGroup.toHandleClientWith`, `ApiGroup.toHandleClient`,
  `ApiGroup.toHandleClientFlat`: named record-backed state-tracked client bundles.

Note: Lean values are non-linear, so client code could still reuse an old `SessionHandle` value
at runtime (the server enforces revocation and replay rejection), and `SessionHandle.ofToken`
trusts the caller's state annotation.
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

/-- Helper computing the `(response, nextHandle)` sigma type from an already-evaluated
`ep.guard.check s` result, keeping proof arguments out of the return type. -/
abbrev _root_.PolyFunServer.Api.Endpoint.HandleRespAux {S_in S_out : Type}
    (ep : Endpoint S_in S_out) (Tok : Type) (s : S_in) (p : RequestSpec.Params ep.parts) :
    (o : Option ep.guard.Ctx) → ep.guard.check s = o → Type
  | none, _ => PEmpty
  | some c, hc => (r : ep.Resp c p) × SessionHandle Tok (ep.next s c hc p r)

/-- Response-and-next-handle type for invoking `ep` at state `s` with parameters `p`. -/
abbrev _root_.PolyFunServer.Api.Endpoint.HandleResp {S_in S_out : Type}
    (ep : Endpoint S_in S_out) (Tok : Type) (s : S_in) (p : RequestSpec.Params ep.parts) :
    Type :=
  ep.HandleRespAux Tok s p (ep.guard.check s) rfl

/-- Helper computing the response type of a `.borrow` endpoint from `ep.guard.check s`. -/
abbrev _root_.PolyFunServer.Api.Endpoint.BorrowRespAux {S_in S_out : Type}
    (ep : Endpoint S_in S_out) (p : RequestSpec.Params ep.parts) :
    Option ep.guard.Ctx → Type
  | none => PEmpty
  | some c => ep.Resp c p

/-- Response type for invoking a `.borrow` endpoint `ep` at state `s` with parameters `p`. -/
abbrev _root_.PolyFunServer.Api.Endpoint.BorrowResp {S_in S_out : Type}
    (ep : Endpoint S_in S_out) (s : S_in) (p : RequestSpec.Params ep.parts) : Type :=
  ep.BorrowRespAux p (ep.guard.check s)

/-- Auxiliary worker for `Endpoint.callHandleRecover` dispatching on `ep.guard.check s`. -/
def _root_.PolyFunServer.Api.Endpoint.callHandleRecoverAux {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts) :
    (o : Option ep.guard.Ctx) → (ho : ep.guard.check s = o) → o.isSome = true →
    m (Except (err × Option Tok) (ep.HandleRespAux Tok s p o ho))
  | none, _, hv => nomatch hv
  | some c, _, _ => do
    let (res, nextTok?) ← ep.callSession onAuth onDecode sessClient h.token c p
    match res with
    | .error e => pure (.error (e, nextTok?))
    | .ok r => pure (.ok ⟨r, ⟨nextTok?⟩⟩)

/-- Invoke a stateful endpoint on a `SessionHandle Tok s`, preserving any rotated token returned
by the server in `.error (err, nextTok?)` even if response decoding fails after a `.consume`
burn. -/
def _root_.PolyFunServer.Api.Endpoint.callHandleRecover {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s)
    (p : RequestSpec.Params ep.parts)
    (hValid : (ep.guard.check s).isSome = true := by rfl) :
    m (Except (err × Option Tok) (ep.HandleResp Tok s p)) :=
  ep.callHandleRecoverAux onAuth onDecode sessClient h p (ep.guard.check s) rfl hValid

/-- Invoke a stateful endpoint using a compile-time state-tracked `SessionHandle Tok s`.
Checks `hValid : (ep.guard.check s).isSome = true` (discharged automatically by `rfl` on concrete
states with no explicit `(c := ...)` annotation) and returns the typed response paired with a
successor handle at `ep.next`. Use `Endpoint.callHandleRecover` when post-burn recovery across
decode errors is required. -/
def _root_.PolyFunServer.Api.Endpoint.callHandle {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s)
    (p : RequestSpec.Params ep.parts)
    (hValid : (ep.guard.check s).isSome = true := by rfl) :
    m (Except err (ep.HandleResp Tok s p)) :=
  (·.mapError Prod.fst) <$> ep.callHandleRecover onAuth onDecode sessClient h p hValid

/-- Auxiliary worker for `Endpoint.callBorrowHandle` dispatching on `ep.guard.check s`. -/
def _root_.PolyFunServer.Api.Endpoint.callBorrowHandleAux {S Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S S)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S} (h : SessionHandle Tok s) (p : RequestSpec.Params ep.parts) :
    (o : Option ep.guard.Ctx) →
    o.map (fun c ↦ ep.usage c p) = some .borrow →
    m (Except err (ep.BorrowRespAux p o))
  | none, hb => nomatch hb
  | some c, _ => do
    let (res, _) ← ep.callSession onAuth onDecode sessClient h.token c p
    pure res

/-- Invoke a strictly read-only (`.borrow`) endpoint on a `SessionHandle Tok s` without changing
the handle's statically tracked state. Rejects `.consume` and `.spawn` endpoints at compile time
via `hBorrow`. Any server-emitted rotated token header (if present) is ignored. -/
def _root_.PolyFunServer.Api.Endpoint.callBorrowHandle {S Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S S)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S} (h : SessionHandle Tok s)
    (p : RequestSpec.Params ep.parts)
    (hBorrow : (ep.guard.check s).map (fun c ↦ ep.usage c p) = some .borrow := by rfl) :
    m (Except err (ep.BorrowResp s p)) :=
  ep.callBorrowHandleAux onAuth onDecode sessClient h p (ep.guard.check s) hBorrow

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
    (c : ep.guard.Ctx) (hc : ep.guard.check s = some c)
    (p : RequestSpec.Params ep.parts) (resp : ep.Resp c p)
    (hNoAuth : lookupHeader (ep.encodeRequest p).headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, h.token = some t → (tokCodec.toText t).toList.head? ≠ some ' ')
    (hNoErr : lookupHeader (ep.encodeResponse resp).headers cfg.authErrorHeader = none)
    (hNoTok : lookupHeader (ep.encodeResponse resp).headers cfg.newTokenHeader = none)
    (hok : srv ⟨h.token, ep.encodeRequest p⟩ = pure (.ok ⟨ep.encodeResponse resp, newTok?⟩)) :
    ep.callHandleRecoverAux onAuth onDecode
        ((bearerClientMiddleware cfg tokCodec).apply
          ((bearerServerMiddleware api cfg tokCodec).apply srv))
        h p (some c) hc rfl =
      pure (.ok ⟨resp, ⟨newTok?.or h.token⟩⟩) := by
  have hcall : ep.callSession onAuth onDecode
      ((bearerClientMiddleware cfg tokCodec).apply
        ((bearerServerMiddleware api cfg tokCodec).apply srv))
      h.token c p = pure (.ok resp, newTok?.or h.token) := by
    apply ep.callSession_ok onAuth onDecode _ h.token newTok? c p resp
    rw [← Middleware.apply_andThen]
    exact bearerClient_apply_bearerServer_ok api cfg tokCodec hDistinct srv
      ⟨h.token, ep.encodeRequest p⟩ ⟨ep.encodeResponse resp, newTok?⟩
      hNoAuth hNoLeadSp hNoErr hNoTok hok
  simp [Endpoint.callHandleRecoverAux, hcall]

/-- State-tracked client function type for a single endpoint `ep` operating on
`SessionHandle Tok s` with zero call-site guard annotations. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.HandleClientT {S_in S_out : Type}
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError)
    (ep : Endpoint S_in S_out) : Type v :=
  ∀ {s : S_in} (_ : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (_ : (ep.guard.check s).isSome = true := by rfl),
    m (Except err (ep.HandleResp Tok s p))

/-- Flattened state-tracked client function type returning `ExceptT err m` directly (avoiding
double `Except err` wrapping when the wire handler runs in `ExceptT err m`). Note: decode failures
drop any rotated token returned by the server; use `Endpoint.callHandleRecover` when post-burn
recovery is required. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.HandleClientFlatT {S_in S_out : Type}
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError)
    (ep : Endpoint S_in S_out) : Type v :=
  ∀ {s : S_in} (_ : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    (_ : (ep.guard.check s).isSome = true := by rfl),
    ExceptT err m (ep.HandleResp Tok s p)

/-- Named state-tracked client record for a route group `g`. Note: decode failures drop any rotated
token returned by the server; use `Endpoint.callHandleRecover` for post-burn recovery. -/
abbrev _root_.PolyFunServer.Api.ApiGroup.HandleClient {G : Type 1} {S_in S_out : Type}
    [inst : ApiGroup.{v} G S_in S_out]
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError) (g : G) : Type v :=
  inst.Record g (Endpoint.HandleClientT m Tok err)

/-- Named flattened state-tracked client record returning `ExceptT err m` directly. Note: decode
failures drop any rotated token returned by the server; use `Endpoint.callHandleRecover` for
post-burn recovery. -/
abbrev _root_.PolyFunServer.Api.ApiGroup.HandleClientFlat {G : Type 1} {S_in S_out : Type}
    [inst : ApiGroup.{v} G S_in S_out]
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError) (g : G) : Type v :=
  inst.Record g (Endpoint.HandleClientFlatT m Tok err)

/-- Derive a `MapAlt`-shaped state-tracked client tree from a `StatelessF` client handler. -/
def _root_.PolyFunServer.Api.ApiSpec.toHandleClientOfStateless
    {S_in S_out Tok err : Type} {m : Type → Type v} [Monad m]
    (api : ApiSpec S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    api.MapAlt (Endpoint.HandleClientT m Tok err) :=
  match api with
  | .empty => PUnit.unit
  | .endpoint ep => fun h p hValid ↦ ep.callHandle onAuth onDecode sessClient h p hValid
  | .alt l r =>
    ⟨l.toHandleClientOfStateless onAuth onDecode sessClient,
     r.toHandleClientOfStateless onAuth onDecode sessClient⟩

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
  match api with
  | .empty => PUnit.unit
  | .endpoint ep => fun h p hValid ↦ do
    match ← ep.callHandle onAuth onDecode sessClient h p hValid with
    | .error e => throw e
    | .ok res => pure res
  | .alt l r =>
    ⟨l.toHandleClientFlatOfStateless onAuth onDecode sessClient,
     r.toHandleClientFlatOfStateless onAuth onDecode sessClient⟩

/-- Derive a named `ApiGroup.HandleClient` from a wire handler with custom error mappers. Note:
decode failures drop any rotated token returned by the server; use `Endpoint.callHandleRecover`
for post-burn recovery. -/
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

/-- Derive a named flattened `ApiGroup.HandleClientFlat` from a wire handler in `ExceptT err m`,
eliminating double `Except err` wrapping at call sites. Note: decode failures drop any rotated
token returned by the server; use `Endpoint.callHandleRecover` for post-burn recovery. -/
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

/-- Derive a named `ApiGroup.HandleClient` using `SessionClientError`. Note: decode failures drop
any rotated token returned by the server; use `Endpoint.callHandleRecover` for post-burn
recovery. -/
def _root_.PolyFunServer.Api.ApiGroup.toHandleClient
    {G : Type 1} {S_in S_out Tok : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody)) :
    ApiGroup.HandleClient m Tok SessionClientError g :=
  ApiGroup.toHandleClientWith g cfg tokCodec SessionClientError.auth SessionClientError.decode wire

end PolyFunServer.Auth
