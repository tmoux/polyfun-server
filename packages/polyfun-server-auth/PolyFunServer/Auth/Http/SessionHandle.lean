module

public import PolyFunServer.Auth.Http.SessionClient

/-!
# Compile-time state-tracked session client handles (`SessionHandle`)

Tracks the statically expected protocol state of an opaque wire token in client code:

* `SessionHandle Tok s`: wraps `token : Option Tok` at statically known state `s`.
* `Endpoint.callHandle`: enforces `hc : ep.guard.check s = some c` at compile time and
  returns the response paired with a `SessionHandle Tok (ep.next s c hc p r)` carrying
  the rotated token automatically.
* `Endpoint.callBorrowHandle`: read-only specialization requiring `ep.usage c p = .borrow`
  (preventing accidental use on `.consume` or `.spawn` endpoints).
* `Endpoint.callHandle_bearerServer_ok`: end-to-end round-trip law over `bearerServerMiddleware`.
* `Endpoint.HandleClientT`, `ApiGroup.HandleClient`, `ApiGroup.toHandleClientWith`,
  `ApiGroup.toHandleClient`: named record-backed state-tracked client bundles.

Note: Lean values are non-linear, so client code could still reuse an old `SessionHandle` value
at runtime (the server enforces single-use replay rejection), and `SessionHandle.ofToken` trusts
the caller's state annotation.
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

/-- Invoke a stateful endpoint using a compile-time state-tracked `SessionHandle Tok s`.
Requires `hc : ep.guard.check s = some c` (discharged automatically by `rfl` on concrete states)
and returns the typed response paired with a successor handle at `ep.next s c hc p r`.
Note: if response decoding fails after a `.consume` transition, this wrapper discards the rotated
token; use `Endpoint.callSession` / `ApiGroup.SessionClient` when post-burn recovery across decode
errors is required. -/
def _root_.PolyFunServer.Api.Endpoint.callHandle {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S_in} (h : SessionHandle Tok s)
    (p : RequestSpec.Params ep.parts)
    {c : ep.guard.Ctx} (hc : ep.guard.check s = some c := by rfl) :
    m (Except err ((r : ep.Resp c p) × SessionHandle Tok (ep.next s c hc p r))) := do
  let (res, nextTok?) ← ep.callSession onAuth onDecode sessClient h.token c p
  match res with
  | .error e => pure (.error e)
  | .ok r => pure (.ok ⟨r, ⟨nextTok?⟩⟩)

/-- Invoke a strictly read-only (`.borrow`) endpoint on a `SessionHandle Tok s` without changing
the handle's statically tracked state. Rejects `.consume` and `.spawn` endpoints at compile time
via `hBorrow : ep.usage c p = .borrow`. -/
def _root_.PolyFunServer.Api.Endpoint.callBorrowHandle {S Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S S)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    {s : S} (h : SessionHandle Tok s)
    (p : RequestSpec.Params ep.parts)
    {c : ep.guard.Ctx} (hc : ep.guard.check s = some c := by rfl)
    (hBorrow : ep.usage c p = .borrow := by rfl) :
    m (Except err (ep.Resp c p)) := do
  let _ := hc
  let _ := hBorrow
  let (res, _) ← ep.callSession onAuth onDecode sessClient h.token c p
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
    {c : ep.guard.Ctx} (hc : ep.guard.check s = some c)
    (p : RequestSpec.Params ep.parts) (resp : ep.Resp c p)
    (hNoAuth : lookupHeader (ep.encodeRequest p).headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, h.token = some t → (tokCodec.toText t).toList.head? ≠ some ' ')
    (hNoErr : lookupHeader (ep.encodeResponse resp).headers cfg.authErrorHeader = none)
    (hNoTok : lookupHeader (ep.encodeResponse resp).headers cfg.newTokenHeader = none)
    (hok : srv ⟨h.token, ep.encodeRequest p⟩ = pure (.ok ⟨ep.encodeResponse resp, newTok?⟩)) :
    ep.callHandle onAuth onDecode
        ((bearerClientMiddleware cfg tokCodec).apply
          ((bearerServerMiddleware api cfg tokCodec).apply srv))
        h p hc =
      pure (.ok ⟨resp, ⟨newTok?.or h.token⟩⟩) := by
  unfold Endpoint.callHandle
  have hcall : ep.callSession onAuth onDecode
      ((bearerClientMiddleware cfg tokCodec).apply
        ((bearerServerMiddleware api cfg tokCodec).apply srv))
      h.token c p = pure (.ok resp, newTok?.or h.token) := by
    apply ep.callSession_ok onAuth onDecode _ h.token newTok? c p resp
    rw [← Middleware.apply_andThen]
    exact bearerClient_apply_bearerServer_ok api cfg tokCodec hDistinct srv
      ⟨h.token, ep.encodeRequest p⟩ ⟨ep.encodeResponse resp, newTok?⟩
      hNoAuth hNoLeadSp hNoErr hNoTok hok
  simp [hcall]

/-- State-tracked client function type for a single endpoint `ep` operating on
`SessionHandle Tok s`. Placing `p` before `hc` lets `hc := by rfl` discharge automatically. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.HandleClientT {S_in S_out : Type}
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError)
    (ep : Endpoint S_in S_out) : Type v :=
  ∀ {s : S_in} (_ : SessionHandle Tok s) (p : RequestSpec.Params ep.parts)
    {c : ep.guard.Ctx} (hc : ep.guard.check s = some c := by rfl),
    m (Except err ((r : ep.Resp c p) × SessionHandle Tok (ep.next s c hc p r)))

/-- Named state-tracked client record for a route group `g`. -/
abbrev _root_.PolyFunServer.Api.ApiGroup.HandleClient {G : Type 1} {S_in S_out : Type}
    [inst : ApiGroup.{v} G S_in S_out]
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError) (g : G) : Type v :=
  inst.Record g (Endpoint.HandleClientT m Tok err)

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
  | .endpoint ep => fun h p _ hc ↦ ep.callHandle onAuth onDecode sessClient h p hc
  | .alt l r =>
    ⟨l.toHandleClientOfStateless onAuth onDecode sessClient,
     r.toHandleClientOfStateless onAuth onDecode sessClient⟩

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

/-- Derive a named `ApiGroup.HandleClient` using `SessionClientError`. -/
def _root_.PolyFunServer.Api.ApiGroup.toHandleClient
    {G : Type 1} {S_in S_out Tok : Type}
    [inst : ApiGroup.{v} G S_in S_out] {m : Type → Type v} [Monad m]
    (g : G) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody)) :
    ApiGroup.HandleClient m Tok SessionClientError g :=
  ApiGroup.toHandleClientWith g cfg tokCodec SessionClientError.auth SessionClientError.decode wire

end PolyFunServer.Auth
