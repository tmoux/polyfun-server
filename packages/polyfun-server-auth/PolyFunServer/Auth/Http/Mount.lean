module

public import PolyFunServer.Auth.Http.Cookie
public import PolyFunServer.Auth.Http.Codec
public import PolyFunServer.Http.App
public import PolyFunServer.Http.Clock
public import PolyFunServer.Seal.KeyRing

/-!
# Trie-backed route mounting middleware (`mountMiddleware`)

Provides a pure `Core.Middleware` dispatching HTTP requests between a stateless `publicApi` and
an authenticated `sessionApi` using precompiled `RouteTrie`s:

* `mountMiddleware`: `Middleware (HttpWire HttpBody) (HttpWire HttpBody + HttpWire HttpBody)`.
* `mountMiddleware_withinCharge`: invokes at most one sub-handler per HTTP request.
* `mountMiddleware_disjoint`: under `publicApi.DisjointWith sessionApi = true`, any request
  matching `sessionApi` dispatches straight to the session handler (no `WellFormedAt` needed).
* `mountPublicAndSession` and `mountPublicAndSession_disjoint`.
-/

@[expose] public section

namespace PolyFunServer.Auth

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Seal

/-- Pure trie-backed middleware routing incoming HTTP requests between a stateless `publicApi`
(left) and an authenticated `sessionApi` (right). Matches (including `400` parameter errors) on
`publicApi` take precedence; when `publicApi` returns `405` on a shared path, matches on
`sessionApi` forward to the session handler and joint `405` misses merge `Allow` methods tagged
with `bearerCfg.authErrorHeader`. Public-only `405` misses forward to the public handler (without
`bearerCfg.authErrorHeader`). When `publicApi` returns `.notFound`, requests forward
unconditionally to the session handler (even on dual miss) so authentication runs uniformly before
`404`. -/
@[simps]
def mountMiddleware {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (bearerCfg : BearerConfig := {}) :
    Middleware (HttpWire HttpBody) (HttpWire HttpBody + HttpWire HttpBody) :=
  let pubTrie := RouteTrie.compile publicApi
  let sessTrie := RouteTrie.compile sessionApi
  { toFun := fun req ↦
      match pubTrie.routeHintIgnoringGuards req with
      | .matched => FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inl req)
      | .methodNotAllowed m1 =>
        match sessTrie.routeHintIgnoringGuards req with
        | .matched => FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inr req)
        | .methodNotAllowed m2 =>
          FreeM.pure (tagAuthError bearerCfg .methodNotAllowed
            (HttpError.methodNotAllowed (m1 ++ m2)))
        | .notFound => FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inl req)
      | .notFound => FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inr req) }

/-- `mountMiddleware` invokes at most one sub-handler (public or session) per HTTP request. -/
theorem mountMiddleware_withinCharge {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (bearerCfg : BearerConfig := {}) :
    (mountMiddleware publicApi sessionApi bearerCfg).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [mountMiddleware_apply]
  cases (RouteTrie.compile publicApi).routeHintIgnoringGuards req with
  | matched | notFound => simp
  | methodNotAllowed _ =>
    cases (RouteTrie.compile sessionApi).routeHintIgnoringGuards req <;> simp

private theorem routeHint_matched_of_matchRequestAt_ok {S : Type}
    (api : ApiSpec S S) (s : S) (req : HttpRequest HttpBody) (r : api.toTransitionSpec.Req s)
    (hmatch : api.matchRequestAt s req = .ok r) :
    (RouteTrie.compile api).routeHintIgnoringGuards req = .matched := by
  obtain ⟨ep, hmem, hm, hp⟩ := ApiSpec.matchRequestAt_witness api s req r hmatch
  rw [RouteTrie.routeHintIgnoringGuards_compile_eq]
  have hmemF : ep ∈ api.endpoints.filter
      (fun e ↦ PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path) :=
    List.mem_filter.mpr ⟨hmem, hp⟩
  have hne : (api.endpoints.filter
      (fun e ↦ PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path)).isEmpty =
      false := by
    cases hf : api.endpoints.filter
        (fun e ↦ PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path) with
    | nil => simp [hf] at hmemF
    | cons _ _ => rfl
  have hany : (api.endpoints.filter
      (fun e ↦ PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path)).any
      (fun e ↦ decide (e.method = req.method)) = true :=
    List.any_eq_true.mpr ⟨ep, hmemF, decide_eq_true hm.symm⟩
  simp [ApiSpec.routeHintIgnoringGuards, hne, hany]

/-- Soundness of `mountMiddleware` under `ApiSpec.DisjointWith`: any request matching
`sessionApi` at state `s` always forwards directly to the session branch (`.inr req`). -/
theorem mountMiddleware_disjoint {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (hdisj : publicApi.DisjointWith sessionApi = true)
    (s : S) (req : HttpRequest HttpBody) (r : sessionApi.toTransitionSpec.Req s)
    (hmatch : sessionApi.matchRequestAt s req = .ok r)
    (bearerCfg : BearerConfig := {}) :
    mountMiddleware publicApi sessionApi bearerCfg req =
      FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inr req) := by
  obtain ⟨ep, hmem, hm, hp⟩ := ApiSpec.matchRequestAt_witness sessionApi s req r hmatch
  have hhint := routeHint_matched_of_matchRequestAt_ok sessionApi s req r hmatch
  simp only [ApiSpec.DisjointWith, List.all_eq_true] at hdisj
  simp only [mountMiddleware_apply]
  cases hP : (RouteTrie.compile publicApi).routeHintIgnoringGuards req with
  | matched =>
    rw [RouteTrie.routeHintIgnoringGuards_compile_eq] at hP
    unfold ApiSpec.routeHintIgnoringGuards at hP
    dsimp only at hP
    split at hP
    · cases hP
    · split at hP
      · rename_i hany
        obtain ⟨e₁, he₁F, hm₁⟩ := List.any_eq_true.mp hany
        obtain ⟨he₁, hp₁⟩ := List.mem_filter.mp he₁F
        have hdisj₁ := hdisj e₁ he₁ ep hmem
        simp only [RoutePattern.disjoint, RoutePattern.ofMounted, MountedEndpoint.routePattern,
          Bool.or_eq_true] at hdisj₁
        rcases hdisj₁ with hmne | hpd
        · exact absurd ((of_decide_eq_true hm₁).trans hm) (of_decide_eq_true hmne)
        · dsimp only [RoutePattern.ofMounted, MountedEndpoint.routePattern] at hp
          exact absurd hp (by rw [PathPattern.not_matches_of_disjoint hpd hp₁]; decide)
      · cases hP
  | methodNotAllowed _ => simp [hhint]
  | notFound => rfl

/-- Mount a stateless `publicHandler` alongside a session-authenticated `sessionHandler` using
`mountMiddleware`. -/
def mountPublicAndSession {m : Type → Type v} [Monad m] {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (publicHandler : Handler m (HttpWire HttpBody))
    (sessionHandler : Handler m (HttpWire HttpBody))
    (bearerCfg : BearerConfig := {}) :
    Handler m (HttpWire HttpBody) :=
  (mountMiddleware publicApi sessionApi bearerCfg).apply (Handler.sum publicHandler sessionHandler)

/-- Soundness for `mountPublicAndSession` under `ApiSpec.DisjointWith`. -/
theorem mountPublicAndSession_disjoint {m : Type → Type v} [Monad m] [LawfulMonad m] {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (hdisj : publicApi.DisjointWith sessionApi = true)
    (publicHandler sessionHandler : Handler m (HttpWire HttpBody))
    (s : S) (req : HttpRequest HttpBody) (r : sessionApi.toTransitionSpec.Req s)
    (hmatch : sessionApi.matchRequestAt s req = .ok r)
    (bearerCfg : BearerConfig := {}) :
    mountPublicAndSession publicApi sessionApi publicHandler sessionHandler bearerCfg req =
      sessionHandler req := by
  simp only [mountPublicAndSession, Middleware.apply, Handler.comp]
  rw [mountMiddleware_disjoint publicApi sessionApi hdisj s req r hmatch bearerCfg]
  simp [Handler.sum]

/-- Shared HTTP/session runtime defaults extendable by concrete service configurations. -/
structure ServiceRuntimeConfig where
  /-- TCP/HTTP server settings. -/
  http : PolyFunServer.Http.ServerConfig := {}
  /-- Session token TTL in seconds. -/
  tokenTtlSeconds : Nat := 3600
  /-- Wall-clock seconds provider for token expiry. -/
  wallClockSec : IO Nat := PolyFunServer.Http.systemSecondsClock
  /-- Monotonic millisecond clock provider. -/
  monoClockMs : IO Nat := PolyFunServer.Http.monotonicMillisClock
  /-- Bearer header layout. -/
  bearer : BearerConfig := {}

/-- Pluggable session authentication strategy wiring a `VerifiedService`'s protocol server into
an `IO` HTTP wire handler. -/
structure SessionAuth {S : Type} (svc : VerifiedService S) where
  /-- Token transport error-header configuration shared with `mountPublicAndSession`. -/
  bearer : BearerConfig := {}
  /-- Optional startup hook run once when `HttpApp.ofService` builds (e.g. nullifier pruning). -/
  onStartup : IO Unit := pure ()
  /-- Compile the application's session server into a wire-level HTTP handler. -/
  buildSession : svc.protocol.Server IO → IO (Handler IO (HttpWire HttpBody))

namespace SessionAuth

/-- Shared HMAC/keyed-token `SessionAuth` builder parameterized over a `TokenWireCodec`. -/
def hmacWith {S Id Time : Type} [LE Time] [DecidableLE Time]
    {svc : VerifiedService S} (authCfg : AuthConfig S Time)
    (clock : IO Time) (nullifier : Handler IO (NullifierE Id Time))
    (issue : Handler IO (IssueE S Time KeyedToken))
    (sealer : Sealer (TokenClaims S Id Time) KeyedToken Unit (SealError DecodeError))
    (wireCodec : TokenWireCodec KeyedToken)
    (onStartup : IO Unit := pure ()) :
    SessionAuth svc where
  bearer := wireCodec.errorCfg
  onStartup := onStartup
  buildSession srv := do
    let infra : AuthInfra IO S Id Time KeyedToken (SealError DecodeError) :=
      { clock := ⟨fun _ ↦ clock⟩
        nullifier
        issue
        verify := ⟨fun tok ↦ pure (sealer.verify tok)⟩ }
    let backend := infra.withServer srv
    pure <| ((wireCodec.serverMiddleware svc.sessionApi).andThen
      (compile authCfg svc.toProtocolCodec)).apply backend

/-- Standard HMAC/keyed-token session backend wiring `AuthInfra`, `Auth.compile`, and
`bearerServerMiddleware`. -/
def hmac {S Id Time : Type} [LE Time] [DecidableLE Time]
    {svc : VerifiedService S} (authCfg : AuthConfig S Time)
    (clock : IO Time) (nullifier : Handler IO (NullifierE Id Time))
    (issue : Handler IO (IssueE S Time KeyedToken))
    (sealer : Sealer (TokenClaims S Id Time) KeyedToken Unit (SealError DecodeError))
    (bearer : BearerConfig := {})
    (tokCodec : TokenTextCodec KeyedToken := TokenTextCodec.keyedToken)
    (onStartup : IO Unit := pure ()) :
    SessionAuth svc :=
  SessionAuth.hmacWith authCfg clock nullifier issue sealer (bearer.wireCodec tokCodec) onStartup

/-- Standard HMAC/keyed-token session backend wiring `AuthInfra`, `Auth.compile`, and
`cookieServerMiddleware` (`WWW-Authenticate` omitted on `401`). -/
def hmacCookie {S Id Time : Type} [LE Time] [DecidableLE Time]
    {svc : VerifiedService S} (authCfg : AuthConfig S Time)
    (clock : IO Time) (nullifier : Handler IO (NullifierE Id Time))
    (issue : Handler IO (IssueE S Time KeyedToken))
    (sealer : Sealer (TokenClaims S Id Time) KeyedToken Unit (SealError DecodeError))
    (cookie : CookieConfig := {})
    (tokCodec : TokenTextCodec KeyedToken := TokenTextCodec.keyedToken)
    (onStartup : IO Unit := pure ()) :
    SessionAuth svc :=
  SessionAuth.hmacWith authCfg clock nullifier issue sealer (cookie.wireCodec tokCodec) onStartup

/-- Shared HMAC `KeyRing` backend builder constructing `Sealer.hmacKeyRing` and pruning expired
nullifiers on startup. -/
def hmacKeyRingWith {S : Type} [HasSchema S] {svc : VerifiedService S}
    (authCfg : AuthConfig S Nat) (keyRing : KeyRing) (store : TokenStore IO Nat Nat)
    (clock : IO Nat) (wireCodec : TokenWireCodec KeyedToken) : SessionAuth svc :=
  let sealer := Sealer.hmacKeyRing keyRing (ByteCodec.binary (TokenClaims S Nat Nat))
  SessionAuth.hmacWith authCfg clock store.nullifier (store.issueHandler sealer (fun _ ↦ pure ()))
    sealer wireCodec (onStartup := do let _ ← store.pruneExpired (← clock))

/-- Turnkey HMAC `KeyRing` session backend constructing `Sealer.hmacKeyRing` internally, wiring
`store : TokenStore IO Nat Nat`, and pruning expired nullifiers on startup. -/
def hmacKeyRing {S : Type} [HasSchema S] {svc : VerifiedService S}
    (authCfg : AuthConfig S Nat) (keyRing : KeyRing) (store : TokenStore IO Nat Nat)
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock)
    (bearer : BearerConfig := {})
    (tokCodec : TokenTextCodec KeyedToken := TokenTextCodec.keyedToken) :
    SessionAuth svc :=
  SessionAuth.hmacKeyRingWith authCfg keyRing store clock (bearer.wireCodec tokCodec)

/-- Turnkey HMAC `KeyRing` session-cookie backend constructing `Sealer.hmacKeyRing` internally,
wiring `store : TokenStore IO Nat Nat`, and pruning expired nullifiers on startup. -/
def hmacKeyRingCookie {S : Type} [HasSchema S] {svc : VerifiedService S}
    (authCfg : AuthConfig S Nat) (keyRing : KeyRing) (store : TokenStore IO Nat Nat)
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock)
    (cookie : CookieConfig := {})
    (tokCodec : TokenTextCodec KeyedToken := TokenTextCodec.keyedToken) :
    SessionAuth svc :=
  SessionAuth.hmacKeyRingWith authCfg keyRing store clock (cookie.wireCodec tokCodec)

end SessionAuth

/-- Build a mounted `HttpApp` from a `VerifiedServiceGroup`, its unified `svc.Server IO`
handlers, and a pluggable `SessionAuth` strategy. -/
def _root_.PolyFunServer.Http.HttpApp.ofService {S : Type} {G₁ G₂ : Type 1}
    [ApiGroup.{0} G₁ PUnit PUnit] [ApiGroup.{0} G₂ S S] [ServiceJoin.{0} G₁ G₂ S]
    {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (handlers : svc.Server IO)
    (auth : SessionAuth svc.toVerifiedService) : PolyFunServer.Http.HttpApp where
  build := do
    let pub := (httpServer svc.publicApi).apply
      (ApiGroup.toPFunctorHandler (svc.pubServer handlers))
    let sess ← auth.buildSession (ApiGroup.toServer (svc.sessServer handlers))
    auth.onStartup
    pure (mountPublicAndSession svc.publicApi svc.sessionApi pub sess auth.bearer)
  rateMatcher? := some (fun tags dflt ↦ svc.metaRateMatcher tags dflt)

end PolyFunServer.Auth
