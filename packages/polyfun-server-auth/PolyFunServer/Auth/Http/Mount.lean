module

public import Std.Sync.Mutex
public import PolyFunServer.Auth.Reference
public import PolyFunServer.Auth.Http.Bearer

/-!
# Mounting public + session routes and concurrent reference `IO` backends

* `ApiSpec.DisjointWith`: decidable check that two `ApiSpec`s have pairwise disjoint
  `(method, pathPattern)` routes.
* `mountPublicAndSession` and `mountPublicAndSession_disjoint`.
* `mkServerBackend`, `AuthInfra.concurrentRef`, `concurrentRefInfra`,
  `concurrentRefBackend`, `mkConcurrentRefBackend`.
-/

@[expose] public section

namespace PolyFunServer.Auth

universe uA v

open PFunctor PolyFunServer.Core PolyFunServer.Seal PolyFunServer.Api

/-- Route incoming HTTP requests between a public stateless `publicApi` and an
authenticated `sessionApi`. Matches (including `400` parameter errors) on `publicApi` take
precedence; when `publicApi` returns `405` on a shared path, matches on `sessionApi` are
forwarded to `sessionHandler` and joint `405` misses merge `Allow` methods from both APIs,
tagged with `bearerCfg.authErrorHeader` so session clients decode `405` as an error. -/
@[simps]
def mountPublicAndSession {m : Type → Type v} [Pure m] {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (publicHandler : Handler m (HttpWire HttpBody))
    (sessionHandler : Handler m (HttpWire HttpBody))
    (bearerCfg : BearerConfig := {}) :
    Handler m (HttpWire HttpBody) where
  toFun req :=
    match publicApi.matchRequestAt PUnit.unit req with
    | .ok _ | .badRequest _ => publicHandler req
    | .methodNotAllowed m1 =>
      match sessionApi.routeHintIgnoringGuards req with
      | .matched => sessionHandler req
      | .methodNotAllowed m2 =>
        pure (tagAuthErrorHeader bearerCfg "method_not_allowed"
          (HttpError.methodNotAllowed (m1 ++ m2)))
      | .notFound => publicHandler req
    | .notFound => sessionHandler req

/-- Soundness for `ApiSpec.DisjointWith`: whenever `publicApi` and `sessionApi` have pairwise
disjoint routes, any request matching `sessionApi` in state `s` always dispatches straight to
`sessionHandler` (never shadowed by `publicApi`). -/
theorem mountPublicAndSession_disjoint {m : Type → Type v} [Pure m] {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (hdisj : publicApi.DisjointWith sessionApi = true)
    (publicHandler sessionHandler : Handler m (HttpWire HttpBody))
    (s : S) (req : HttpRequest HttpBody) (r : sessionApi.toTransitionSpec.Req s)
    (hmatch : sessionApi.matchRequestAt s req = .ok r)
    (bearerCfg : BearerConfig := {}) :
    mountPublicAndSession publicApi sessionApi publicHandler sessionHandler bearerCfg req =
      sessionHandler req := by
  obtain ⟨ep, hmem, hm, hp⟩ := ApiSpec.matchRequestAt_witness sessionApi s req r hmatch
  have hhint : sessionApi.routeHintIgnoringGuards req = .matched := by
    have hmemF : ep ∈ sessionApi.endpoints.filter
        (fun e ↦ PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path) :=
      List.mem_filter.mpr ⟨hmem, hp⟩
    have hne : (sessionApi.endpoints.filter
        (fun e ↦ PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path)).isEmpty =
        false := by
      cases hf : sessionApi.endpoints.filter
          (fun e ↦ PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path) with
      | nil => simp [hf] at hmemF
      | cons _ _ => rfl
    have hany : (sessionApi.endpoints.filter
        (fun e ↦ PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path)).any
        (fun e ↦ decide (e.method = req.method)) = true :=
      List.any_eq_true.mpr ⟨ep, hmemF, decide_eq_true hm.symm⟩
    simp [ApiSpec.routeHintIgnoringGuards, hne, hany]
  simp only [ApiSpec.DisjointWith, List.all_eq_true] at hdisj
  have hnoPub := ApiSpec.matchRequestAt_not_matched_of_disjoint publicApi PUnit.unit req
    (RoutePattern.ofMounted ep) ⟨hm, hp⟩
    (fun e₁ he₁ ↦
      (RoutePattern.disjoint_symm _ _).symm ▸ hdisj e₁ (List.mem_filter.mp he₁).1 ep hmem)
  simp only [mountPublicAndSession_apply]
  cases hP : publicApi.matchRequestAt PUnit.unit req with
  | ok a => exact absurd hP (hnoPub.1 a)
  | badRequest e => exact absurd hP (hnoPub.2 e)
  | methodNotAllowed _ => simp [hhint]
  | notFound => rfl

/-- Assemble a `ServerInner` backend from modular effect handlers via `AuthInfra`. -/
def mkServerBackend {m : Type → Type} {S Id Time Tok TokErr : Type}
    {P : Protocol.{0, uA, 0} S}
    (app : Handler m (WithCtx (Option (TokenClaims S Id Time)) P.toIPFunctor.sigmaPFunctor))
    (clock : Handler m (ClockE Time))
    (nullifier : Handler m (NullifierE Id Time))
    (issue : Handler m (IssueE S Time Tok))
    (verify : Handler m (VerifyE S Id Time Tok TokErr)) :
    Handler m (ServerInner P Id Time Tok TokErr) :=
  (AuthInfra.mk clock nullifier issue verify).withApp app

/-- Thread-safe in-memory reference `AuthInfra` backed by a `Std.Mutex RefStore`.
Intended for tests and prototypes (`RefStore.spent : List Nat` grows linearly with consumed
tokens). -/
def AuthInfra.concurrentRef {S Time Tok Seed Err : Type}
    (store : Std.Mutex RefStore) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    AuthInfra IO S Nat Time Tok Err where
  clock := ⟨fun _ ↦ clock⟩
  nullifier := ⟨fun
    | .burn id _ => store.atomically do
      let st ← get
      if id ∈ st.spent then
        pure false
      else
        set { st with spent := id :: st.spent }
        pure true
    | .isSpent id => store.atomically do
      let st ← get
      pure (id ∈ st.spent)⟩
  issue := ⟨fun q ↦ do
    let id ← store.atomically do
      let st ← get
      set { st with counter := st.counter + 1 }
      pure st.counter
    pure (B.mint ⟨q.1, id, q.2⟩ (seed id))⟩
  verify := ⟨fun tok ↦ pure (B.verify tok)⟩

/-- Thread-safe in-memory reference `IO` handler for `Infra` backed by a `Std.Mutex RefStore`. -/
def concurrentRefInfra {S Time Tok Seed Err : Type}
    (store : Std.Mutex RefStore) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    Handler IO (Infra S Nat Time Tok Err) :=
  (AuthInfra.concurrentRef store clock B seed).toHandler

/-- Thread-safe in-memory reference `IO` backend for `ServerInner`. -/
def concurrentRefBackend {S Time Tok Seed Err : Type} {P : Protocol.{0, uA, 0} S}
    (srv : P.Server IO) (store : Std.Mutex RefStore) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    Handler IO (ServerInner P Nat Time Tok Err) :=
  (AuthInfra.concurrentRef store clock B seed).withServer srv

/-- Allocate a fresh `Std.Mutex RefStore` and construct a `concurrentRefBackend` in `IO`. -/
def mkConcurrentRefBackend {S Time Tok Seed Err : Type} {P : Protocol.{0, 0, 0} S}
    (srv : P.Server IO) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    IO (Handler IO (ServerInner P Nat Time Tok Err)) := do
  let store ← Std.Mutex.new ({} : RefStore)
  pure (concurrentRefBackend srv store clock B seed)

end PolyFunServer.Auth
