module

public import PolyFunServer.Auth.Http.Cookie
public import PolyFunServer.Auth.Http.Codec

/-!
# Trie-backed route mounting middleware (`mountMiddleware`)

Provides a pure `Core.Middleware` dispatching HTTP requests between a stateless `publicApi` and
an authenticated `sessionApi` using precompiled `RouteTrie`s:

* `mountMiddleware`: `Middleware (HttpWire HttpBody) (HttpWire HttpBody + HttpWire HttpBody)`.
* `mountMiddleware_withinCharge`: invokes at most one sub-handler per HTTP request.
* `mountMiddleware_disjoint`: under `publicApi.disjointWith sessionApi = true`, any request
  matching `sessionApi` dispatches straight to the session handler (no `wellFormedAt` needed).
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
with `errCfg.authErrorHeader`. Public-only `405` misses forward to the public handler (without
`errCfg.authErrorHeader`). When `publicApi` returns `.notFound`, requests forward
unconditionally to the session handler (even on dual miss) so authentication runs uniformly before
`404`. -/
@[simps]
def mountMiddleware {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (errCfg : AuthErrorConfig := {}) :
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
          FreeM.pure (tagAuthError errCfg .methodNotAllowed
            (HttpError.methodNotAllowed (m1 ++ m2)))
        | .notFound => FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inl req)
      | .notFound => FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inr req) }

/-- `mountMiddleware` invokes at most one sub-handler (public or session) per HTTP request. -/
theorem mountMiddleware_withinCharge {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (errCfg : AuthErrorConfig := {}) :
    (mountMiddleware publicApi sessionApi errCfg).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [mountMiddleware_apply]
  cases (RouteTrie.compile publicApi).routeHintIgnoringGuards req with
  | matched | notFound => simp
  | methodNotAllowed _ =>
    cases (RouteTrie.compile sessionApi).routeHintIgnoringGuards req <;> simp

private theorem routeHint_matched_of_matchRequestAt_ok {S : Type}
    (api : ApiSpec S S) (s : S) (req : HttpRequest HttpBody) (r : api.toOpenProtocol.Req s)
    (hmatch : api.matchRequestAt s req = .ok r) :
    (RouteTrie.compile api).routeHintIgnoringGuards req = .matched := by
  obtain ⟨ep, hmem, hm, hp⟩ := ApiSpec.matchRequestAt_witness api s req r hmatch
  rw [RouteTrie.routeHintIgnoringGuards_compile_eq]
  have hmemF : ep ∈ api.endpoints.filter
      (fun e ↦ PathPattern.matchesPath (RequestParts.pathPattern e.parts) req.path) :=
    List.mem_filter.mpr ⟨hmem, hp⟩
  have hne : (api.endpoints.filter
      (fun e ↦ PathPattern.matchesPath (RequestParts.pathPattern e.parts) req.path)).isEmpty =
      false := by
    cases hf : api.endpoints.filter
        (fun e ↦ PathPattern.matchesPath (RequestParts.pathPattern e.parts) req.path) with
    | nil => simp [hf] at hmemF
    | cons _ _ => rfl
  have hany : (api.endpoints.filter
      (fun e ↦ PathPattern.matchesPath (RequestParts.pathPattern e.parts) req.path)).any
      (fun e ↦ decide (e.method = req.method)) = true :=
    List.any_eq_true.mpr ⟨ep, hmemF, decide_eq_true hm.symm⟩
  simp [ApiSpec.routeHintIgnoringGuards, hne, hany]

/-- Soundness of `mountMiddleware` under `ApiSpec.disjointWith`: any request matching
`sessionApi` at state `s` always forwards directly to the session branch (`.inr req`). -/
theorem mountMiddleware_disjoint {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (hdisj : publicApi.disjointWith sessionApi = true)
    (s : S) (req : HttpRequest HttpBody) (r : sessionApi.toOpenProtocol.Req s)
    (hmatch : sessionApi.matchRequestAt s req = .ok r)
    (errCfg : AuthErrorConfig := {}) :
    mountMiddleware publicApi sessionApi errCfg req =
      FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inr req) := by
  obtain ⟨ep, hmem, hm, hp⟩ := ApiSpec.matchRequestAt_witness sessionApi s req r hmatch
  have hhint := routeHint_matched_of_matchRequestAt_ok sessionApi s req r hmatch
  simp only [ApiSpec.disjointWith, List.all_eq_true] at hdisj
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
    (errCfg : AuthErrorConfig := {}) :
    Handler m (HttpWire HttpBody) :=
  (mountMiddleware publicApi sessionApi errCfg).wrap (Handler.sum publicHandler sessionHandler)

/-- Soundness for `mountPublicAndSession` under `ApiSpec.disjointWith`. -/
theorem mountPublicAndSession_disjoint {m : Type → Type v} [Monad m] [LawfulMonad m] {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (hdisj : publicApi.disjointWith sessionApi = true)
    (publicHandler sessionHandler : Handler m (HttpWire HttpBody))
    (s : S) (req : HttpRequest HttpBody) (r : sessionApi.toOpenProtocol.Req s)
    (hmatch : sessionApi.matchRequestAt s req = .ok r)
    (errCfg : AuthErrorConfig := {}) :
    mountPublicAndSession publicApi sessionApi publicHandler sessionHandler errCfg req =
      sessionHandler req := by
  simp only [mountPublicAndSession, Middleware.wrap, Handler.comp]
  rw [mountMiddleware_disjoint publicApi sessionApi hdisj s req r hmatch errCfg]
  simp [Handler.sum]

end PolyFunServer.Auth
