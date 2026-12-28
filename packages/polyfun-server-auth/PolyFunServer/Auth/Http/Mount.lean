module

public import PolyFunServer.Auth.Http.Bearer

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

open PFunctor PolyFunServer.Core PolyFunServer.Api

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
      match pubTrie.matchRequestAt PUnit.unit req with
      | .ok _ | .badRequest _ => FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inl req)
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
  cases (RouteTrie.compile publicApi).matchRequestAt PUnit.unit req with
  | ok _ | badRequest _ | notFound => simp
  | methodNotAllowed _ =>
    cases (RouteTrie.compile sessionApi).routeHintIgnoringGuards req <;> simp

private theorem routeHint_matched_of_matchRequestAt_ok {S : Type}
    (api : ApiSpec S S) (s : S) (req : HttpRequest HttpBody) (r : api.toTransitionSpec.Req s)
    (hmatch : api.matchRequestAt s req = .ok r) :
    (RouteTrie.compile api).routeHintIgnoringGuards req = .matched := by
  obtain ⟨ep, hmem, hm, hp⟩ := ApiSpec.matchRequestAt_witness api s req r hmatch
  rw [RouteTrie.routeHintIgnoringGuards_compile_matched_iff]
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
  have hnoPub := ApiSpec.matchRequestAt_not_matched_of_disjoint publicApi PUnit.unit req
    (RoutePattern.ofMounted ep) ⟨hm, hp⟩
    (fun e₁ he₁ ↦
      (RoutePattern.disjoint_symm _ _).symm ▸ hdisj e₁ (List.mem_filter.mp he₁).1 ep hmem)
  simp only [mountMiddleware_apply]
  cases hP : (RouteTrie.compile publicApi).matchRequestAt PUnit.unit req with
  | ok v =>
    obtain ⟨e₁, he₁, _, hm₁, hp₁⟩ :=
      RouteTrie.matchRequestAt_compile_ok_witness publicApi PUnit.unit req v hP
    have hdisj₁ := hdisj e₁ he₁ ep hmem
    simp only [RoutePattern.disjoint, RoutePattern.ofMounted, MountedEndpoint.routePattern,
      Bool.or_eq_true] at hdisj₁
    rcases hdisj₁ with hmne | hpd
    · exact absurd (hm₁.trans hm) (of_decide_eq_true hmne)
    · dsimp only [RoutePattern.ofMounted, MountedEndpoint.routePattern] at hp
      exact absurd hp (by rw [PathPattern.not_matches_of_disjoint hpd hp₁]; decide)
  | badRequest e =>
    obtain ⟨e', he'⟩ :=
      (RouteTrie.matchRequestAt_compile_badRequest_iff publicApi PUnit.unit req).mp ⟨e, hP⟩
    exact absurd he' (hnoPub.2 e')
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

end PolyFunServer.Auth
