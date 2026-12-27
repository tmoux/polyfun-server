module

public import PolyFunServer.Core
public import PolyFun.PFunctor.Handler.Charge

/-!
# Rate-limiting middleware

`throttle` wraps an API `Api` with a rate-limiting check backed by the `RateLimitE` effect,
mirroring `wai-rate-limit`'s separation between middleware logic and storage backends. Every
request is mapped by `ThrottleConfig` to an optional bucket key and a cost:
* unkeyed requests (`key a = none`) bypass the limiter and are forwarded directly;
* keyed requests ask `RateLimitE` for a `Decision` (`allow` or `deny retryAt`); only `allow`
  forwards to `Api`, and `deny retryAt` returns `.error ⟨retryAt⟩` without calling `Api`.

## Ordering with authentication

Global throttling (e.g., per-IP or overall load shedding) belongs **outside** authentication
(`(throttle globalCfg).andThen (Middleware.onLeft (compile ...))`), so excess traffic is
rejected before signature verification and nullifier checks. Per-user throttling inside
authentication is left as a follow-up: because `polyfun-server-auth` burns `.consume` tokens
before invoking the inner handler, placing a rejecting throttle inside auth would burn the
client's token on rate-limit denial.

## Main definitions

* `Decision Time`, `RateLimited Time`, `RateLimitE Key Time`.
* `ThrottleConfig Api Key`, `throttle`.

## Main statements

* `throttle_unkeyed`, `throttle_keyed`, `throttle_allow`, `throttle_deny`.
* `throttle_withinCharge`: every request forwarded through `throttle` incurs at most its
  underlying application cost (and zero on denial).
-/

@[expose] public section

universe v

namespace PolyFunServer.Throttle

open PFunctor PolyFunServer.Core

/-- Decision returned by a rate-limiting backend. -/
inductive Decision (Time : Type) where
  /-- The request may proceed. -/
  | allow
  /-- The request is rejected; the caller may retry at `retryAt`. -/
  | deny (retryAt : Time)
  deriving DecidableEq, Repr

/-- Error returned to a client when a request is rate-limited. -/
structure RateLimited (Time : Type) where
  /-- The time at which the caller may retry. -/
  retryAt : Time
  deriving DecidableEq, Repr

/-- The rate-limiting effect: charge `cost` units against `key`, receiving a `Decision`. -/
abbrev RateLimitE (Key Time : Type) : PFunctor.{0, 0} where
  A := Key × Nat
  B _ := Decision Time

/-- Policy describing how each request of `Api` is bucketed and charged. -/
structure ThrottleConfig (Api : PFunctor.{0, 0}) (Key : Type) where
  /-- Bucket key for request `a`; `none` exempts the request from rate limiting. -/
  key : Api.A → Option Key
  /-- Cost charged for request `a`. -/
  cost : Api.A → Nat := fun _ ↦ 1

/-- Rate-limiting middleware implementing `Api.withExcept (RateLimited Time)` over
`Api + RateLimitE Key Time`. -/
@[simps]
def throttle {Api : PFunctor.{0, 0}} {Key Time : Type} (cfg : ThrottleConfig Api Key) :
    Middleware (Api.withExcept (RateLimited Time)) (Api + RateLimitE Key Time) where
  toFun a :=
    match cfg.key a with
    | none =>
      FreeM.liftBind (P := Api + RateLimitE Key Time) (.inl a) fun b ↦
        FreeM.pure (.ok b)
    | some k =>
      FreeM.liftBind (P := Api + RateLimitE Key Time) (.inr (k, cfg.cost a)) fun
        | .allow =>
          FreeM.liftBind (P := Api + RateLimitE Key Time) (.inl a) fun b ↦
            FreeM.pure (.ok b)
        | .deny retryAt =>
          FreeM.pure (.error ⟨retryAt⟩)

section Laws

variable {Api : PFunctor.{0, 0}} {Key Time : Type}
variable {m : Type → Type v} [Monad m]

/-- An unkeyed request bypasses the limiter and is forwarded directly to `app`. -/
theorem throttle_unkeyed [LawfulMonad m] (cfg : ThrottleConfig Api Key)
    (app : Handler m Api) (limiter : Handler m (RateLimitE Key Time))
    (a : Api.A) (hk : cfg.key a = none) :
    ((throttle (Time := Time) cfg).apply (Handler.sum app limiter)) a =
      Except.ok <$> app a := by
  change (throttle (Time := Time) cfg a).liftM (Handler.sum app limiter) = _
  simp only [throttle, hk, liftM_liftBind, map_eq_pure_bind]
  rfl

/-- A keyed request consults `limiter` first and calls `app` only when allowed. -/
theorem throttle_keyed (cfg : ThrottleConfig Api Key)
    (app : Handler m Api) (limiter : Handler m (RateLimitE Key Time))
    (a : Api.A) (k : Key) (hk : cfg.key a = some k) :
    ((throttle (Time := Time) cfg).apply (Handler.sum app limiter)) a =
      limiter (k, cfg.cost a) >>= fun
        | .allow => app a >>= fun b ↦ pure (.ok b)
        | .deny retryAt => pure (.error ⟨retryAt⟩) := by
  change (throttle (Time := Time) cfg a).liftM (Handler.sum app limiter) = _
  simp only [throttle, hk, liftM_liftBind]
  refine bind_congr fun d ↦ ?_
  cases d with
  | allow => simp only [liftM_liftBind]; rfl
  | deny _ => rfl

/-- When the limiter allows a keyed request, it is forwarded to `app`. -/
theorem throttle_allow [LawfulMonad m] (cfg : ThrottleConfig Api Key)
    (app : Handler m Api) (limiter : Handler m (RateLimitE Key Time))
    (a : Api.A) (k : Key) (hk : cfg.key a = some k)
    (hallow : limiter (k, cfg.cost a) = pure .allow) :
    ((throttle (Time := Time) cfg).apply (Handler.sum app limiter)) a =
      Except.ok <$> app a := by
  rw [throttle_keyed cfg app limiter a k hk, hallow, pure_bind, map_eq_pure_bind]

/-- When the limiter denies a keyed request, `throttle` returns `.error ⟨retryAt⟩` without
calling `app`. -/
theorem throttle_deny [LawfulMonad m] (cfg : ThrottleConfig Api Key)
    (app : Handler m Api) (limiter : Handler m (RateLimitE Key Time))
    (a : Api.A) (k : Key) (retryAt : Time) (hk : cfg.key a = some k)
    (hdeny : limiter (k, cfg.cost a) = pure (.deny retryAt)) :
    ((throttle (Time := Time) cfg).apply (Handler.sum app limiter)) a =
      pure (.error ⟨retryAt⟩) := by
  rw [throttle_keyed cfg app limiter a k hk, hdeny, pure_bind]

/-- Under any application cost assignment `appCost` (with zero cost for the limiter call),
`throttle` stays within `appCost a` for every request `a`. -/
theorem throttle_withinCharge (cfg : ThrottleConfig Api Key) (appCost : Api.A → Nat) :
    (throttle (Time := Time) cfg).WithinCharge (Sum.elim appCost (fun _ ↦ 0)) appCost := by
  intro a
  simp only [throttle_apply]
  cases hk : cfg.key a with
  | none =>
    rw [FreeM.isChargeBound_liftBind_iff]
    refine ⟨by simp, fun _ ↦ ?_⟩
    rw [FreeM.isChargeBound_freeM_pure_iff]
    simp
  | some k =>
    rw [FreeM.isChargeBound_liftBind_iff]
    refine ⟨by simp, fun d ↦ ?_⟩
    cases d with
    | allow =>
      rw [FreeM.isChargeBound_liftBind_iff]
      refine ⟨by simp, fun _ ↦ ?_⟩
      rw [FreeM.isChargeBound_freeM_pure_iff]
      simp
    | deny _ =>
      rw [FreeM.isChargeBound_freeM_pure_iff]
      simp

end Laws

end PolyFunServer.Throttle
