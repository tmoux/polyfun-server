module

public import PolyFunServer.Core
public import PolyFun.PFunctor.Handler.Charge

/-!
# Rate-limiting middleware

`throttle` wraps an API `Api` with a rate-limiting check backed by the `RateLimitE` effect,
separating middleware logic from storage backends. Every request is mapped by `ThrottleConfig`
to an optional bucket key and a cost:

* unkeyed requests (`key a = none`) bypass the limiter and are forwarded directly;
* keyed requests ask `RateLimitE` for a `RateDecision` (`allow` or `deny retryAt`); only `allow`
  forwards to `Api`, and `deny retryAt` returns `.error ⟨retryAt⟩` without calling `Api`.

## Ordering with authentication

Global throttling (such as per-IP or overall load shedding) belongs **outside** authentication
(`(throttle globalCfg).andThen (Middleware.onLeft (compile ...))`), so excess traffic is
rejected before signature verification and nullifier checks.

## Main definitions

* `RateDecision Time`, `RateLimited Time`, `RateLimitE Key Time`.
* `ThrottleConfig Api Key`, `throttle`.

## Main statements

* `throttle_unkeyed`, `throttle_keyed`, `throttle_allow`, `throttle_deny`.
* `throttle_withinCharge`: every request forwarded through `throttle` incurs at most its
  underlying application cost (and zero on denial).
-/

@[expose] public section

universe u uA v

namespace PolyFunServer.Throttle

open PFunctor PolyFunServer.Core

/-- Decision returned by a rate-limiting backend. -/
inductive RateDecision (Time : Type u) where
  /-- The request may proceed. -/
  | allow
  /-- The request is rejected; the caller may retry at `retryAt`. -/
  | deny (retryAt : Time)
  deriving DecidableEq, Repr

/-- Error returned to a client when a request is rate-limited. -/
structure RateLimited (Time : Type u) where
  /-- The time at which the caller may retry. -/
  retryAt : Time
  deriving DecidableEq, Repr

/-- The rate-limiting effect: charge `cost` units against `key`, receiving a `RateDecision`. -/
abbrev RateLimitE (Key Time : Type u) : PFunctor.{u, u} where
  A := Key × Nat
  B _ := RateDecision Time

/-- Policy describing how each request of `Api` is bucketed and charged. -/
structure ThrottleConfig (Api : PFunctor.{uA, u}) (Key : Type u) where
  /-- Bucket key for request `a`; `none` exempts the request from rate limiting. -/
  key : Api.A → Option Key
  /-- Cost charged for request `a`. -/
  cost : Api.A → Nat := fun _ ↦ 1

/-- Rate-limiting middleware implementing `Api.withExcept (RateLimited Time)` over
`Api + RateLimitE Key Time`. -/
@[simps]
def throttle {Api : PFunctor.{uA, u}} {Key Time : Type u} (cfg : ThrottleConfig Api Key) :
    Middleware.{u, uA, max uA u} (Api.withExcept (RateLimited Time))
      (Api + RateLimitE Key Time) where
  toFun a :=
    match cfg.key a with
    | none =>
      FreeM.liftBind (.inl a) fun b ↦
        FreeM.pure (.ok b)
    | some k =>
      FreeM.liftBind (.inr (k, cfg.cost a)) fun
        | .allow =>
          FreeM.liftBind (.inl a) fun b ↦
            FreeM.pure (.ok b)
        | .deny retryAt =>
          FreeM.pure (.error ⟨retryAt⟩)

section Laws

variable {Api : PFunctor.{uA, u}} {Key Time : Type u}
variable {m : Type u → Type v} [Monad m]

/-- An unkeyed request bypasses the limiter and is forwarded directly to `app`. -/
theorem throttle_unkeyed [LawfulMonad m] (cfg : ThrottleConfig Api Key)
    (app : Handler m Api) (limiter : Handler m (RateLimitE Key Time))
    (a : Api.A) (hk : cfg.key a = none) :
    ((throttle (Time := Time) cfg).wrap (Handler.sum app limiter)) a =
      Except.ok <$> app a := by
  simp only [Handler.comp_apply, throttle_apply, hk, PFunctor.FreeM.liftM_liftBind,
    map_eq_pure_bind]
  rfl

/-- A keyed request consults `limiter` first and calls `app` only when allowed. -/
theorem throttle_keyed (cfg : ThrottleConfig Api Key)
    (app : Handler m Api) (limiter : Handler m (RateLimitE Key Time))
    (a : Api.A) (k : Key) (hk : cfg.key a = some k) :
    ((throttle (Time := Time) cfg).wrap (Handler.sum app limiter)) a =
      limiter (k, cfg.cost a) >>= fun
        | .allow => app a >>= fun b ↦ pure (.ok b)
        | .deny retryAt => pure (.error ⟨retryAt⟩) := by
  simp only [Handler.comp_apply, throttle_apply, hk, PFunctor.FreeM.liftM_liftBind]
  refine bind_congr fun
    | .allow => by simp only [PFunctor.FreeM.liftM_liftBind]; rfl
    | .deny _ => rfl

/-- When the limiter allows a keyed request, it is forwarded to `app`. -/
theorem throttle_allow [LawfulMonad m] (cfg : ThrottleConfig Api Key)
    (app : Handler m Api) (limiter : Handler m (RateLimitE Key Time))
    (a : Api.A) (k : Key) (hk : cfg.key a = some k)
    (hallow : limiter (k, cfg.cost a) = pure .allow) :
    ((throttle (Time := Time) cfg).wrap (Handler.sum app limiter)) a =
      Except.ok <$> app a := by
  rw [throttle_keyed cfg app limiter a k hk, hallow, pure_bind, map_eq_pure_bind]

/-- When the limiter denies a keyed request, `throttle` returns `.error ⟨retryAt⟩` without
calling `app`. -/
theorem throttle_deny [LawfulMonad m] (cfg : ThrottleConfig Api Key)
    (app : Handler m Api) (limiter : Handler m (RateLimitE Key Time))
    (a : Api.A) (k : Key) (retryAt : Time) (hk : cfg.key a = some k)
    (hdeny : limiter (k, cfg.cost a) = pure (.deny retryAt)) :
    ((throttle (Time := Time) cfg).wrap (Handler.sum app limiter)) a =
      pure (.error ⟨retryAt⟩) := by
  rw [throttle_keyed cfg app limiter a k hk, hdeny, pure_bind]

/-- Under any application cost assignment `appCost` (with zero cost for the limiter call),
`throttle` stays within `appCost a` for every request `a`. -/
theorem throttle_withinCharge (cfg : ThrottleConfig Api Key) (appCost : Api.A → Nat) :
    (throttle (Time := Time) cfg).WithinCharge (Sum.elim appCost (fun _ ↦ 0)) appCost := by
  intro a
  cases hk : cfg.key a with
  | none =>
    simp [throttle_apply, hk]
  | some _ =>
    simp only [throttle_apply, hk, FreeM.isChargeBound_liftBind_iff, Sum.elim_inr, Nat.add_zero]
    refine ⟨Nat.zero_le _, fun
      | .allow => by simp
      | .deny _ => by simp⟩

end Laws

end PolyFunServer.Throttle
