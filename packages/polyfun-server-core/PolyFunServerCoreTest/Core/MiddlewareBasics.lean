import PolyFunServer.Core
import PolyFun.PFunctor.Handler.CacheMeter

/-!
# Middleware smoke tests

Exercises `Middleware.apply`, `Middleware.andThen`, `Middleware.sumMap`, `Middleware.onLeft`,
`Middleware.onRight`, `WithCtx`, `ClockE.read`, `IPFunctor.CommandSubstitution.toMiddleware`,
`Handler.cache` used as a stateful middleware through `Stateful.link`, and `Protocol.withError`.
-/

namespace PolyFunServerCoreTest.Core.MiddlewareBasics

open PolyFunServer.Core PFunctor

set_option linter.hashCommand false

/-- A one-endpoint API: send a number, get a number back. -/
abbrev NumApi : PFunctor.{0, 0} := ⟨Nat, fun _ ↦ Nat⟩

/-- A second API used as the right summand. -/
abbrev NameApi : PFunctor.{0, 0} := ⟨String, fun _ ↦ String⟩

/-- The application server: doubles its input. -/
def double : Handler Id NumApi := ⟨fun n ↦ pure (2 * n)⟩

/-- A string endpoint server: appends `"!"`. -/
def shout : Handler Id NameApi := ⟨fun s ↦ pure (s ++ "!")⟩

/-- A middleware that increments every request before forwarding it and every answer after. -/
def bump : Middleware NumApi NumApi :=
  ⟨fun n ↦ (· + 1) <$> (FreeM.lift (P := NumApi) (n + 1))⟩

/-- A middleware that answers by calling the inner API twice and adding the answers. -/
def twice : Middleware NumApi NumApi :=
  ⟨fun n ↦ do
    let a ← FreeM.lift (P := NumApi) n
    let b ← FreeM.lift (P := NumApi) n
    pure (a + b)⟩

/-- A middleware that wraps string requests in brackets. -/
def bracket : Middleware NameApi NameApi :=
  ⟨fun s ↦ FreeM.lift (P := NameApi) s!"[{s}]"⟩

#guard (Id.run ((bump.apply double).toFun 3) : Nat) == 9
#guard (Id.run (((bump.andThen twice).apply double).toFun 3) : Nat) == 17
#guard (Id.run (((twice.andThen bump).apply double).toFun 3) : Nat) == 18

/-- `onLeft` applies `bump` to the numeric endpoint only. -/
def mixed : Handler Id (NumApi + NameApi : PFunctor.{0, 0}) :=
  (Middleware.onLeft bump).apply (Handler.sum double shout)

#guard (Id.run (mixed.toFun (Sum.inl 3)) : Nat) == 9
#guard (Id.run (mixed.toFun (Sum.inr "hi")) : String) == "hi!"

/-- `onRight` applies `bracket` to the string endpoint only. -/
def mixedRight : Handler Id (NumApi + NameApi : PFunctor.{0, 0}) :=
  (Middleware.onRight bracket).apply (Handler.sum double shout)

#guard (Id.run (mixedRight.toFun (Sum.inl 3)) : Nat) == 6
#guard (Id.run (mixedRight.toFun (Sum.inr "hi")) : String) == "[hi]!"

/-- `sumMap` applies independent middleware to both summands. -/
def mixedBoth : Handler Id (NumApi + NameApi : PFunctor.{0, 0}) :=
  (Middleware.sumMap bump bracket).apply (Handler.sum double shout)

#guard (Id.run (mixedBoth.toFun (Sum.inl 3)) : Nat) == 9
#guard (Id.run (mixedBoth.toFun (Sum.inr "hi")) : String) == "[hi]!"

/-- `WithCtx.curryEquiv` and `WithCtx.provide` compose directly with handlers. -/
def ctxSrv : Handler Id (WithCtx Nat NumApi) :=
  (WithCtx.curryEquiv Nat NumApi).symm fun c ↦ ⟨fun n ↦ pure (c + n)⟩

#guard (Id.run ((ctxSrv.comapLens (WithCtx.provide NumApi 10)).toFun 4) : Nat) == 14

-- `ClockE.read` dispatches through `HasEffect (ClockE Nat)`.
#guard (Id.run ((ClockE.read (Time := Nat) (m := FreeM (ClockE Nat))).liftM
  (ClockE.const 42)) : Nat) == 42

/-- `toMiddleware` on a lens substitution matches `Handler.ofLens`. -/
example {P Q : IPFunctor.Endo.{0, 0, 0} Nat} (l : IPFunctor.Lens P Q) :
    l.toSubstitution.toMiddleware = Handler.ofLens l.sigmaLens :=
  IPFunctor.CommandSubstitution.toMiddleware_toSubstitution l

/-- A server in `StateM Nat` that counts how many times it is called. -/
def countingDouble : Handler (StateM Nat) NumApi :=
  ⟨fun n ↦ modifyGet fun k ↦ (2 * n, k + 1)⟩

/-- A client that asks the same question three times. -/
def askThrice : FreeM NumApi Nat := do
  let a ← FreeM.lift (P := NumApi) 5
  let b ← FreeM.lift (P := NumApi) 5
  let c ← FreeM.lift (P := NumApi) 5
  pure (a + b + c)

/-- Memoizing handler linked in front of the counting server. -/
def cached := (Handler.cache (P := NumApi)).link countingDouble

-- Through the cache the answer is unchanged but the server is called only once.
#guard
  let (answer, _cache, calls) := ((askThrice.liftM cached).run ([], 0)).run
  answer = 30 ∧ calls = 1
#guard
  let (answer, calls) := ((askThrice.liftM countingDouble).run 0).run
  answer = 30 ∧ calls = 3

/-- `Protocol.withError` lets an error leave the state unchanged. -/
example (P : Protocol.{0, 0, 0} Nat) (s : Nat) (r : P.Req s) :
    (P.withError String).next s r (.error "nope") = s := rfl

end PolyFunServerCoreTest.Core.MiddlewareBasics
