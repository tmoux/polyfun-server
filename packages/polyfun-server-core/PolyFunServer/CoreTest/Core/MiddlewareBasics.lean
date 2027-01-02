import LSpec
import PolyFunServer.Core
import PolyFun.PFunctor.Handler.CacheMeter

/-!
# Middleware smoke tests

Exercises `Middleware.wrap`, `Middleware.andThen`, `Middleware.sumMap`, `Middleware.onLeft`,
`Middleware.onRight`, `PFunctor.withContext`, `IPFunctor.CommandSubstitution.toMiddleware`,
`Handler.cache` used as a stateful middleware through `Stateful.link`, and `Protocol.withExcept`.
-/

namespace PolyFunServer.CoreTest.Core.MiddlewareBasics

open LSpec PolyFunServer.Core PFunctor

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

/-- `onLeft` applies `bump` to the numeric endpoint only. -/
def mixed : Handler Id (NumApi + NameApi : PFunctor.{0, 0}) :=
  (Middleware.onLeft bump).wrap (Handler.sum double shout)

/-- `onRight` applies `bracket` to the string endpoint only. -/
def mixedRight : Handler Id (NumApi + NameApi : PFunctor.{0, 0}) :=
  (Middleware.onRight bracket).wrap (Handler.sum double shout)

/-- `sumMap` applies independent middleware to both summands. -/
def mixedBoth : Handler Id (NumApi + NameApi : PFunctor.{0, 0}) :=
  (Middleware.sumMap bump bracket).wrap (Handler.sum double shout)

/-- `withContext.curryEquiv` and `withContext.provide` compose directly with handlers. -/
def ctxSrv : Handler Id (NumApi.withContext Nat) :=
  (withContext.curryEquiv NumApi Nat).symm fun c ↦ ⟨fun n ↦ pure (c + n)⟩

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

/-- `LSpec` suite for `MiddlewareBasics`. -/
def spec : Spec :=
  describe "MiddlewareBasics" do
    it "composes middleware via andThen" do
      shouldBe (Id.run ((bump.wrap double).toFun 3) : Nat) 9
      shouldBe (Id.run (((bump.andThen twice).wrap double).toFun 3) : Nat) 17
      shouldBe (Id.run (((twice.andThen bump).wrap double).toFun 3) : Nat) 18
    it "applies onLeft, onRight, sumMap, and withContext.provide" do
      shouldBe (Id.run (mixed.toFun (Sum.inl 3)) : Nat) 9
      shouldBe (Id.run (mixed.toFun (Sum.inr "hi")) : String) "hi!"
      shouldBe (Id.run (mixedRight.toFun (Sum.inl 3)) : Nat) 6
      shouldBe (Id.run (mixedRight.toFun (Sum.inr "hi")) : String) "[hi]!"
      shouldBe (Id.run (mixedBoth.toFun (Sum.inl 3)) : Nat) 9
      shouldBe (Id.run (mixedBoth.toFun (Sum.inr "hi")) : String) "[hi]!"
      shouldBe (Id.run ((ctxSrv.comapLens (withContext.provide NumApi 10)).toFun 4) : Nat) 14
    it "memoizes repeated calls via Handler.cache" do
      let (answerC, _cache, callsC) := ((askThrice.liftM cached).run ([], 0)).run
      shouldBe answerC 30
      shouldBe callsC 1
      let (answer, calls) := ((askThrice.liftM countingDouble).run 0).run
      shouldBe answer 30
      shouldBe calls 3

/-- `toMiddleware` on a lens substitution matches `Handler.ofLens`. -/
example {P Q : IPFunctor.Endo.{0, 0, 0} Nat} (l : IPFunctor.Lens P Q) :
    IPFunctor.CommandSubstitution.toMiddleware l.toSubstitution = Handler.ofLens l.toSigmaLens :=
  IPFunctor.CommandSubstitution.toMiddleware_toSubstitution l

/-- `Protocol.withExcept` lets an error leave the state unchanged. -/
example (P : Protocol.{0, 0, 0} Nat) (s : Nat) (r : P.Req s) :
    (P.withExcept String).next s r (.error "nope") = s := rfl

end PolyFunServer.CoreTest.Core.MiddlewareBasics
