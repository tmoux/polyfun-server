/-
Copyright (c) 2026 polyfun-server Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PolyFunServer.Core

/-!
# Stateless echo protocol test (`Protocol Unit` + zero-`FreeM` effects)

Exercises `Protocol.ofPFunctor`, `HasEffect` directly in `StateM` (no `FreeM`
tree), `HasEffect` via `SubEffect` in `PFunctor.FreeM`, and
`runSession_eq_liftM_toSigmaFreeM`.
-/

namespace PolyFunServerCoreTest.Core.StatelessEcho

open PolyFunServer.Core

set_option linter.hashCommand false

/-- Operations of a minimal in-memory key-value effect. -/
inductive KvOp : Type where
  /-- Look up a key. -/
  | get (key : String)
  /-- Store a key-value pair. -/
  | put (key : String) (val : String)
  deriving DecidableEq, Repr

/-- Polynomial signature for key-value storage. -/
def KvEffect : PFunctor.{0, 0} where
  A := KvOp
  B
    | .get _   => Option String
    | .put _ _ => Unit

/-- Stateless echo/KV protocol interface (`Protocol Unit`). -/
def KvProtocol : Protocol Unit :=
  Protocol.ofPFunctor KvEffect fun
    | .get _   => .borrow
    | .put _ _ => .spawn

/-- Monad-polymorphic server using `[HasEffect KvEffect m]`. -/
def kvServer {m : Type → Type} [Monad m] [HasEffect KvEffect m] : Server KvProtocol m :=
  Server.mkCurried fun _ op ↦ perform KvEffect op

/-- Pure `StateM` capability handler for `KvEffect` (zero `FreeM` allocation). -/
instance : HasEffect KvEffect (StateM (List (String × String))) where
  handler := ⟨fun
    | .get k   => do pure ((← get).lookup k)
    | .put k v => modify fun st ↦ (k, v) :: st⟩

/-- Sample two-step client: put `"greeting" ↦ "hello"`, then read it back. -/
def putThenGet : Client KvProtocol () (Option String) :=
  (KvProtocol.callFree (s := ()) (.put "greeting" "hello")).bind fun _ _ ↦
    KvProtocol.callFree (s := ()) (.get "greeting")

#guard Id.run ((runSessionVal (kvServer (m := StateM (List (String × String)))) putThenGet).run [])
  == (some "hello", [("greeting", "hello")])

/-- Same server instantiated at `PFunctor.FreeM KvEffect` via `SubEffect`. -/
def freeProgram : PFunctor.FreeM KvEffect (Option String) :=
  runSessionVal (kvServer (m := PFunctor.FreeM KvEffect)) putThenGet

/-- Run the free program through the same `StateM` handler. -/
def freeResult : Option String × List (String × String) :=
  Id.run ((PFunctor.FreeM.liftM (m := StateM (List (String × String)))
    (HasEffect.handler (E := KvEffect)) freeProgram).run [])

#guard freeResult == (some "hello", [("greeting", "hello")])

/-- Verify `runSession_eq_liftM_toSigmaFreeM` applies to `putThenGet`. -/
theorem putThenGet_eq_sigma :
    runSession (kvServer (m := StateM (List (String × String)))) putThenGet =
      (IPFunctor.IFreeM.toSigmaFreeM KvProtocol.toIPFunctor putThenGet).liftM
        (kvServer (m := StateM (List (String × String)))) :=
  runSession_eq_liftM_toSigmaFreeM _ _

-- Verify `get` uses `.borrow` and `put` uses `.spawn`.
#guard KvProtocol.usage () (.get "k") == .borrow
#guard KvProtocol.usage () (.put "k" "v") == .spawn

end PolyFunServerCoreTest.Core.StatelessEcho
