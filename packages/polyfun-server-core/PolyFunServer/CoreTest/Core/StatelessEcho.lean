import PolyFunServer.Core

/-!
# Stateless echo protocol test (`Protocol Unit`, `do`-notation, and effect sums)

Exercises `Protocol.ofPFunctor`, `Protocol.call` with `PolyFun`'s deterministic
`do`-notation, `ClientIndexed` with `FreeM₂` `do`-notation and `runSessionIndexed`,
`HasEffect` directly in `StateM` and `ReaderT` (via `MonadLift`), automatic
`HasEffect` sum composition (`KvEffect + LogEffect`), `SubEffect` in
`PFunctor.FreeM`, and both `runSession_eq_liftM_toSigmaFreeM` and
`runSessionVal_eq_liftM_toSigmaFreeM`.
-/

namespace PolyFunServer.CoreTest.Core.StatelessEcho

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

/-- Polynomial signature for simple append-only logging. -/
def LogEffect : PFunctor.{0, 0} where
  A := String
  B _ := Unit

/-- Combined effect signature exercised through `hasEffectSum`. -/
abbrev AppEffect := KvEffect + LogEffect

/-- Stateless echo/KV protocol interface (`Protocol Unit`). -/
def KvProtocol : Protocol Unit :=
  Protocol.ofPFunctor KvEffect fun
    | .get _   => .borrow
    | .put _ _ => .spawn

/-- Monad-polymorphic server using `[HasEffect KvEffect m]`. -/
def kvServer {m : Type → Type} [Monad m] [HasEffect KvEffect m] : KvProtocol.Server m :=
  Server.mkCurried fun _ op ↦ perform KvEffect op

/-- Monad-polymorphic server using `[HasEffect AppEffect m]` (sum capability). -/
def loggingKvServer {m : Type → Type} [Monad m] [HasEffect KvEffect m] [HasEffect LogEffect m] :
    KvProtocol.Server m :=
  Server.mkCurried fun _ ↦ fun
    | .put k v => do
        perform AppEffect (.inr s!"put:{k}={v}")
        perform AppEffect (.inl (.put k v))
    | .get k => do
        perform AppEffect (.inr s!"get:{k}")
        perform AppEffect (.inl (.get k))

/-- Combined in-memory state holding KV entries and emitted log lines. -/
structure MemState where
  /-- Stored key-value bindings. -/
  kv : List (String × String) := []
  /-- Emitted log lines in reverse insertion order. -/
  logs : List String := []
  deriving DecidableEq, Repr

/-- Pure `StateM MemState` capability handler for `KvEffect` (zero `FreeM` allocation). -/
instance : HasEffect KvEffect (StateM MemState) where
  handler := ⟨fun
    | .get k   => do pure ((← get).kv.lookup k)
    | .put k v => modify fun st ↦ { st with kv := (k, v) :: st.kv }⟩

/-- Pure `StateM MemState` capability handler for `LogEffect`. -/
instance : HasEffect LogEffect (StateM MemState) where
  handler := ⟨fun msg ↦ modify fun st ↦ { st with logs := msg :: st.logs }⟩

/-- Sample two-step client built with `PolyFun`'s deterministic `do`-notation. -/
def putThenGet : Client KvProtocol () (Option String) := do
  let _ ← KvProtocol.call () (.put "greeting" "hello")
  let res ← KvProtocol.call () (.get "greeting")
  pure res

/-- Same two-step client built with `ClientIndexed` (`FreeM₂`) `do`-notation. -/
def putThenGetIndexed : ClientIndexed KvProtocol () () (Option String) := do
  let _ ← IPFunctor.FreeM₂.liftBind (P := KvProtocol.toIPFunctor) (.put "greeting" "hi")
    (fun _ ↦ IPFunctor.FreeM₂.pure ())
  let res ← IPFunctor.FreeM₂.liftBind (P := KvProtocol.toIPFunctor) (.get "greeting")
    IPFunctor.FreeM₂.pure
  pure res

#guard Id.run ((runSessionVal (kvServer (m := StateM MemState)) putThenGet).run {})
  == (some "hello", { kv := [("greeting", "hello")], logs := [] })

#guard Id.run ((runSessionIndexed (kvServer (m := StateM MemState)) putThenGetIndexed).run {})
  == (some "hi", { kv := [("greeting", "hi")], logs := [] })

-- Verify `hasEffectSum` dispatches both `KvEffect` and `LogEffect`.
#guard Id.run ((runSessionVal (loggingKvServer (m := StateM MemState)) putThenGet).run {})
  == (some "hello",
      { kv := [("greeting", "hello")]
        logs := ["get:greeting", "put:greeting=hello"] })

-- Verify `hasEffectMonadLift` lifts `HasEffect` automatically into `ReaderT`.
#guard Id.run (((runSessionVal (loggingKvServer (m := ReaderT String (StateM MemState)))
  putThenGet).run "ctx").run {})
  == (some "hello",
      { kv := [("greeting", "hello")]
        logs := ["get:greeting", "put:greeting=hello"] })

/-- Same server instantiated at `PFunctor.FreeM AppEffect` via `SubEffect`. -/
def freeProgram : PFunctor.FreeM AppEffect (Option String) :=
  runSessionVal (loggingKvServer (m := PFunctor.FreeM AppEffect)) putThenGet

/-- Run the free program through the synthesized `HasEffect AppEffect (StateM MemState)`. -/
def freeResult : Option String × MemState :=
  Id.run ((PFunctor.FreeM.liftM (m := StateM MemState)
    (HasEffect.handler (E := AppEffect)) freeProgram).run {})

#guard freeResult
  == (some "hello",
      { kv := [("greeting", "hello")]
        logs := ["get:greeting", "put:greeting=hello"] })

/-- Verify `runSession_eq_liftM_toSigmaFreeM` applies to `putThenGet`. -/
theorem putThenGet_eq_sigma :
    runSession (kvServer (m := StateM MemState)) putThenGet =
      (IPFunctor.IFreeM.toSigmaFreeM KvProtocol.toIPFunctor putThenGet).liftM
        (kvServer (m := StateM MemState)) :=
  runSession_eq_liftM_toSigmaFreeM _ _

/-- Verify `runSessionVal_eq_liftM_toSigmaFreeM` applies to `putThenGet`. -/
theorem putThenGet_val_eq_sigma :
    runSessionVal (kvServer (m := StateM MemState)) putThenGet =
      (IPFunctor.FreeM.toSigmaFreeM KvProtocol.toIPFunctor putThenGet).liftM
        (kvServer (m := StateM MemState)) :=
  runSessionVal_eq_liftM_toSigmaFreeM _ _

-- Verify `get` uses `.borrow` and `put` uses `.spawn`.
#guard KvProtocol.usage () (.get "k") == .borrow
#guard KvProtocol.usage () (.put "k" "v") == .spawn

end PolyFunServer.CoreTest.Core.StatelessEcho
