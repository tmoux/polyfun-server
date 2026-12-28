import PolyFunServer.Core

/-!
# Stateless echo protocol test (`Protocol Unit`, `do`-notation, and effect handlers)

Exercises `Protocol.ofPFunctor`, `Protocol.call` with `PolyFun`'s deterministic
`do`-notation, `ClientIndexed` with `FreeM₂` `do`-notation and `runSessionIndexed`,
`PFunctor.Handler` directly in `StateM` and lifted into `ReaderT`,
`PFunctor.Handler.sum` composition (`KvEffect + LogEffect`), and both
`runSession_eq_liftM_toSigmaFreeM` and `runSessionVal_eq_liftM_toSigmaFreeM`.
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

/-- Combined effect signature composed via `PFunctor.Handler.sum`. -/
abbrev AppEffect := KvEffect + LogEffect

/-- Stateless echo/KV protocol interface (`Protocol Unit`). -/
def KvProtocol : Protocol Unit :=
  Protocol.ofPFunctor KvEffect fun
    | .get _   => .borrow
    | .put _ _ => .spawn

/-- Combined in-memory state holding KV entries and emitted log lines. -/
structure MemState where
  /-- Stored key-value bindings. -/
  kv : List (String × String) := []
  /-- Emitted log lines in reverse insertion order. -/
  logs : List String := []
  deriving DecidableEq, Repr

/-- Pure `StateM MemState` handler for `KvEffect`. -/
def kvHandler : PFunctor.Handler (StateM MemState) KvEffect :=
  ⟨fun
    | .get k   => do pure ((← get).kv.lookup k)
    | .put k v => modify fun st ↦ { st with kv := (k, v) :: st.kv }⟩

/-- Pure `StateM MemState` handler for `LogEffect`. -/
def logHandler : PFunctor.Handler (StateM MemState) LogEffect :=
  ⟨fun msg ↦ modify fun st ↦ { st with logs := msg :: st.logs }⟩

/-- Combined effect handler built with `PFunctor.Handler.sum`. -/
def appHandler : PFunctor.Handler (StateM MemState) AppEffect :=
  PFunctor.Handler.sum kvHandler logHandler

/-- Server backed directly by a `KvEffect` handler. -/
def kvServer {m : Type → Type} (h : PFunctor.Handler m KvEffect) : KvProtocol.Server m :=
  Server.mkCurried fun _ op ↦ h op

/-- Server backed by an `AppEffect` handler (logging every KV operation). -/
def loggingKvServer {m : Type → Type} [Monad m] (h : PFunctor.Handler m AppEffect) :
    KvProtocol.Server m :=
  Server.mkCurried fun _ ↦ fun
    | .put k v => do
        h (.inr s!"put:{k}={v}")
        h (.inl (.put k v))
    | .get k => do
        h (.inr s!"get:{k}")
        h (.inl (.get k))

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

#guard Id.run ((runSessionVal (kvServer kvHandler) putThenGet).run {})
  == (some "hello", { kv := [("greeting", "hello")], logs := [] })

#guard Id.run ((runSessionIndexed (kvServer kvHandler) putThenGetIndexed).run {})
  == (some "hi", { kv := [("greeting", "hi")], logs := [] })

-- Verify `PFunctor.Handler.sum` dispatches both `KvEffect` and `LogEffect`.
#guard Id.run ((runSessionVal (loggingKvServer appHandler) putThenGet).run {})
  == (some "hello",
      { kv := [("greeting", "hello")]
        logs := ["get:greeting", "put:greeting=hello"] })

-- Verify handlers lift cleanly into `ReaderT`.
def readerAppHandler : PFunctor.Handler (ReaderT String (StateM MemState)) AppEffect :=
  ⟨fun op ↦ liftM (appHandler op)⟩

#guard Id.run (((runSessionVal (loggingKvServer readerAppHandler) putThenGet).run "ctx").run {})
  == (some "hello",
      { kv := [("greeting", "hello")]
        logs := ["get:greeting", "put:greeting=hello"] })

/-- Same server instantiated at `PFunctor.FreeM AppEffect`. -/
def freeProgram : PFunctor.FreeM AppEffect (Option String) :=
  runSessionVal (loggingKvServer (PFunctor.Handler.id AppEffect)) putThenGet

/-- Run the free program through `appHandler`. -/
def freeResult : Option String × MemState :=
  Id.run ((PFunctor.FreeM.liftM (m := StateM MemState) appHandler freeProgram).run {})

#guard freeResult
  == (some "hello",
      { kv := [("greeting", "hello")]
        logs := ["get:greeting", "put:greeting=hello"] })

/-- Verify `runSession_eq_liftM_toSigmaFreeM` applies to `putThenGet`. -/
theorem putThenGet_eq_sigma :
    runSession (kvServer kvHandler) putThenGet =
      (IPFunctor.IFreeM.toSigmaFreeM KvProtocol.toIPFunctor putThenGet).liftM
        (kvServer kvHandler) :=
  runSession_eq_liftM_toSigmaFreeM _ _

/-- Verify `runSessionVal_eq_liftM_toSigmaFreeM` applies to `putThenGet`. -/
theorem putThenGet_val_eq_sigma :
    runSessionVal (kvServer kvHandler) putThenGet =
      (IPFunctor.FreeM.toSigmaFreeM KvProtocol.toIPFunctor putThenGet).liftM
        (kvServer kvHandler) :=
  runSessionVal_eq_liftM_toSigmaFreeM _ _

-- Verify `get` uses `.borrow` and `put` uses `.spawn`.
#guard KvProtocol.usage () (.get "k") == .borrow
#guard KvProtocol.usage () (.put "k" "v") == .spawn

end PolyFunServer.CoreTest.Core.StatelessEcho
