import LSpec
import PolyFunServer.Core

/-!
# Multi-round branching session test (`Core.focus` & `TransitionSpec.sum`)

Constructs a 2FA + transfer workflow by composing two independent
`TransitionSpec`s via `TransitionSpec.focus` (delegating to `Core.focus`)
and `TransitionSpec.sum`, typing sub-protocol handlers directly as `Server spec m`,
lifting servers via `Server.focus` / `Server.sum` / `Server.comapReindexing`,
lifting a standalone client via `IPFunctor.IFreeM.reindex`, and checking
`runSession_attachSteps`, `runSessionId_reachable`, and `Core.toSigmaFreeM_reindex`.
-/

namespace PolyFunServer.CoreTest.Core.BranchingSession

open LSpec PolyFunServer.Core

/-- Authenticated caller identity carried inside protocol state. -/
abbrev UserId := Nat

/-- Transfer draft identifier. -/
abbrev DraftId := Nat

/-- Standalone authentication sub-protocol state. -/
inductive AuthPhase : Type where
  /-- Unauthenticated initial phase. -/
  | anon
  /-- MFA challenge awaiting a 6-digit OTP with remaining retries. -/
  | mfaPending (uid : UserId) (triesLeft : Nat)
  deriving DecidableEq, Repr

/-- Standalone authentication requests. -/
inductive AuthReq : AuthPhase → Type where
  /-- Submit credentials in `.anon` (`.spawn`, branches on failure/success). -/
  | login (user : String) : AuthReq .anon
  /-- Submit an OTP code in `.mfaPending` (`.consume`, decrements retries). -/
  | verifyOtp (otp : String) {uid : UserId} {tries : Nat} :
      AuthReq (.mfaPending uid tries)

/-- Response type for each authentication request. -/
@[reducible] def AuthResp : (ph : AuthPhase) → AuthReq ph → Type
  | .anon, .login _ => Option UserId
  | .mfaPending _ _, .verifyOtp _ => Bool

/-- Next state for each authentication request and response. -/
@[reducible] def AuthNext : (ph : AuthPhase) → (r : AuthReq ph) → AuthResp ph r →
    Sum AuthPhase UserId
  | .anon, .login _, resp =>
      match (resp : Option UserId) with
      | none => .inl .anon
      | some uid => .inl (.mfaPending uid 2)
  | .mfaPending uid tries, .verifyOtp _, resp =>
      match (resp : Bool) with
      | true => .inr uid
      | false =>
          match tries with
          | 0 => .inl .anon
          | n + 1 => .inl (.mfaPending uid n)

/-- Auth sub-protocol exiting to `Sum AuthPhase UserId` upon MFA completion. -/
def authSpec : TransitionSpec AuthPhase (Sum AuthPhase UserId) where
  toIPFunctor := {
    A := AuthReq
    B := AuthResp
    src := AuthNext
  }
  usage := fun
    | .anon, .login _ => .spawn
    | .mfaPending _ _, .verifyOtp _ => .consume

/-- Standalone transfer workflow state. -/
inductive FlowPhase : Type where
  /-- No active draft. -/
  | idle
  /-- Pending single-use draft awaiting execute or cancel. -/
  | draft (id : DraftId)
  /-- Completed or cancelled draft. -/
  | done (id : DraftId) (executed : Bool)
  deriving DecidableEq, Repr

/-- Transfer workflow requests. -/
inductive FlowReq : FlowPhase → Type where
  /-- Read-only status query (`.borrow`). -/
  | status {p : FlowPhase} : FlowReq p
  /-- Spawn a fresh draft token from `.idle` (`.spawn`). -/
  | createDraft (id : DraftId) : FlowReq .idle
  /-- Execute pending draft (`.consume`). -/
  | execute {id : DraftId} : FlowReq (.draft id)
  /-- Cancel pending draft (`.consume`). -/
  | cancel {id : DraftId} : FlowReq (.draft id)

/-- Transfer sub-protocol preserving the authenticated `UserId`. -/
def transferSpec : TransitionSpec (UserId × FlowPhase) (UserId × FlowPhase) where
  toIPFunctor := {
    A := fun (_, fl) ↦ FlowReq fl
    B := fun
      | (_, _), .status => String
      | (_, .idle), .createDraft _ => Unit
      | (_, .draft _), .execute => Unit
      | (_, .draft _), .cancel => Unit
    src := fun
      | (uid, fl), .status, _ => (uid, fl)
      | (uid, .idle), .createDraft id, () => (uid, .draft id)
      | (uid, .draft id), .execute, () => (uid, .done id true)
      | (uid, .draft id), .cancel, () => (uid, .done id false)
  }
  usage := fun
    | (_, _), .status => .borrow
    | (_, .idle), .createDraft _ => .spawn
    | (_, .draft _), .execute => .consume
    | (_, .draft _), .cancel => .consume

/-- Global session state combining `AuthPhase` and `UserId × FlowPhase`. -/
inductive AppState : Type where
  /-- Pre-authentication phase. -/
  | unauthed (phase : AuthPhase)
  /-- Authenticated session with active workflow phase. -/
  | active (uid : UserId) (flow : FlowPhase)
  deriving DecidableEq, Repr

/-- Projection from `AppState` to `AuthPhase`. -/
def previewAuth : AppState → Option AuthPhase
  | .unauthed ph => some ph
  | .active _ _  => none

/-- State update wiring `AuthPhase` or completed `UserId` back into `AppState`. -/
def updateAuth (_ : AppState) : Sum AuthPhase UserId → AppState
  | .inl ph  => .unauthed ph
  | .inr uid => .active uid .idle

/-- Projection from `AppState` to `UserId × FlowPhase`. -/
def previewTransfer : AppState → Option (UserId × FlowPhase)
  | .unauthed _    => none
  | .active uid fl => some (uid, fl)

/-- State update putting an updated `(uid, fl')` back into `AppState`. -/
def updateTransfer (_ : AppState) (s : UserId × FlowPhase) : AppState :=
  .active s.1 s.2

/-- Composed transition specification using `TransitionSpec.focus` and `sum`. -/
def appSpec : TransitionSpec AppState AppState :=
  (authSpec.focus previewAuth updateAuth).sum
    (transferSpec.focus previewTransfer updateTransfer)

/-- Full rooted application protocol with proved `borrow_stays`. -/
def appProtocol : Protocol AppState where
  toTransitionSpec := appSpec
  init := .unauthed .anon
  borrow_stays := by
    intro s r resp hu
    cases r with
    | inl rAuth =>
        rcases rAuth with ⟨⟨ph, hph⟩, req⟩
        cases req <;> cases hu
    | inr rTx =>
        rcases rTx with ⟨⟨⟨uid, fl⟩, hfl⟩, req⟩
        cases req with
        | status =>
            cases s with
            | unauthed _ => cases hfl
            | active uid' fl' =>
                simp only [previewTransfer, Option.some.injEq, Prod.mk.injEq] at hfl
                rcases hfl with ⟨rfl, rfl⟩
                rfl
        | createDraft _ => cases hu
        | execute => cases hu
        | cancel => cases hu

/-- Standalone handler typed directly as `Server authSpec Id`. -/
def authHandler : Server authSpec Id where
  toFun
    | ⟨.anon, .login "alice"⟩ => some 42
    | ⟨.anon, .login _⟩ => none
    | ⟨.mfaPending _ _, .verifyOtp "123456"⟩ => true
    | ⟨.mfaPending _ _, .verifyOtp _⟩ => false

/-- Standalone handler typed directly as `Server transferSpec Id`. -/
def transferHandler : Server transferSpec Id where
  toFun
    | ⟨(_, .idle), .status⟩ => "idle"
    | ⟨(_, .draft id), .status⟩ => s!"draft:{id}"
    | ⟨(_, .done id true), .status⟩ => s!"executed:{id}"
    | ⟨(_, .done id false), .status⟩ => s!"cancelled:{id}"
    | ⟨(_, .idle), .createDraft _⟩ => ()
    | ⟨(_, .draft _), .execute⟩ => ()
    | ⟨(_, .draft _), .cancel⟩ => ()

/-- Lifted global server assembled via `Server.sum` and `Server.focus`. -/
def appServer : appProtocol.Server Id :=
  Server.sum
    (Server.focus previewAuth updateAuth authHandler)
    (Server.focus previewTransfer updateTransfer transferHandler)

/-- Helper embedding an auth request into `appProtocol`. -/
def callAuth {ph : AuthPhase} (req : AuthReq ph) :
    appProtocol.Req (.unauthed ph) :=
  .inl ⟨⟨ph, rfl⟩, req⟩

/-- Helper embedding a transfer request into `appProtocol`. -/
def callTransfer {uid : UserId} {fl : FlowPhase} (req : FlowReq fl) :
    appProtocol.Req (.active uid fl) :=
  .inr ⟨⟨(uid, fl), rfl⟩, req⟩

/-- Full multi-round branching session:
login → wrong OTP (tries 2 → 1) → valid OTP → create draft 7 → execute → status. -/
def fullFlow : Client appProtocol (.unauthed .anon) String :=
  IPFunctor.IFreeM.liftBind (callAuth (.login "alice")) fun
    | none => IPFunctor.IFreeM.pure "login-failed"
    | some uid =>
      IPFunctor.IFreeM.liftBind (callAuth (.verifyOtp "000000" (uid := uid) (tries := 2))) fun
        | true => IPFunctor.IFreeM.pure "unexpected"
        | false =>
          IPFunctor.IFreeM.liftBind (callAuth (.verifyOtp "123456" (uid := uid) (tries := 1))) fun
            | false => IPFunctor.IFreeM.pure "otp-failed"
            | true =>
              IPFunctor.IFreeM.liftBind (callTransfer (.createDraft 7)) fun () ↦
                IPFunctor.IFreeM.liftBind (callTransfer .execute) fun () ↦
                  IPFunctor.IFreeM.liftBind (callTransfer .status) fun st ↦
                    IPFunctor.IFreeM.pure st

/-- Standalone reindexing embedding `transferSpec` into its focused view. -/
def transferFocusReindex :
    IPFunctor.Reindexing transferSpec.toIPFunctor
      (Core.focus previewTransfer updateTransfer transferSpec.toIPFunctor)
      (fun s : UserId × FlowPhase ↦ AppState.active s.1 s.2) :=
  Core.focusReindexing previewTransfer updateTransfer
    (fun s : UserId × FlowPhase ↦ AppState.active s.1 s.2)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) transferSpec.toIPFunctor

/-- Standalone transfer client over `transferSpec`. -/
def standaloneTransferClient :
    IPFunctor.IFreeM transferSpec.toIPFunctor (fun _ ↦ String) (42, .idle) :=
  IPFunctor.IFreeM.liftBind (.createDraft 9) fun () ↦
    IPFunctor.IFreeM.liftBind .cancel fun () ↦
      IPFunctor.IFreeM.liftBind .status fun st ↦
        IPFunctor.IFreeM.pure st

/-- Lifted transfer client over the focused `transferSpec`. -/
def liftedTransferClient :
    IPFunctor.IFreeM (Core.focus previewTransfer updateTransfer transferSpec.toIPFunctor)
      (fun _ ↦ String) (.active 42 .idle) :=
  IPFunctor.IFreeM.reindex transferFocusReindex (X := fun _ ↦ String) (fun _ s ↦ s)
    (s := (42, .idle)) standaloneTransferClient

/-- Focused transfer server. -/
def focusedTransferServer : Server (transferSpec.focus previewTransfer updateTransfer) Id :=
  Server.focus previewTransfer updateTransfer transferHandler

/-- Pulling the focused server back via `Server.comapReindexing` matches `transferHandler`. -/
def roundtrippedTransferServer : Server transferSpec Id :=
  Server.comapReindexing transferFocusReindex focusedTransferServer

/-- `LSpec` suite for `BranchingSession`. -/
def spec : Spec :=
  describe "BranchingSession" do
    it "runs composed auth + transfer workflow" do
      shouldBe (runSession appServer fullFlow).1 (.active 42 (.done 7 true))
      shouldBe (runSession appServer fullFlow).2 "executed:7"
      shouldBe (Id.run (runSessionVal appServer fullFlow)) "executed:7"
    it "lifts standalone transfer clients and pulls back focused servers" do
      shouldBe (Id.run (liftedTransferClient.mapM (fun s r ↦ focusedTransferServer ⟨s, r⟩)
        (fun s x ↦ (s, x)))) (.active 42 (.done 9 false), "cancelled:9")
      shouldBe (Id.run (standaloneTransferClient.mapM
        (fun s r ↦ roundtrippedTransferServer ⟨s, r⟩) (fun s x ↦ (s, x))))
        ((42, .done 9 false), "cancelled:9")

/-- Reachability of the final state holds automatically via `runSessionId_reachable`. -/
theorem fullFlow_reachable : appProtocol.Reachable (runSession appServer fullFlow).1 :=
  runSessionId_reachable appServer fullFlow .init

/-- `runSession_attachSteps` produces step-proof witnesses matching `runSession`. -/
theorem fullFlow_attachSteps_eq :
    (fun res : Σ s', PLift (appProtocol.toTransitionSpec.Steps (.unauthed .anon) s') × String ↦
        (⟨res.1, res.2.2⟩ : Σ _ : AppState, String)) <$>
      runSession appServer (ClientFamily.attachSteps fullFlow) =
    runSession appServer fullFlow :=
  runSession_attachSteps appServer fullFlow

/-- Verify `Core.toSigmaFreeM_reindex` commutes with `transferFocusReindex`. -/
theorem liftedTransfer_sigma_eq :
    IPFunctor.IFreeM.toSigmaFreeM
      (Core.focus previewTransfer updateTransfer transferSpec.toIPFunctor)
      liftedTransferClient =
    PFunctor.FreeM.map
      (fun p : Σ _ : UserId × FlowPhase, String ↦
        (⟨AppState.active p.1.1 p.1.2, p.2⟩ : Σ _ : AppState, String))
      ((IPFunctor.IFreeM.toSigmaFreeM transferSpec.toIPFunctor standaloneTransferClient).mapLens
        (Core.reindexingSigmaLens transferFocusReindex)) :=
  Core.toSigmaFreeM_reindex transferFocusReindex
    (Y := fun _ ↦ String) (fun _ s ↦ s) standaloneTransferClient

end PolyFunServer.CoreTest.Core.BranchingSession
