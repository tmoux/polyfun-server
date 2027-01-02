module

public import PolyFunServer.Auth.Compile

/-!
# Ideal-world safety of the compiled stateless server

In the ideal world, token verification is symbolic: `IdealOracle.verify` may return `.ok c`
only for claims `c` previously minted by the server (`verify_unforgeable`). Every other
component — clock, identifier choice, wire formatting, application handler, and the sequence
of client envelopes — is completely arbitrary and adaptive.

Under this assumption, `SafeGhost` is preserved across every request:
* every minted token attests to a `P.Reachable` protocol state;
* every application call occurs at a `P.Reachable` state matching its parent claims;
* every `.consume` call with a token records its parent identifier in `spent`, with no duplicates;
* when `TokenPolicy.checkRevocationOnBorrow = true`, no call executes with an already-consumed ID;
* `.borrow` transitions never mint tokens (`runIdealStep_minted`), and errors leave ghost state
  unchanged (`runIdealStep_snd_eq_of_error`).
-/

@[expose] public section

namespace PolyFunServer.Auth.Safety

open PFunctor PolyFunServer.Core PolyFunServer.Auth

/-- A recorded call to the application server during an ideal-world execution. -/
structure AppEdge {S : Type} (P : Protocol.{0, 0, 0} S) (Id Time : Type) where
  /-- The verified parent token claims presented with the call, if any. -/
  parent : Option (TokenClaims S Id Time)
  /-- The protocol state at which the call executed. -/
  state : S
  /-- The decoded request. -/
  req : P.Req state
  /-- The response returned by the application oracle. -/
  resp : P.Resp state req

/-- Ghost state accumulated during an ideal-world execution. -/
structure Ghost {S : Type} (P : Protocol.{0, 0, 0} S) (Id Time : Type) where
  /-- All token claims minted so far (newest first). -/
  minted : List (TokenClaims S Id Time) := []
  /-- All revocation identifiers consumed so far. -/
  spent : List Id := []
  /-- All application calls executed so far (newest first). -/
  edges : List (AppEdge P Id Time) := []

/-- An arbitrary, adaptive ideal-world oracle whose only constraint is symbolic
unforgeability: `verify` returns claims only if they were previously minted. -/
structure IdealOracle {S : Type} (P : Protocol.{0, 0, 0} S) (Id Time Tok TokErr : Type) where
  /-- Clock reading for the current ghost state. -/
  clock : Ghost P Id Time → Time
  /-- Revocation identifier chosen when minting a token. -/
  pickId : Ghost P Id Time → S → Option Time → Id
  /-- Wire representation chosen for newly minted claims. -/
  formatTok : Ghost P Id Time → TokenClaims S Id Time → Tok
  /-- Symbolic verification oracle. -/
  verify : Ghost P Id Time → Tok → Except TokErr (TokenClaims S Id Time)
  /-- Unforgeability: only previously minted claims verify. -/
  verify_unforgeable : ∀ g tok c, verify g tok = .ok c → c ∈ g.minted
  /-- Application handler oracle. -/
  app : Ghost P Id Time → Option (TokenClaims S Id Time) → (s : S) → (r : P.Req s) → P.Resp s r

/-- The ideal-world backend handler over `Ghost`, assembled with `Handler.sum`. -/
def idealBackend {S Id Time Tok TokErr : Type} [DecidableEq Id] {P : Protocol.{0, 0, 0} S}
    (oracle : IdealOracle P Id Time Tok TokErr) :
    Handler.Stateful _root_.Id (Ghost P Id Time) (AuthServerE P Id Time Tok TokErr) :=
  let hApp : Handler.Stateful _root_.Id (Ghost P Id Time)
      (P.toIPFunctor.sigmaPFunctor.withContext (Option (TokenClaims S Id Time))) :=
    ⟨fun (ctx, ⟨s, r⟩) ↦ StateT.mk fun g ↦
      let resp := oracle.app g ctx s r
      (resp, { g with edges := ⟨ctx, s, r, resp⟩ :: g.edges })⟩
  let hClock : Handler.Stateful _root_.Id (Ghost P Id Time) (ClockE Time) :=
    ⟨fun _ ↦ StateT.mk fun g ↦ (oracle.clock g, g)⟩
  let hNull : Handler.Stateful _root_.Id (Ghost P Id Time) (NullifierE Id Time) :=
    ⟨fun
      | .burn id _ => StateT.mk fun g ↦
        if id ∈ g.spent then (.spent, g) else (.fresh, { g with spent := id :: g.spent })
      | .check id => StateT.mk fun g ↦
        (if id ∈ g.spent then .spent else .fresh, g)⟩
  let hIssue : Handler.Stateful _root_.Id (Ghost P Id Time) (IssueE S Time Tok) :=
    ⟨fun (s, exp) ↦ StateT.mk fun g ↦
      let c : TokenClaims S Id Time := ⟨s, oracle.pickId g s exp, exp⟩
      (oracle.formatTok g c, { g with minted := c :: g.minted })⟩
  let hVerify : Handler.Stateful _root_.Id (Ghost P Id Time) (VerifyE S Id Time Tok TokErr) :=
    ⟨fun tok ↦ StateT.mk fun g ↦ (oracle.verify g tok, g)⟩
  Handler.sum hApp (Handler.sum hClock (Handler.sum hNull (Handler.sum hIssue hVerify)))

/-- Process a single wire envelope against the compiled server in the ideal world. -/
def runIdealStep {S Id Time Tok Wire WireResp TokErr DErr : Type}
    [LE Time] [DecidableLE Time] [DecidableEq Id] {P : Protocol.{0, 0, 0} S}
    (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (env : TokenEnvelope Tok Wire)
    (g : Ghost P Id Time) :
    Except (AuthError TokErr DErr) (TokenReply Tok WireResp) × Ghost P Id Time :=
  ((compile cfg codec env).liftM (idealBackend oracle)).run g

/-- Process a sequence of wire envelopes against the compiled server in the ideal world. -/
def runIdealTrace {S Id Time Tok Wire WireResp TokErr DErr : Type}
    [LE Time] [DecidableLE Time] [DecidableEq Id] {P : Protocol.{0, 0, 0} S}
    (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) :
    List (TokenEnvelope Tok Wire) → Ghost P Id Time → Ghost P Id Time
  | [], g => g
  | env :: rest, g => runIdealTrace cfg codec oracle rest (runIdealStep cfg codec oracle env g).2

/-- Parent identifiers of all `.consume` calls in an edge list. -/
def consumedEdgeIds {S Id Time : Type} {P : Protocol.{0, 0, 0} S}
    (edges : List (AppEdge P Id Time)) : List Id :=
  edges.filterMap fun e ↦
    match e.parent with
    | some c => if (P.usage e.state e.req).consumes then some c.id else none
    | none => none

/-- Parent identifiers of all `.consume` calls recorded in `g`. -/
def consumedParentIds {S Id Time : Type} {P : Protocol.{0, 0, 0} S}
    (g : Ghost P Id Time) : List Id :=
  consumedEdgeIds g.edges

/-- Strengthened revocation invariant over recorded edges (newest first): no call uses a
parent token identifier that was already consumed by an earlier call. -/
def NoUseAfterConsume {S Id Time : Type} {P : Protocol.{0, 0, 0} S} :
    List (AppEdge P Id Time) → Prop
  | [] => True
  | e :: rest =>
    NoUseAfterConsume rest ∧
      ∀ c, e.parent = some c → c.id ∉ consumedEdgeIds rest

/-- Safety invariant for ideal-world ghost states. When `checkBorrow = true`, also guarantees
that no `.borrow` or `.spawn` call ever executes with an already-consumed token identifier. -/
structure SafeGhost {S Id Time : Type} {P : Protocol.{0, 0, 0} S}
    (checkBorrow : Bool := true) (g : Ghost P Id Time) : Prop where
  /-- Every minted claim carries a reachable protocol state. -/
  minted_reachable : ∀ c ∈ g.minted, P.Reachable c.state
  /-- Every executed application call is at a reachable state matching its parent claims (or
  `P.init` when no parent token was presented). -/
  edges_valid : ∀ e ∈ g.edges, P.Reachable e.state ∧
    match e.parent with
    | none => e.state = P.init
    | some c => c ∈ g.minted ∧ c.state = e.state
  /-- Every `.consume` call with a parent token has its parent's identifier in `spent`. -/
  consumed_spent : ∀ e ∈ g.edges, ∀ c, e.parent = some c → P.usage e.state e.req = .consume →
    c.id ∈ g.spent
  /-- No parent token identifier is ever consumed more than once. -/
  consume_nodup : (consumedParentIds g).Nodup
  /-- When borrow revocation checking is enabled, no call ever executes with a parent token
  identifier that was already consumed earlier. -/
  no_use_after_consume : checkBorrow = true → NoUseAfterConsume g.edges

/-- The initial empty ghost state is safe. -/
theorem safeGhost_empty {S Id Time : Type} {P : Protocol.{0, 0, 0} S}
    (checkBorrow : Bool := true) :
    SafeGhost checkBorrow ({} : Ghost P Id Time) where
  minted_reachable _ h := nomatch h
  edges_valid _ h := nomatch h
  consumed_spent _ h := nomatch h
  consume_nodup := by simp [consumedParentIds, consumedEdgeIds]
  no_use_after_consume _ := trivial

section BurnGhost

variable {S Id Time : Type} {P : Protocol.{0, 0, 0} S}

private def burnGhost (g : Ghost P Id Time) (claims : Option (TokenClaims S Id Time))
    (s : S) (r : P.Req s) : Ghost P Id Time :=
  match (P.usage s r).consumes, claims with
  | true, some c => { g with spent := c.id :: g.spent }
  | _, _ => g

private theorem burnGhost_minted (g : Ghost P Id Time) (claims : Option (TokenClaims S Id Time))
    (s : S) (r : P.Req s) : (burnGhost g claims s r).minted = g.minted := by
  unfold burnGhost; cases (P.usage s r).consumes <;> cases claims <;> rfl

private theorem burnGhost_edges (g : Ghost P Id Time) (claims : Option (TokenClaims S Id Time))
    (s : S) (r : P.Req s) : (burnGhost g claims s r).edges = g.edges := by
  unfold burnGhost; cases (P.usage s r).consumes <;> cases claims <;> rfl

private theorem burnGhost_safe {checkBorrow : Bool} (g : Ghost P Id Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s)
    (hsafe : SafeGhost checkBorrow g) :
    SafeGhost checkBorrow (burnGhost g claims s r) := by
  cases hcon : (P.usage s r).consumes <;> cases claims <;>
    (try simpa [burnGhost, hcon] using hsafe)
  simp only [burnGhost, hcon]
  exact ⟨hsafe.minted_reachable, hsafe.edges_valid,
    fun e he c' hp hu ↦ List.mem_cons_of_mem _ (hsafe.consumed_spent e he c' hp hu),
    hsafe.consume_nodup, hsafe.no_use_after_consume⟩

private theorem mem_spent_of_mem_consumed {checkBorrow : Bool} {g : Ghost P Id Time}
    (hsafe : SafeGhost checkBorrow g) {id : Id} (hmem : id ∈ consumedParentIds g) :
    id ∈ g.spent := by
  obtain ⟨e', he', heq⟩ := List.mem_filterMap.mp hmem
  cases hp : e'.parent with
  | none => simp [hp] at heq
  | some c' =>
    simp only [hp] at heq
    split at heq
    · rename_i hcon'
      exact Option.some.inj heq ▸
        hsafe.consumed_spent e' he' c' hp ((Usage.consumes_eq_true_iff _).mp hcon')
    · cases heq

private theorem pushEdge_consume_nodup {checkBorrow : Bool} (g : Ghost P Id Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (resp : P.Resp s r)
    (hsafe : SafeGhost checkBorrow g)
    (hfresh : ∀ c, claims = some c →
      ((P.usage s r).consumes = true ∨ checkBorrow = true) → c.id ∉ g.spent) :
    (consumedParentIds { burnGhost g claims s r with
      edges := ⟨claims, s, r, resp⟩ :: (burnGhost g claims s r).edges }).Nodup := by
  have h1 := (burnGhost_safe g claims s r hsafe).consume_nodup
  cases claims with
  | none =>
    simp only [consumedParentIds, consumedEdgeIds, List.filterMap_cons]
    exact h1
  | some c =>
    cases hcon : (P.usage s r).consumes with
    | false =>
      simp only [consumedParentIds, consumedEdgeIds, List.filterMap_cons, hcon,
        Bool.false_eq_true, ↓reduceIte]
      exact h1
    | true =>
      have hnot : c.id ∉ consumedParentIds (burnGhost g (some c) s r) := fun hcons ↦
        hfresh c rfl (Or.inl hcon) <| mem_spent_of_mem_consumed hsafe <| by
          simpa [consumedParentIds, burnGhost_edges] using hcons
      simp only [consumedParentIds, consumedEdgeIds, List.filterMap_cons, hcon, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨hnot, h1⟩

private theorem pushEdge_safe {checkBorrow : Bool} (g : Ghost P Id Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (resp : P.Resp s r)
    (hsafe : SafeGhost checkBorrow g) (hreach : P.Reachable s)
    (hparent : match claims with | none => s = P.init | some c => c ∈ g.minted ∧ c.state = s)
    (hfresh : ∀ c, claims = some c →
      ((P.usage s r).consumes = true ∨ checkBorrow = true) → c.id ∉ g.spent) :
    SafeGhost checkBorrow { burnGhost g claims s r with
      edges := ⟨claims, s, r, resp⟩ :: (burnGhost g claims s r).edges } where
  minted_reachable := (burnGhost_safe g claims s r hsafe).minted_reachable
  edges_valid e' he' := by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨hreach, by simpa [burnGhost_minted] using hparent⟩
    · exact (burnGhost_safe g claims s r hsafe).edges_valid e' he'
  consumed_spent e' he' c' hp hu := by
    rcases List.mem_cons.mp he' with rfl | he'
    · cases hp; simp [burnGhost, hu]
    · exact (burnGhost_safe g claims s r hsafe).consumed_spent e' he' c' hp hu
  consume_nodup := pushEdge_consume_nodup g claims s r resp hsafe hfresh
  no_use_after_consume hcb :=
    ⟨(burnGhost_safe g claims s r hsafe).no_use_after_consume hcb, fun c hc hmem ↦
      hfresh c hc (Or.inr hcb) <| mem_spent_of_mem_consumed hsafe <| by
        simpa [consumedParentIds, burnGhost_edges] using hmem⟩

private theorem pushMint_safe {checkBorrow : Bool} (g : Ghost P Id Time)
    (c' : TokenClaims S Id Time) (hsafe : SafeGhost checkBorrow g) (hreach : P.Reachable c'.state) :
    SafeGhost checkBorrow { g with minted := c' :: g.minted } where
  minted_reachable c'' hc'' := by
    rcases List.mem_cons.mp hc'' with rfl | hc''
    · exact hreach
    · exact hsafe.minted_reachable c'' hc''
  edges_valid e' he' := by
    obtain ⟨hr, hp⟩ := hsafe.edges_valid e' he'
    refine ⟨hr, ?_⟩
    cases hpe : e'.parent with
    | none => simpa [hpe] using hp
    | some c'' => simp only [hpe] at hp; exact ⟨List.mem_cons_of_mem _ hp.1, hp.2⟩
  consumed_spent := hsafe.consumed_spent
  consume_nodup := hsafe.consume_nodup
  no_use_after_consume := hsafe.no_use_after_consume

end BurnGhost

section Proofs

variable {S Id Time Tok Wire WireResp TokErr DErr : Type}
variable [DecidableEq Id] {P : Protocol.{0, 0, 0} S}

private abbrev AppStepOk (oracle : IdealOracle P Id Time Tok TokErr)
    (g1 : Ghost P Id Time) (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s)
    (res : Except (AuthError TokErr DErr) (TokenReply Tok WireResp) × Ghost P Id Time) : Prop :=
  let e : AppEdge P Id Time := ⟨claims, s, r, oracle.app g1 claims s r⟩
  let g2 : Ghost P Id Time := { g1 with edges := e :: g1.edges }
  res.1.isOk = true ∧
    if (P.usage s r).issues then
      ∃ c', c'.state = P.next s r e.resp ∧ res.2 = { g2 with minted := c' :: g2.minted }
    else
      res.2 = g2

private theorem idealBackend_opApp (oracle : IdealOracle P Id Time Tok TokErr)
    (ctx : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (g : Ghost P Id Time) :
    (idealBackend oracle (AuthServerE.opApp ctx s r)).run g =
      let resp := oracle.app g ctx s r
      (resp, { g with edges := ⟨ctx, s, r, resp⟩ :: g.edges }) := rfl

private theorem idealBackend_opNow (oracle : IdealOracle P Id Time Tok TokErr)
    (g : Ghost P Id Time) :
    (idealBackend oracle (AuthServerE.opNow (P := P))).run g = (oracle.clock g, g) := rfl

private theorem idealBackend_opVerify (oracle : IdealOracle P Id Time Tok TokErr)
    (tok : Tok) (g : Ghost P Id Time) :
    (idealBackend oracle (AuthServerE.opVerify (P := P) tok)).run g = (oracle.verify g tok, g) :=
  rfl

private theorem idealBackend_opIssue (oracle : IdealOracle P Id Time Tok TokErr)
    (s : S) (exp : Option Time) (g : Ghost P Id Time) :
    (idealBackend oracle (AuthServerE.opIssue (P := P) s exp)).run g =
      let c : TokenClaims S Id Time := ⟨s, oracle.pickId g s exp, exp⟩
      (oracle.formatTok g c, { g with minted := c :: g.minted }) := rfl

private theorem runAppIdeal_spec (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (g1 : Ghost P Id Time) :
    AppStepOk oracle g1 claims s r
      (((Compile.runApp cfg codec now claims s r).liftM (idealBackend oracle)).run g1) := by
  unfold AppStepOk Compile.runApp
  rw [FreeM.liftM_liftBind, StateT.run_bind, idealBackend_opApp]
  dsimp only [bind, Bind.bind]; split
  · rw [FreeM.liftM_liftBind, StateT.run_bind, idealBackend_opIssue]
    exact ⟨rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨rfl, rfl⟩

private theorem checkNullifierOpIdeal_spec (oracle : IdealOracle P Id Time Tok TokErr)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (g : Ghost P Id Time)
    (c : TokenClaims S Id Time) (hc : claims = some c) (op : NullifierOp Id Time)
    (hop : op = .check c.id ∧ (P.usage s r).consumes = false ∨
           op = .burn c.id c.exp ∧ (P.usage s r).consumes = true)
    (k : FreeM (AuthServerE P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (TokenReply Tok WireResp)))
    (hk : AppStepOk oracle (burnGhost g claims s r) claims s r
      ((k.liftM (idealBackend oracle)).run (burnGhost g claims s r))) :
    let res := ((FreeM.liftBind (AuthServerE.opNullifier op) fun
      | .fresh => k | .spent => FreeM.pure (.error .replayed)).liftM
        (idealBackend oracle)).run g
    (res.1.isOk = false ∧ res.2 = g) ∨
      (c.id ∉ g.spent ∧ AppStepOk oracle (burnGhost g claims s r) claims s r res) := by
  subst hc; rw [FreeM.liftM_liftBind, StateT.run_bind]
  rcases hop with ⟨rfl, hcon⟩ | ⟨rfl, hcon⟩ <;>
    (by_cases hmem : c.id ∈ g.spent <;>
      [exact .inl (by simp only [idealBackend, AuthServerE.opNullifier, Handler.sum, hmem,
          bind, Bind.bind, StateT.run_mk, ↓reduceIte]; exact ⟨rfl, rfl⟩);
       exact .inr ⟨hmem, by simpa [idealBackend, AuthServerE.opNullifier, Handler.sum, hmem,
          burnGhost, hcon, bind, Bind.bind, StateT.mk, StateT.run] using hk⟩])

private theorem checkNullifierIdeal_spec (cfg : TokenPolicy S Time)
    (oracle : IdealOracle P Id Time Tok TokErr)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (g : Ghost P Id Time)
    (k : FreeM (AuthServerE P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (TokenReply Tok WireResp)))
    (hk : AppStepOk oracle (burnGhost g claims s r) claims s r
      ((k.liftM (idealBackend oracle)).run (burnGhost g claims s r))) :
    let res := ((Compile.checkNullifier cfg claims s r k).liftM (idealBackend oracle)).run g
    (res.1.isOk = false ∧ res.2 = g) ∨
      ((∀ c, claims = some c →
          ((P.usage s r).consumes = true ∨ cfg.checkRevocationOnBorrow = true) →
          c.id ∉ g.spent) ∧
        AppStepOk oracle (burnGhost g claims s r) claims s r res) := by
  unfold Compile.checkNullifier Compile.nullifierOp?
  cases claims with
  | none =>
    cases hcon : (P.usage s r).consumes <;>
      exact .inr ⟨(fun _ h _ ↦ nomatch h), by simpa [burnGhost, hcon] using hk⟩
  | some c =>
    cases hcon : (P.usage s r).consumes with
    | false =>
      cases hchk : cfg.checkRevocationOnBorrow with
      | false =>
        exact .inr ⟨fun _ _ h ↦ by cases h <;> simp_all, by simpa [burnGhost, hcon] using hk⟩
      | true =>
        simp only [↓reduceIte]
        exact (checkNullifierOpIdeal_spec oracle (some c) s r g c rfl (.check c.id)
          (.inl ⟨rfl, hcon⟩) k hk).imp id fun ⟨hn, ha⟩ ↦
            ⟨fun _ hc' _ ↦ Option.some.inj hc' ▸ hn, ha⟩
    | true =>
      exact (checkNullifierOpIdeal_spec oracle (some c) s r g c rfl (.burn c.id c.exp)
        (.inr ⟨rfl, hcon⟩) k hk).imp id fun ⟨hn, ha⟩ ↦
          ⟨fun _ hc' _ ↦ Option.some.inj hc' ▸ hn, ha⟩

private theorem afterVerifyIdeal_spec (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (body : Wire) (g : Ghost P Id Time) :
    let res := ((Compile.afterVerify cfg codec now claims s body).liftM
      (idealBackend oracle)).run g
    (res.1.isOk = false ∧ res.2 = g) ∨
      ∃ r : P.Req s,
        (∀ c, claims = some c →
          ((P.usage s r).consumes = true ∨ cfg.checkRevocationOnBorrow = true) →
          c.id ∉ g.spent) ∧
        AppStepOk oracle (burnGhost g claims s r) claims s r res := by
  unfold Compile.afterVerify
  cases codec.decodeReq s body with
  | error _ => exact .inl ⟨rfl, rfl⟩
  | ok r =>
    exact (checkNullifierIdeal_spec cfg oracle claims s r g
      (Compile.runApp cfg codec now claims s r)
      (runAppIdeal_spec cfg codec oracle now claims s r (burnGhost g claims s r))).imp id (⟨r, ·⟩)

variable [LE Time] [DecidableLE Time]

private theorem runIdealStep_spec (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (env : TokenEnvelope Tok Wire)
    (g : Ghost P Id Time) :
    let res := runIdealStep cfg codec oracle env g
    (res.1.isOk = false ∧ res.2 = g) ∨
      ∃ (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s),
        (match claims with | none => s = P.init | some c => c ∈ g.minted ∧ c.state = s) ∧
        (∀ c, claims = some c →
          ((P.usage s r).consumes = true ∨ cfg.checkRevocationOnBorrow = true) →
          c.id ∉ g.spent) ∧
        AppStepOk oracle (burnGhost g claims s r) claims s r res := by
  unfold runIdealStep
  simp only [compile_apply, FreeM.liftM_liftBind, StateT.run_bind, idealBackend_opNow]
  dsimp only [bind, Bind.bind]
  cases env.token with
  | none =>
    exact (afterVerifyIdeal_spec cfg codec oracle (oracle.clock g) none P.init env.body g).imp
      id fun ⟨r, h⟩ ↦ ⟨none, P.init, r, rfl, h⟩
  | some tok =>
    rw [FreeM.liftM_liftBind, StateT.run_bind, idealBackend_opVerify]
    dsimp only [bind, Bind.bind]
    cases hv : oracle.verify g tok with
    | error _ => exact .inl ⟨rfl, rfl⟩
    | ok c =>
      dsimp only; split
      · exact .inl ⟨rfl, rfl⟩
      · exact (afterVerifyIdeal_spec cfg codec oracle (oracle.clock g) (some c) c.state
          env.body g).imp id fun ⟨r, h⟩ ↦
            ⟨some c, c.state, r, ⟨oracle.verify_unforgeable g tok c hv, rfl⟩, h⟩

/-- A rejected request leaves the ideal-world ghost state unchanged (in particular, a failed
decode or replay never burns another identifier or mints a token). -/
theorem runIdealStep_snd_eq_of_error (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (env : TokenEnvelope Tok Wire)
    (g : Ghost P Id Time) (err : AuthError TokErr DErr)
    (herr : (runIdealStep cfg codec oracle env g).1 = Except.error err) :
    (runIdealStep cfg codec oracle env g).2 = g := by
  rcases runIdealStep_spec cfg codec oracle env g with ⟨_, h⟩ | ⟨_, _, _, _, _, hok, _⟩
  · exact h
  · rw [herr] at hok; cases hok

/-- In any ideal-world step, either no token is minted, or exactly one child token is minted
alongside a recorded application call whose transition policy has `.issues = true` (in
particular, `.borrow` never mints) and whose state is `P.next e.state e.req e.resp`. -/
theorem runIdealStep_minted (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (env : TokenEnvelope Tok Wire)
    (g : Ghost P Id Time) :
    let g' := (runIdealStep cfg codec oracle env g).2
    g'.minted = g.minted ∨
      ∃ e c', g'.edges = e :: g.edges ∧ g'.minted = c' :: g.minted ∧
        (P.usage e.state e.req).issues = true ∧ c'.state = P.next e.state e.req e.resp := by
  rcases runIdealStep_spec cfg codec oracle env g with
    ⟨_, heq⟩ | ⟨claims, s, r, _, _, _, hmint⟩
  · exact Or.inl (congrArg Ghost.minted heq)
  · dsimp only at hmint; split at hmint
    · rename_i hm
      obtain ⟨c', hstate, heq⟩ := hmint
      exact Or.inr ⟨⟨claims, s, r, oracle.app (burnGhost g claims s r) claims s r⟩, c',
        by rw [heq]; simp [burnGhost_edges], by rw [heq]; simp [burnGhost_minted], hm, hstate⟩
    · exact Or.inl (by rw [hmint]; exact burnGhost_minted g claims s r)

/-- Every ideal-world request preserves `SafeGhost cfg.checkRevocationOnBorrow`. -/
theorem safeGhost_runIdealStep (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (env : TokenEnvelope Tok Wire)
    (g : Ghost P Id Time) (hsafe : SafeGhost cfg.checkRevocationOnBorrow g) :
    SafeGhost cfg.checkRevocationOnBorrow (runIdealStep cfg codec oracle env g).2 := by
  rcases runIdealStep_spec cfg codec oracle env g with
    ⟨_, heq⟩ | ⟨claims, s, r, hparent, hfresh, _, hmint⟩
  · rw [heq]; exact hsafe
  · dsimp only at hmint
    have hreach : P.Reachable s := by
      cases claims with
      | none => exact hparent ▸ .init
      | some c => exact hparent.2 ▸ hsafe.minted_reachable c hparent.1
    set g1 := burnGhost g claims s r
    have hsafe2 := pushEdge_safe g claims s r (oracle.app g1 claims s r) hsafe hreach hparent
      hfresh
    split at hmint
    · obtain ⟨c', hstate, heq⟩ := hmint
      rw [heq]; exact pushMint_safe _ c' hsafe2 (hstate ▸ hreach.step r _)
    · exact hmint ▸ hsafe2

private theorem safeGhost_runIdealTrace_aux (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) :
    ∀ es (g : Ghost P Id Time), SafeGhost cfg.checkRevocationOnBorrow g →
      SafeGhost cfg.checkRevocationOnBorrow (runIdealTrace cfg codec oracle es g)
  | [], _, hg => hg
  | env :: rest, g, hg =>
    safeGhost_runIdealTrace_aux cfg codec oracle rest _
      (safeGhost_runIdealStep cfg codec oracle env g hg)

/-- Any sequence of wire envelopes starting from the empty ghost state yields a safe ghost
state. -/
theorem safeGhost_runIdealTrace (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (envs : List (TokenEnvelope Tok Wire)) :
    SafeGhost cfg.checkRevocationOnBorrow (runIdealTrace cfg codec oracle envs {}) :=
  safeGhost_runIdealTrace_aux cfg codec oracle envs {}
    (safeGhost_empty cfg.checkRevocationOnBorrow)

end Proofs

end PolyFunServer.Auth.Safety
