module

public import PolyFunServerAuth.Compile

/-!
# Ideal-world safety of the compiled stateless server

In the ideal world, token verification is symbolic: `IdealOracle.verify` may return `.ok c`
only for claims `c` that were previously minted by the server (`verify_unforgeable`). Every
other component — clock, identifier choice, wire token formatting, application handler, and
the sequence of client envelopes — is completely arbitrary and adaptive.

Under this assumption, `SafeGhost` is preserved across every request:
* every minted token attests to a `P.Reachable` protocol state;
* every application call occurs at a `P.Reachable` state (at `P.init` with no token, or at a
  previously minted claim's state);
* every `.consume` call with a token records the parent's identifier as spent, and no parent
  identifier is ever consumed twice (`consume_nodup`);
* any minted child has state `P.next s r b`, and `.borrow` transitions mint nothing
  (`ideal_step_minted`);
* rejected requests leave the ghost state unchanged (`ideal_step_error_unchanged`).
-/

@[expose] public section

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core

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

/-- The ideal-world backend handler over `Ghost`. -/
def idealBackend {S Id Time Tok TokErr : Type} [DecidableEq Id] {P : Protocol.{0, 0, 0} S}
    (oracle : IdealOracle P Id Time Tok TokErr) :
    Handler.Stateful _root_.Id (Ghost P Id Time) (ServerInner P Id Time Tok TokErr) where
  toFun
    | .inl (ctx, ⟨s, r⟩) => StateT.mk fun g ↦
        let resp := oracle.app g ctx s r
        (resp, { g with edges := ⟨ctx, s, r, resp⟩ :: g.edges })
    | .inr (.inl _) => StateT.mk fun g ↦ (oracle.clock g, g)
    | .inr (.inr (.inl (id, _))) => StateT.mk fun g ↦
        if id ∈ g.spent then (false, g) else (true, { g with spent := id :: g.spent })
    | .inr (.inr (.inr (.inl (s, exp)))) => StateT.mk fun g ↦
        let c : TokenClaims S Id Time := ⟨s, oracle.pickId g s exp, exp⟩
        (oracle.formatTok g c, { g with minted := c :: g.minted })
    | .inr (.inr (.inr (.inr tok))) => StateT.mk fun g ↦ (oracle.verify g tok, g)

/-- Process a single wire envelope against the compiled server in the ideal world. -/
def runIdealStep {S Id Time Tok Wire WireResp TokErr DErr : Type}
    [Add Time] [LE Time] [DecidableRel (α := Time) (· ≤ ·)] [DecidableEq Id]
    {P : Protocol.{0, 0, 0} S}
    (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (env : Envelope Tok Wire)
    (g : Ghost P Id Time) :
    Except (AuthError TokErr DErr) (Accepted Tok WireResp) × Ghost P Id Time :=
  ((compile cfg codec env).liftM (idealBackend oracle)).run g

/-- Process a sequence of wire envelopes against the compiled server in the ideal world. -/
def runIdealTrace {S Id Time Tok Wire WireResp TokErr DErr : Type}
    [Add Time] [LE Time] [DecidableRel (α := Time) (· ≤ ·)] [DecidableEq Id]
    {P : Protocol.{0, 0, 0} S}
    (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) :
    List (Envelope Tok Wire) → Ghost P Id Time → Ghost P Id Time
  | [], g => g
  | env :: rest, g => runIdealTrace cfg codec oracle rest (runIdealStep cfg codec oracle env g).2

/-- Parent identifiers of all `.consume` calls recorded in `g`. -/
def consumedParentIds {S Id Time : Type} {P : Protocol.{0, 0, 0} S}
    (g : Ghost P Id Time) : List Id :=
  g.edges.filterMap fun e ↦
    match e.parent with
    | some c => if P.usage e.state e.req = .consume then some c.id else none
    | none => none

/-- Safety invariant for ideal-world ghost states. -/
structure SafeGhost {S Id Time : Type} {P : Protocol.{0, 0, 0} S}
    (g : Ghost P Id Time) : Prop where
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

section BasicProofs

variable {S Id Time : Type} {P : Protocol.{0, 0, 0} S}

/-- The initial empty ghost state is safe. -/
theorem safeGhost_empty : SafeGhost ({} : Ghost P Id Time) where
  minted_reachable _ h := by cases h
  edges_valid _ h := by cases h
  consumed_spent _ h := by cases h
  consume_nodup := by simp [consumedParentIds]

end BasicProofs

section Proofs

variable {S Id Time Tok Wire WireResp TokErr DErr : Type}
variable [Add Time] [LE Time] [DecidableRel (α := Time) (· ≤ ·)] [DecidableEq Id]
variable {P : Protocol.{0, 0, 0} S}

omit [Add Time] [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem idealBackend_opApp (oracle : IdealOracle P Id Time Tok TokErr)
    (ctx : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (g : Ghost P Id Time) :
    (idealBackend oracle (opApp ctx s r)).run g =
      (oracle.app g ctx s r, { g with edges := ⟨ctx, s, r, oracle.app g ctx s r⟩ :: g.edges }) :=
  rfl

omit [Add Time] [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem idealBackend_opNow (oracle : IdealOracle P Id Time Tok TokErr)
    (g : Ghost P Id Time) :
    (idealBackend oracle (opNow (P := P))).run g = (oracle.clock g, g) :=
  rfl

omit [Add Time] [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem idealBackend_opBurn (oracle : IdealOracle P Id Time Tok TokErr)
    (id : Id) (exp : Option Time) (g : Ghost P Id Time) :
    (idealBackend oracle (opBurn (P := P) id exp)).run g =
      if id ∈ g.spent then (false, g) else (true, { g with spent := id :: g.spent }) :=
  rfl

omit [Add Time] [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem idealBackend_opIssue (oracle : IdealOracle P Id Time Tok TokErr)
    (s : S) (exp : Option Time) (g : Ghost P Id Time) :
    (idealBackend oracle (opIssue (P := P) s exp)).run g =
      let c : TokenClaims S Id Time := ⟨s, oracle.pickId g s exp, exp⟩
      (oracle.formatTok g c, { g with minted := c :: g.minted }) :=
  rfl

omit [Add Time] [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem idealBackend_opVerify (oracle : IdealOracle P Id Time Tok TokErr)
    (tok : Tok) (g : Ghost P Id Time) :
    (idealBackend oracle (opVerify (P := P) tok)).run g = (oracle.verify g tok, g) :=
  rfl

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem runApp_exec (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (g : Ghost P Id Time) :
    let resp := oracle.app g claims s r
    let g1 : Ghost P Id Time := { g with edges := ⟨claims, s, r, resp⟩ :: g.edges }
    ((runApp cfg codec now claims s r).liftM (idealBackend oracle)).run g =
      if (P.usage s r).mintsToken = true then
        let s' := P.next s r resp
        let exp' := (cfg.ttl s').map (now + ·)
        let c' : TokenClaims S Id Time := ⟨s', oracle.pickId g1 s' exp', exp'⟩
        (Except.ok ⟨codec.encodeResp s r resp, some (oracle.formatTok g1 c')⟩,
          { g1 with minted := c' :: g1.minted })
      else
        (Except.ok ⟨codec.encodeResp s r resp, none⟩, g1) := by
  unfold runApp
  rw [liftM_liftBind, StateT.run_bind, idealBackend_opApp]
  dsimp only [bind, Bind.bind]
  split
  · rw [liftM_liftBind, StateT.run_bind, idealBackend_opIssue]
    rfl
  · rfl

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] [DecidableEq Id] in
private theorem afterVerify_none_eq (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) (now : Time) (s : S) (body : Wire) :
    afterVerify (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec now none s body =
      match codec.decodeReq s body with
      | .error e => FreeM.pure (.error (.badRequest e))
      | .ok r => runApp cfg codec now none s r := by
  unfold afterVerify
  cases codec.decodeReq s body with
  | error _ => rfl
  | ok r => dsimp only; cases P.usage s r <;> rfl

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] [DecidableEq Id] in
private theorem afterVerify_some_eq (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) (now : Time)
    (c : TokenClaims S Id Time) (s : S) (body : Wire) :
    afterVerify (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec now (some c) s body =
      match codec.decodeReq s body with
      | .error e => FreeM.pure (.error (.badRequest e))
      | .ok r =>
        match P.usage s r with
        | .consume =>
          FreeM.liftBind (opBurn c.id c.exp) fun (fresh : Bool) ↦
            if fresh then runApp cfg codec now (some c) s r
            else FreeM.pure (.error .replayed)
        | .borrow => runApp cfg codec now (some c) s r
        | .spawn => runApp cfg codec now (some c) s r := by
  unfold afterVerify
  cases codec.decodeReq s body with
  | error _ => rfl
  | ok r => dsimp only; cases P.usage s r <;> rfl

private theorem compile_exec (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (env : Envelope Tok Wire) (g : Ghost P Id Time) :
    runIdealStep cfg codec oracle env g =
      match env.token with
      | none =>
        ((afterVerify cfg codec (oracle.clock g) none P.init env.body).liftM
          (idealBackend oracle)).run g
      | some tok =>
        match oracle.verify g tok with
        | .error e => (Except.error (.badToken e), g)
        | .ok c =>
          if c.expired (oracle.clock g) then (Except.error .expired, g)
          else
            ((afterVerify cfg codec (oracle.clock g) (some c) c.state env.body).liftM
              (idealBackend oracle)).run g := by
  unfold runIdealStep compile
  rw [liftM_liftBind, StateT.run_bind, idealBackend_opNow]
  dsimp only [bind, Bind.bind]
  cases env.token with
  | none => rfl
  | some tok =>
    rw [liftM_liftBind, StateT.run_bind, idealBackend_opVerify]
    dsimp only [bind, Bind.bind]
    cases oracle.verify g tok with
    | error _ => rfl
    | ok c => dsimp only; split <;> rfl

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem runApp_safe (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (g : Ghost P Id Time)
    (hreach : P.Reachable s)
    (hparent : match claims with | none => s = P.init | some c => c ∈ g.minted ∧ c.state = s)
    (hsafe : SafeGhost g)
    (hfresh : ∀ c, claims = some c → P.usage s r = .consume → c.id ∈ g.spent ∧
      c.id ∉ consumedParentIds g) :
    SafeGhost (((runApp cfg codec now claims s r).liftM (idealBackend oracle)).run g).2 := by
  rw [runApp_exec]
  split
  · refine
      { minted_reachable := ?_
        edges_valid := ?_
        consumed_spent := ?_
        consume_nodup := ?_ }
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hreach.step r (oracle.app g claims s r)
      · exact hsafe.minted_reachable c' hc'
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨hreach, ?_⟩
        cases claims with
        | none => exact hparent
        | some c => exact ⟨List.mem_cons_of_mem _ hparent.1, hparent.2⟩
      · obtain ⟨hr, hp⟩ := hsafe.edges_valid e he
        refine ⟨hr, ?_⟩
        cases hpe : e.parent with
        | none => simp only [hpe] at hp; exact hp
        | some c => simp only [hpe] at hp; exact ⟨List.mem_cons_of_mem _ hp.1, hp.2⟩
    · intro e he c hp hu
      rcases List.mem_cons.mp he with rfl | he
      · exact (hfresh c hp hu).1
      · exact hsafe.consumed_spent e he c hp hu
    · cases claims with
      | none =>
        simpa [consumedParentIds] using hsafe.consume_nodup
      | some c =>
        by_cases hu : P.usage s r = .consume
        · simpa [consumedParentIds, hu] using
            List.nodup_cons.mpr ⟨(hfresh c rfl hu).2, hsafe.consume_nodup⟩
        · simpa [consumedParentIds, hu] using hsafe.consume_nodup
  · refine
      { minted_reachable := hsafe.minted_reachable
        edges_valid := ?_
        consumed_spent := ?_
        consume_nodup := ?_ }
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hreach, hparent⟩
      · exact hsafe.edges_valid e he
    · intro e he c hp hu
      rcases List.mem_cons.mp he with rfl | he
      · exact (hfresh c hp hu).1
      · exact hsafe.consumed_spent e he c hp hu
    · cases claims with
      | none =>
        simpa [consumedParentIds] using hsafe.consume_nodup
      | some c =>
        by_cases hu : P.usage s r = .consume
        · simpa [consumedParentIds, hu] using
            List.nodup_cons.mpr ⟨(hfresh c rfl hu).2, hsafe.consume_nodup⟩
        · simpa [consumedParentIds, hu] using hsafe.consume_nodup

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem afterVerify_safe (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (body : Wire) (g : Ghost P Id Time)
    (hreach : P.Reachable s)
    (hparent : match claims with | none => s = P.init | some c => c ∈ g.minted ∧ c.state = s)
    (hsafe : SafeGhost g) :
    SafeGhost
      (((afterVerify cfg codec now claims s body).liftM (idealBackend oracle)).run g).2 := by
  cases claims with
  | none =>
    rw [afterVerify_none_eq]
    cases codec.decodeReq s body with
    | error _ => exact hsafe
    | ok r =>
      exact runApp_safe cfg codec oracle now none s r g hreach hparent hsafe
        (fun _ h _ ↦ by cases h)
  | some c =>
    rw [afterVerify_some_eq]
    cases codec.decodeReq s body with
    | error _ => exact hsafe
    | ok r =>
      dsimp only
      cases hu : P.usage s r with
      | borrow =>
        exact runApp_safe cfg codec oracle now (some c) s r g hreach hparent hsafe
          (fun _ _ h ↦ by simp [hu] at h)
      | spawn =>
        exact runApp_safe cfg codec oracle now (some c) s r g hreach hparent hsafe
          (fun _ _ h ↦ by simp [hu] at h)
      | consume =>
        rw [liftM_liftBind, StateT.run_bind, idealBackend_opBurn]
        dsimp only [bind, Bind.bind]
        by_cases hmem : c.id ∈ g.spent
        · simp only [hmem, ↓reduceIte, Bool.false_eq_true]
          exact hsafe
        · simp only [hmem, ↓reduceIte]
          let g1 : Ghost P Id Time := { g with spent := c.id :: g.spent }
          have hsafe1 : SafeGhost g1 :=
            { minted_reachable := hsafe.minted_reachable
              edges_valid := hsafe.edges_valid
              consumed_spent := fun e he c' hp hu' ↦
                List.mem_cons_of_mem _ (hsafe.consumed_spent e he c' hp hu')
              consume_nodup := hsafe.consume_nodup }
          have hnot_consumed : c.id ∉ consumedParentIds g1 := by
            intro hcons
            unfold consumedParentIds at hcons
            obtain ⟨e, he, heq⟩ := List.mem_filterMap.mp hcons
            cases hp : e.parent with
            | none => simp [hp] at heq
            | some c' =>
              simp only [hp] at heq
              split at heq
              · rename_i hu'
                simp only [Option.some.injEq] at heq
                have := hsafe.consumed_spent e he c' hp hu'
                rw [heq] at this
                exact hmem this
              · cases heq
          exact runApp_safe cfg codec oracle now (some c) s r g1 hreach hparent hsafe1
            (fun c' hc' _ ↦ by
              simp only [Option.some.injEq] at hc'
              subst hc'
              exact ⟨List.mem_cons_self, hnot_consumed⟩)

/-- Every ideal-world request preserves `SafeGhost`. -/
theorem ideal_step_safe (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (env : Envelope Tok Wire) (g : Ghost P Id Time)
    (hsafe : SafeGhost g) :
    SafeGhost (runIdealStep cfg codec oracle env g).2 := by
  rw [compile_exec]
  cases env.token with
  | none =>
    exact afterVerify_safe cfg codec oracle (oracle.clock g) none P.init env.body g .init rfl hsafe
  | some tok =>
    dsimp only
    cases hv : oracle.verify g tok with
    | error _ => exact hsafe
    | ok c =>
      dsimp only
      have hminted : c ∈ g.minted := oracle.verify_unforgeable g tok c hv
      have hreach : P.Reachable c.state := hsafe.minted_reachable c hminted
      split
      · exact hsafe
      · exact afterVerify_safe cfg codec oracle (oracle.clock g) (some c) c.state env.body g
          hreach ⟨hminted, rfl⟩ hsafe

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem runApp_minted (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (g : Ghost P Id Time) :
    let g' := ((runApp cfg codec now claims s r).liftM (idealBackend oracle)).run g |>.2
    g'.minted = g.minted ∨
      ∃ e c', g'.edges = e :: g.edges ∧ g'.minted = c' :: g.minted ∧
        (P.usage e.state e.req).mintsToken = true ∧ c'.state = P.next e.state e.req e.resp := by
  rw [runApp_exec]
  split
  · rename_i hm
    right
    exact ⟨⟨claims, s, r, oracle.app g claims s r⟩,
      ⟨P.next s r (oracle.app g claims s r),
        oracle.pickId { g with edges := ⟨claims, s, r, oracle.app g claims s r⟩ :: g.edges }
          (P.next s r (oracle.app g claims s r)) ((cfg.ttl _).map (now + ·)),
        (cfg.ttl _).map (now + ·)⟩,
      rfl, rfl, hm, rfl⟩
  · left; rfl

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem afterVerify_minted (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (body : Wire) (g : Ghost P Id Time) :
    let g' := ((afterVerify cfg codec now claims s body).liftM (idealBackend oracle)).run g |>.2
    g'.minted = g.minted ∨
      ∃ e c', g'.edges = e :: g.edges ∧ g'.minted = c' :: g.minted ∧
        (P.usage e.state e.req).mintsToken = true ∧ c'.state = P.next e.state e.req e.resp := by
  cases claims with
  | none =>
    rw [afterVerify_none_eq]
    cases codec.decodeReq s body with
    | error _ => left; rfl
    | ok r => exact runApp_minted cfg codec oracle now none s r g
  | some c =>
    rw [afterVerify_some_eq]
    cases codec.decodeReq s body with
    | error _ => left; rfl
    | ok r =>
      dsimp only
      cases P.usage s r with
      | borrow => exact runApp_minted cfg codec oracle now (some c) s r g
      | spawn => exact runApp_minted cfg codec oracle now (some c) s r g
      | consume =>
        rw [liftM_liftBind, StateT.run_bind, idealBackend_opBurn]
        dsimp only [bind, Bind.bind]
        by_cases hmem : c.id ∈ g.spent
        · simp only [hmem, ↓reduceIte, Bool.false_eq_true]
          left; rfl
        · simp only [hmem, ↓reduceIte]
          exact runApp_minted cfg codec oracle now (some c) s r { g with spent := c.id :: g.spent }

/-- In any ideal-world step, either no token is minted, or exactly one child token is minted
alongside a recorded application call whose transition policy has `mintsToken = true` (in
particular, `.borrow` never mints) and whose state is `P.next e.state e.req e.resp`. -/
theorem ideal_step_minted (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (env : Envelope Tok Wire) (g : Ghost P Id Time) :
    let g' := (runIdealStep cfg codec oracle env g).2
    g'.minted = g.minted ∨
      ∃ e c', g'.edges = e :: g.edges ∧ g'.minted = c' :: g.minted ∧
        (P.usage e.state e.req).mintsToken = true ∧ c'.state = P.next e.state e.req e.resp := by
  rw [compile_exec]
  cases env.token with
  | none =>
    exact afterVerify_minted cfg codec oracle (oracle.clock g) none P.init env.body g
  | some tok =>
    dsimp only
    cases oracle.verify g tok with
    | error _ => left; rfl
    | ok c =>
      dsimp only
      split
      · left; rfl
      · exact afterVerify_minted cfg codec oracle (oracle.clock g) (some c) c.state env.body g

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem runApp_ne_error (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) (g : Ghost P Id Time)
    (err : AuthError TokErr DErr) :
    (((runApp cfg codec now claims s r).liftM (idealBackend oracle)).run g).1 ≠
      Except.error err := by
  rw [runApp_exec]
  split <;> simp

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem afterVerify_error_unchanged (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (body : Wire) (g : Ghost P Id Time)
    (err : AuthError TokErr DErr)
    (herr : (((afterVerify cfg codec now claims s body).liftM (idealBackend oracle)).run g).1 =
      Except.error err) :
    (((afterVerify cfg codec now claims s body).liftM (idealBackend oracle)).run g).2 = g := by
  cases claims with
  | none =>
    rw [afterVerify_none_eq] at herr ⊢
    cases hdec : codec.decodeReq s body with
    | error _ => rfl
    | ok r =>
      simp only [hdec] at herr ⊢
      exact absurd herr (runApp_ne_error cfg codec oracle now none s r g err)
  | some c =>
    rw [afterVerify_some_eq] at herr ⊢
    cases hdec : codec.decodeReq s body with
    | error _ => rfl
    | ok r =>
      simp only [hdec] at herr ⊢
      cases hu : P.usage s r with
      | borrow =>
        simp only [hu] at herr
        exact absurd herr (runApp_ne_error cfg codec oracle now (some c) s r g err)
      | spawn =>
        simp only [hu] at herr
        exact absurd herr (runApp_ne_error cfg codec oracle now (some c) s r g err)
      | consume =>
        simp only [hu] at herr ⊢
        rw [liftM_liftBind, StateT.run_bind, idealBackend_opBurn] at herr ⊢
        dsimp only [bind, Bind.bind] at herr ⊢
        by_cases hmem : c.id ∈ g.spent
        · simp only [hmem, ↓reduceIte, Bool.false_eq_true]
          rfl
        · simp only [hmem, ↓reduceIte] at herr
          exact absurd herr (runApp_ne_error cfg codec oracle now (some c) s r _ err)

/-- A rejected request leaves the ideal-world ghost state unchanged (in particular, a failed
decode or replay never burns another identifier or mints a token). -/
theorem ideal_step_error_unchanged (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (env : Envelope Tok Wire) (g : Ghost P Id Time)
    (err : AuthError TokErr DErr)
    (herr : (runIdealStep cfg codec oracle env g).1 = Except.error err) :
    (runIdealStep cfg codec oracle env g).2 = g := by
  rw [compile_exec] at herr ⊢
  cases htok : env.token with
  | none =>
    simp only [htok] at herr ⊢
    exact afterVerify_error_unchanged cfg codec oracle (oracle.clock g) none P.init env.body g err
      herr
  | some tok =>
    simp only [htok] at herr ⊢
    cases hv : oracle.verify g tok with
    | error _ => rfl
    | ok c =>
      simp only [hv] at herr ⊢
      by_cases hexp : c.expired (oracle.clock g)
      · simp only [hexp, ↓reduceIte]
      · simp only [hexp, Bool.false_eq_true, ↓reduceIte] at herr ⊢
        exact afterVerify_error_unchanged cfg codec oracle (oracle.clock g) (some c) c.state
          env.body g err herr

/-- Any sequence of wire envelopes starting from the empty ghost state yields a safe ghost
state. -/
theorem ideal_run_safe (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (oracle : IdealOracle P Id Time Tok TokErr) (envs : List (Envelope Tok Wire)) :
    SafeGhost (runIdealTrace cfg codec oracle envs {}) := by
  have aux : ∀ (es : List (Envelope Tok Wire)) (g : Ghost P Id Time),
      SafeGhost g → SafeGhost (runIdealTrace cfg codec oracle es g) := by
    intro es
    induction es with
    | nil => intro g hg; exact hg
    | cons env rest ih =>
      intro g hg
      exact ih _ (ideal_step_safe cfg codec oracle env g hg)
  exact aux envs {} safeGhost_empty

end Proofs

end PolyFunServer.Auth
