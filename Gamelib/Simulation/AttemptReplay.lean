import Gamelib.Simulation.AttemptPlan
import Gamelib.Core.TicketSource.Wide

namespace Gamelib.AttemptPolicy
open AttemptPlan
variable {S G : Type} {size : Nat} (policy : AttemptPolicy S)

/-- Each successful draw records its successor, cumulative spending and attempt
count. A source failure leaves the unpaid attempt out of the trace. -/
structure Replay (G S : Type) where
  last : Record S
  reason : Option Stop
  trace : TicketSource.Trace G (Record S)
  deriving Repr, DecidableEq

variable (src : TicketSource G size) (fuel budget limit : Nat)

private def loop (seed : G) (r : Record S) : Nat → Replay G S
  | 0 => ⟨r,policy.stopReason budget limit r,[],seed,.complete⟩
  | n+1 =>
    match policy.offer budget limit r with
    | .error stop => ⟨r,some stop,[],seed,.complete⟩
    | .ok step =>
      match src.runWide fuel seed [step.table] with
      | ⟨[],state,status⟩ => ⟨r,none,[],state,status⟩
      | ⟨row::_,state,_⟩ =>
        let next : Record S := ⟨row.outcome,r.spent+step.cost,r.attempts+1⟩
        let rest := loop state next n
        {rest with trace := {rest.trace with rows :=
          ⟨next,row.ticket,row.used⟩ :: rest.trace.rows}}

-- Keep accepted draws in reverse order until the policy or the source stops.
private def collect (seed : G) (r : Record S) (rev : List (TicketSource.Row (Record S))) :
    Nat → Replay G S
  | 0 => ⟨r,policy.stopReason budget limit r,rev.reverse,seed,.complete⟩
  | n+1 =>
    match policy.offer budget limit r with
    | .error stop => ⟨r,some stop,rev.reverse,seed,.complete⟩
    | .ok step =>
      match src.runWide fuel seed [step.table] with
      | ⟨[],state,status⟩ => ⟨r,none,rev.reverse,state,status⟩
      | ⟨row::_,state,_⟩ =>
        let next : Record S := ⟨row.outcome,r.spent+step.cost,r.attempts+1⟩
        collect state next (⟨next,row.ticket,row.used⟩ :: rev) n

private theorem collect_eq (seed : G) (r : Record S) (rev : List (TicketSource.Row (Record S)))
    (n : Nat) :
    policy.collect src fuel budget limit seed r rev n =
      let out := policy.loop src fuel budget limit seed r n
      {out with trace := {out.trace with rows := rev.reverse ++ out.trace.rows}} := by
  induction n generalizing seed r rev with
  | zero => simp [collect, loop]
  | succ n ih =>
    rw [collect, loop]
    split
    · simp
    · split
      · simp
      · simp only [ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private def loopTR (seed : G) (r : Record S) (n : Nat) :=
  policy.collect src fuel budget limit seed r [] n

@[csimp] private theorem loop_eq : @loop = @loopTR := by
  funext S G size policy src fuel budget limit seed r n
  simp [loopTR, collect_eq]

/-- Re-evaluate the policy after every accepted draw. Fuel counts attempts
to generate one ticket and resets for each offered table. -/
def replay (seed : G) (start : S) : Replay G S :=
  policy.loop src fuel budget limit seed {state := start} limit

/-- Add `extra` attempts to the per-draw budget for a
saved replay of the same policy, source, spending budget and draw limit.
A completed run or a source with insufficient range stays unchanged. -/
def resume (src : TicketSource G size) (extra budget limit : Nat) (saved : Replay G S) :
    Replay G S :=
  match saved.trace.status with
  | .exhausted used =>
    let r := saved.last
    match policy.offer budget limit r with
    | .error _ => saved
    | .ok step =>
      match src.retryWide extra saved.trace.state used step.table with
      | ⟨[],state,status⟩ => ⟨r,none,saved.trace.rows,state,status⟩
      | ⟨row::_,state,_⟩ =>
        let next : Record S := ⟨row.outcome,r.spent+step.cost,r.attempts+1⟩
        let fuel := used / TicketSource.widthFor size (Distribution.totalWeight step.table.entries)
        let rest := policy.loop src (fuel+extra) budget limit state next (limit-next.attempts)
        {rest with trace := {rest.trace with rows :=
          saved.trace.rows ++ ⟨next,row.ticket,row.used⟩ :: rest.trace.rows}}
  | _ => saved

private theorem resume_cons (extra : Nat) (row : TicketSource.Row (Record S)) (saved : Replay G S) :
    policy.resume src extra budget limit
      {saved with trace := {saved.trace with rows := row :: saved.trace.rows}} =
      let out := policy.resume src extra budget limit saved
      {out with trace := {out.trace with rows := row :: out.trace.rows}} := by
  simp only [resume]
  split
  · split
    · rfl
    split <;> rfl
  · rfl

private theorem resume_loop (extra : Nat) (seed : G) (r : Record S) (n : Nat)
    (remaining : r.attempts+n = limit) :
    policy.resume src extra budget limit (policy.loop src fuel budget limit seed r n) =
      policy.loop src (fuel+extra) budget limit seed r n := by
  induction n generalizing seed r with
  | zero => rfl
  | succ n ih =>
    rw [loop,loop]
    cases choice : policy.offer budget limit r with
    | error => rfl
    | ok step =>
      dsimp only
      rw [src.runWide_single_add]
      cases hit : src.runWide fuel seed [step.table] with
      | mk rows state status =>
        cases rows with
        | nil =>
          cases status with
          | complete | tooLarge => rfl
          | exhausted used =>
            simp only [resume,choice,Distribution.totalWeight,src.exhausted_attempts hit]
            cases src.retryWide extra state used step.table with
            | mk rows state status =>
              cases rows with
              | nil => rfl
              | cons =>
                have left : limit - (r.attempts+1) = n := by omega
                simp only [left,List.nil_append]
        | cons row rows =>
          dsimp only
          rw [resume_cons]
          have left : r.attempts + 1 + n = limit := by omega
          rw [ih state _ left]

/-- Resuming a failed source search reproduces the entire longer run,
including cumulative prices and the generator state. -/
theorem resume_replay (extra : Nat) (seed : G) (start : S) :
    policy.resume src extra budget limit (policy.replay src fuel budget limit seed start) =
      policy.replay src (fuel+extra) budget limit seed start :=
  policy.resume_loop src fuel budget limit extra seed {state := start} limit (Nat.zero_add _)

private theorem single (seed : G) (table : Distribution S) (row : TicketSource.Row S)
    (rows : List (TicketSource.Row S)) (state : G) (status : TicketSource.Status)
    (draw : src.runWide fuel seed [table] = ⟨row::rows,state,status⟩) :
    table.draw? row.ticket = some row.outcome ∧ state = src.advance seed row.used := by
  have ok := src.runWide_row fuel seed [table] 0 row (by simp [draw])
  have count := src.runWide_status fuel seed [table]
  have final := src.runWide_state fuel seed [table]
  simp [draw] at count final
  cases status <;> simp at count
  subst rows
  obtain ⟨d,eq,hit,_⟩ := ok
  simp at eq
  subst d
  exact ⟨hit,by simpa [TicketSource.Trace.consumed] using final⟩

private theorem empty (seed : G) (table : Distribution S) (state : G) (status : TicketSource.Status)
    (draw : src.runWide fuel seed [table] = ⟨[],state,status⟩) :
    status ≠ .complete ∧ state = src.advance seed
      (TicketSource.Trace.consumed (⟨[],state,status⟩ : TicketSource.Trace G (Record S))) := by
  have count := src.runWide_status fuel seed [table]
  have final := src.runWide_state fuel seed [table]
  rw [draw] at count final
  exact ⟨fun h => by subst status; simp at count,final⟩

/-- Two policies replay identically if they agree on offers throughout a
set of records closed under every ticket from the first policy. -/
theorem replay_congr [DecidableEq S] (other : AttemptPolicy S) (seed : G) (start : S)
    (inv : Record S → Prop) (initial : inv {state := start})
    (agree : ∀ r, inv r →
      match policy.offer budget limit r,other.offer budget limit r with
      | .error x,.error y => x = y
      | .ok x,.ok y => x.cost = y.cost ∧ ∀ t, x.table.draw? t = y.table.draw? t
      | _,_ => False)
    (closed : ∀ r, inv r → ∀ step, policy.offer budget limit r = .ok step →
      ∀ t s, step.table.draw? t = some s → inv ⟨s,r.spent+step.cost,r.attempts+1⟩) :
    policy.replay src fuel budget limit seed start =
      other.replay src fuel budget limit seed start := by
  suffices same : ∀ n r seed, inv r →
      policy.loop src fuel budget limit seed r n = other.loop src fuel budget limit seed r n from
    same limit _ seed initial
  intro n
  induction n with
  | zero =>
    intro r seed valid
    have offers := agree r valid
    have eq : policy.stopReason budget limit r = other.stopReason budget limit r := by
      apply Option.ext
      intro stop
      rw [← offer_error_iff,← offer_error_iff]
      cases a : policy.offer budget limit r <;> cases b : other.offer budget limit r <;>
        simp [a,b] at offers ⊢ <;> grind
    rw [loop,loop,eq]
  | succ n ih =>
    intro r seed valid
    have offers := agree r valid
    rw [loop,loop]
    cases a : policy.offer budget limit r <;> cases b : other.offer budget limit r <;>
      simp only [a,b] at offers
    · rw [offers]
    · rename_i x y
      dsimp only
      rw [← src.runWide_single_congr fuel seed offers.2]
      cases draw : src.runWide fuel seed [x.table] with
      | mk rows state status =>
        cases rows with
        | nil => rfl
        | cons row rows =>
          have hit := (single src fuel seed x.table row rows state status draw).1
          have next := closed r valid x a row.ticket row.outcome hit
          simp only [← offers.1,ih _ state next]

variable [DecidableEq S] (start : S)

private def possible (n : Nat) (r : Record S) : Prop :=
  0 < ((Distribution.certain ({state := start} : Record S)).evolve
    (policy.transition budget limit) n).probability (· == r)

private theorem possible_next {n : Nat} {r : Record S} {step : FirstHit.Attempt S}
    (pos : policy.possible budget limit start n r)
    (ok : policy.offer budget limit r = .ok step) {t : Nat} {s : S}
    (draw : step.table.draw? t = some s) :
    policy.possible budget limit start (n+1) ⟨s,r.spent+step.cost,r.attempts+1⟩ := by
  apply Distribution.evolve_step_pos _ _ _ pos
  rw [(policy.offer_ok ok).2.2.2,Distribution.probability,Distribution.expectation_map]
  apply (step.table.probability_pos_iff_draw _).mpr
  exact ⟨t,by simp [draw]⟩

private theorem possible_stop {r : Record S} {stop : Stop}
    (pos : policy.possible budget limit start r.attempts r)
    (left : r.attempts < limit) (done : policy.offer budget limit r = .error stop) (n : Nat) :
    policy.possible budget limit start (r.attempts+n) r := by
  induction n with
  | zero => exact pos
  | succ n ih =>
    apply Distribution.evolve_step_pos _ _ _ ih
    rw [policy.transition_stopped left done,Distribution.probability,Distribution.expectation_certain]
    simp
    decide

private theorem loop_spec (seed : G) (r : Record S) (n : Nat)
    (pos : policy.possible budget limit start r.attempts r)
    (paid : r.spent ≤ budget) (remaining : r.attempts + n = limit) :
    let out := policy.loop src fuel budget limit seed r n
    out.last.spent ≤ budget ∧ out.last.attempts ≤ limit ∧
      out.last.attempts = r.attempts + out.trace.rows.length ∧
      out.trace.state = src.advance seed out.trace.consumed ∧
      out.reason = policy.stopReason budget limit out.last ∧
      (out.trace.status = .complete ↔ out.reason.isSome) ∧
      policy.possible budget limit start
        (if out.trace.status = .complete then limit else out.last.attempts) out.last := by
  induction n generalizing seed r with
  | zero =>
    have eq : r.attempts = limit := by omega
    have stop : (policy.stopReason budget limit r).isSome := by
      cases h : policy.goal r.state <;>
        have done : ∃ reason, policy.offer budget limit r = .error reason := by simp [offer,h,eq]
      all_goals
        obtain ⟨reason,hit⟩ := done
        rw [(policy.offer_error_iff _ _ _ _).mp hit]
        rfl
    rw [eq] at pos
    simp only [loop,ite_true]
    exact ⟨paid,by omega,rfl,rfl,trivial,iff_of_true trivial stop,pos⟩
  | succ n ih =>
    rw [loop]
    cases offer : policy.offer budget limit r with
    | error stop =>
      have yes := (policy.offer_error_iff _ _ _ _).mp offer
      have final := policy.possible_stop budget limit start pos (by omega) offer (n+1)
      rw [remaining] at final
      simp only [ite_true]
      exact ⟨paid,by omega,rfl,rfl,yes.symm,iff_of_true trivial rfl,final⟩
    | ok step =>
      obtain ⟨openRun,enough,left,_⟩ := policy.offer_ok offer
      dsimp only
      cases draw : src.runWide fuel seed [step.table] with
      | mk rows state status =>
        cases rows with
        | nil =>
          have h := empty src fuel seed step.table state status draw
          simp only [h.1,ite_false,openRun,Option.isSome_none,Bool.false_eq_true]
          exact ⟨paid,by omega,rfl,h.2,trivial,by simp,pos⟩
        | cons row rows =>
          obtain ⟨ticket,next⟩ := single src fuel seed step.table row rows state status draw
          let record : Record S := ⟨row.outcome,r.spent+step.cost,r.attempts+1⟩
          have h := ih state record (policy.possible_next budget limit start pos offer ticket)
            enough (by simp [record]; omega)
          obtain ⟨p,l,count,final,stop,ok⟩ := h
          refine ⟨p,l,?_,?_,stop,ok⟩
          · simp only [record,List.length_cons] at count ⊢
            omega
          · simp only [TicketSource.Trace.consumed,List.map_cons,List.sum_cons,Nat.add_assoc,src.advance_add,← next]
            simpa only [TicketSource.Trace.consumed,src.advance_add] using final

/-- Completed runs obey the policy's stop rule. Source failures preserve the
prefix before the pending attempt, including its balance and attempt count. -/
theorem replay_spec (seed : G) :
    let out := policy.replay src fuel budget limit seed start
    out.last.spent ≤ budget ∧ out.last.attempts ≤ limit ∧
      out.last.attempts = out.trace.rows.length ∧
      out.trace.state = src.advance seed out.trace.consumed ∧
      out.reason = policy.stopReason budget limit out.last ∧
      (out.trace.status = .complete ↔ out.reason.isSome) ∧
      0 < ((Distribution.certain ({state := start} : Record S)).evolve
        (policy.transition budget limit)
        (if out.trace.status = .complete then limit else out.last.attempts)).probability
          (· == out.last) := by
  have initial : policy.possible budget limit start 0 {state := start} := by
    unfold possible
    rw [Distribution.evolve,Nat.repeat.eq_1,Distribution.probability,Distribution.expectation_certain]
    simp
    decide
  simpa only [replay,Nat.zero_add,possible] using!
    policy.loop_spec src fuel budget limit start seed {state := start} limit initial
      (Nat.zero_le _) (Nat.zero_add _)

/-- The weighted model gives positive probability to the complete record,
including spending and attempt count, for every completed seed replay. -/
theorem replay_possible (seed : G)
    (complete : (policy.replay src fuel budget limit seed start).trace.status = .complete) :
    0 < (policy.outcomes start budget limit).probability
      (· == (policy.replay src fuel budget limit seed start).last) := by
  have pos := (policy.replay_spec src fuel budget limit start seed).2.2.2.2.2.2
  rw [ite_eq_left complete] at pos
  exact pos

namespace Replay

/-- Check the draw log before the final balance and policy stop reason. -/
inductive Issue (G S : Type) where
  | trace (problem : TicketSource.Trace.Issue G (Record S))
  | last (expected actual : Record S)
  | reason (expected actual : Option Stop)
  deriving DecidableEq, Repr

variable [DecidableEq G] (expected saved : Replay G S)

def issue : Option (Issue G S) :=
  match expected.trace.issue saved.trace with
  | some bad => some (.trace bad)
  | none =>
    if expected.last ≠ saved.last then some (.last expected.last saved.last)
    else if expected.reason ≠ saved.reason then some (.reason expected.reason saved.reason)
    else none

theorem issue_eq_none : expected.issue saved = none ↔ expected = saved := by
  unfold issue
  cases h : expected.trace.issue saved.trace with
  | none =>
    have eq := (TicketSource.Trace.issue_eq_none _ _).mp h
    cases expected
    cases saved
    simp_all
    grind
  | some bad =>
    have ne : expected ≠ saved := by
      rintro rfl
      rw [(TicketSource.Trace.issue_eq_none _ _).mpr rfl] at h
      contradiction
    simp [ne]

def Evidence : Issue G S → Prop
  | .trace bad => expected.trace.Evidence saved.trace bad
  | .last x y => expected.trace = saved.trace ∧ expected.last = x ∧ saved.last = y ∧ x ≠ y
  | .reason x y => expected.trace = saved.trace ∧ expected.last = saved.last ∧
      expected.reason = x ∧ saved.reason = y ∧ x ≠ y

theorem issue_evidence {bad : Issue G S} (hit : expected.issue saved = some bad) :
    expected.Evidence saved bad := by
  unfold issue at hit
  cases h : expected.trace.issue saved.trace with
  | some problem =>
    rw [h] at hit
    cases hit
    exact TicketSource.Trace.issue_evidence _ _ h
  | none =>
    have eq := (TicketSource.Trace.issue_eq_none _ _).mp h
    rw [h] at hit
    dsimp only at hit
    split at hit
    · cases hit
      exact ⟨eq,rfl,rfl,by assumption⟩
    · split at hit
      · cases hit
        exact ⟨eq,by grind,rfl,rfl,by assumption⟩
      · contradiction

end Replay

variable [DecidableEq G]

/-- Check a saved run against the supplied seed, starting state and original
budgets before allowing additional attempts to generate a ticket. -/
def checkedResume (src : TicketSource G size) (fuel extra budget limit : Nat) (seed : G)
    (start : S) (saved : Replay G S) : Except (Replay.Issue G S) (Replay G S) :=
  match (policy.replay src fuel budget limit seed start).issue saved with
  | some bad => .error bad
  | none => .ok (policy.resume src extra budget limit saved)

theorem checkedResume_ok_iff (extra : Nat) (seed : G) (saved out : Replay G S) :
    policy.checkedResume src fuel extra budget limit seed start saved = .ok out ↔
      saved = policy.replay src fuel budget limit seed start ∧
      out = policy.replay src (fuel+extra) budget limit seed start := by
  unfold checkedResume
  cases h : (policy.replay src fuel budget limit seed start).issue saved with
  | none =>
    have eq := (Replay.issue_eq_none _ _).mp h
    subst saved
    simp [resume_replay,eq_comm]
  | some bad =>
    have ne : saved ≠ policy.replay src fuel budget limit seed start := fun eq =>
      by rw [(Replay.issue_eq_none _ _).mpr eq.symm] at h; contradiction
    simp [ne]

theorem checkedResume_error {extra : Nat} {seed : G} {saved : Replay G S} {bad : Replay.Issue G S}
    (hit : policy.checkedResume src fuel extra budget limit seed start saved = .error bad) :
    (policy.replay src fuel budget limit seed start).Evidence saved bad := by
  unfold checkedResume at hit
  split at hit
  · cases hit
    exact Replay.issue_evidence _ _ (by assumption)
  · contradiction

end Gamelib.AttemptPolicy
