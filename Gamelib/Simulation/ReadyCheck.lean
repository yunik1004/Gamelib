import Gamelib.Simulation.Submission

/-! Collect readiness votes one at a time and start a new round on unanimous consent. -/

namespace Gamelib

/-- The roster stays fixed across rounds. Availability is sampled when checking readiness. -/
structure ReadyCheck (P : Type) where
  players : List P
  round : Nat := 0
  ready : List P := []
  deriving Repr, DecidableEq

namespace ReadyCheck
variable {P : Type} [DecidableEq P] (check : ReadyCheck P)

def validRoster : Bool := !check.players.isEmpty && decide check.players.Nodup

theorem validRoster_iff :
    check.validRoster ↔ check.players ≠ [] ∧ check.players.Nodup := by
  simp [validRoster]

private def setReady (ready : List P) (p : P) (choice : Bool) : List P :=
  if choice then
    if p ∈ ready then ready else p :: ready
  else ready.filter (· != p)

private theorem setReady_idem (ready : List P) (p : P) (choice : Bool) :
    setReady (setReady ready p choice) p choice = setReady ready p choice := by
  cases choice
  · simp [setReady,List.filter_filter]
  · by_cases h : p ∈ ready <;> simp [setReady,h]

/-- Check identity, round and roster before accepting a vote. A new yes vote goes
at the head of the ready list. A no vote withdraws every vote from that player. -/
def submit (authenticated : P) (vote : Submission P Bool) : Option (ReadyCheck P) :=
  if check.validRoster && authenticated == vote.sender && vote.round == check.round &&
      check.players.contains vote.sender then
    some {check with ready := setReady check.ready vote.sender vote.choice}
  else none

theorem submit_isSome_iff (authenticated : P) (vote : Submission P Bool) :
    (check.submit authenticated vote).isSome ↔
      check.validRoster ∧ authenticated = vote.sender ∧ vote.round = check.round ∧
        vote.sender ∈ check.players := by
  simp [submit,and_assoc]

/-- Only the sender's readiness can change. The roster and round stay fixed. -/
theorem submit_spec {authenticated : P} {vote : Submission P Bool} {next : ReadyCheck P}
    (ok : check.submit authenticated vote = some next) :
    next.players = check.players ∧ next.round = check.round ∧
      ∀ p, p ∈ next.ready ↔ if p = vote.sender then vote.choice = true else p ∈ check.ready := by
  unfold submit at ok
  split at ok
  · cases ok
    refine ⟨rfl,rfl,fun p => ?_⟩
    by_cases same : p = vote.sender <;> cases h : vote.choice <;>
      simp [setReady,same] <;> split <;> simp_all
  · contradiction

/-- Retrying the last accepted vote leaves the whole state unchanged. -/
theorem submit_idem {authenticated : P} {vote : Submission P Bool} {next : ReadyCheck P}
    (ok : check.submit authenticated vote = some next) :
    next.submit authenticated vote = some next := by
  unfold submit at ok
  split at ok
  · rename_i h
    cases ok
    simpa [submit,validRoster,setReady_idem,and_assoc] using h
  · contradiction

/-- List roster members in roster order who have no yes vote or are unavailable.
A temporary absence does not withdraw the vote. -/
def missing (available : P → Bool) : List P :=
  check.players.filter fun p => !check.ready.contains p || !available p

theorem mem_missing_iff (available : P → Bool) (p : P) :
    p ∈ check.missing available ↔
      p ∈ check.players ∧ (p ∉ check.ready ∨ available p = false) := by
  simp [missing]

/-- Begin the next round with no votes. Reject an empty or duplicate roster,
a missing vote or an unavailable member. Ignore votes outside the roster. -/
def advance (available : P → Bool) : Option (ReadyCheck P) :=
  if check.validRoster && (check.missing available).isEmpty then
    some {check with round := check.round + 1, ready := []}
  else none

theorem advance_iff (available : P → Bool) :
    (check.advance available).isSome ↔
      check.validRoster ∧ ∀ p ∈ check.players, p ∈ check.ready ∧ available p := by
  simp [advance,missing,List.filter_eq_nil_iff]

theorem advance_eq_some_iff (available : P → Bool) (next : ReadyCheck P) :
    check.advance available = some next ↔
      check.validRoster ∧ (∀ p ∈ check.players, p ∈ check.ready ∧ available p) ∧
        next = {check with round := check.round + 1, ready := []} := by
  simp [advance,missing,List.filter_eq_nil_iff,and_assoc]
  grind

end ReadyCheck
end Gamelib
