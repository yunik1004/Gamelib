import Gamelib.Time.Schedule.Debounce.Stream

/-! Change the cooldown between batches without losing timestamps needed by longer gaps. -/

namespace Gamelib.Timeline.Debouncer

/-- Retain a fixed number of ticks of history. The limit bounds how far back
the next batch may look. Any number of keys can share one tick. -/
structure Bounded (K : Type) [DecidableEq K] [Hashable K] where
  private mk ::
  limit : Nat
  private state : Debouncer K

namespace Bounded
variable {K E : Type} [DecidableEq K] [Hashable K]

/-- Start before the first tick, with no accepted events. -/
def start (limit : Nat) : Bounded K := ⟨limit,{}⟩

variable (s : Bounded K)

def size := s.state.size
def through := s.state.through
def lastAccepted? (k : K) := s.state.lastAccepted? k

/-- An oversized gap takes priority over a backward timestamp. -/
inductive Issue where
  | overLimit (requested limit : Nat)
  | backward
  deriving Repr, DecidableEq

variable (key : E → K) (gap : Nat) (xs : Timeline Nat E)

/-- Apply this batch's gap to each key's last accepted tick, then prune at
the fixed limit. Reject an oversized gap even for an empty batch. -/
def push : Except Issue (Bounded K × Timeline Nat E) :=
  if gap ≤ s.limit then
    match s.state.push key gap xs with
    | none => .error .backward
    | some (next,out) => .ok (⟨s.limit,next.prune s.limit⟩,out)
  else .error (.overLimit gap s.limit)

theorem push_overLimit_iff (requested limit : Nat) :
    s.push key gap xs = .error (.overLimit requested limit) ↔
      s.limit < gap ∧ requested = gap ∧ limit = s.limit := by
  unfold push
  split <;> try split
  all_goals simp_all <;> omega

theorem push_backward_iff :
    s.push key gap xs = .error .backward ↔
      gap ≤ s.limit ∧ ¬ ((∀ e ∈ xs, s.through.getD 0 ≤ e.atTime) ∧
        xs.Pairwise (fun a b => a.atTime ≤ b.atTime)) := by
  unfold through
  rw [← push_isSome_iff s.state key gap xs]
  unfold push
  split <;> cases s.state.push key gap xs <;> simp_all

theorem limit_push {next : Bounded K} {out : Timeline Nat E}
    (ok : s.push key gap xs = .ok (next,out)) : next.limit = s.limit := by
  unfold push at ok
  split at ok <;> try contradiction
  split at ok <;> cases ok
  rfl

/-- The bounded stream stores exactly the unexpired timestamps of a reference
stream that retains every key. Both clocks include suppressed events. -/
def Matches (reference : Debouncer K) : Prop :=
  s.through = reference.through ∧
  ∀ k, s.lastAccepted? k = (reference.prune s.limit).lastAccepted? k

theorem start_matches (limit : Nat) :
    (start (K := K) limit).Matches {} := by
  refine ⟨rfl, fun k => ?_⟩
  rw [lastAccepted?_prune]
  simp [start,lastAccepted?]

/-- Compare one batch against the unpruned stream, including clock rejection. -/
theorem push_output {reference : Debouncer K} (same : s.Matches reference)
    (within : gap ≤ s.limit) :
    (s.push key gap xs).toOption.map Prod.snd = (reference.push key gap xs).map Prod.snd := by
  rw [← reference.push_prune key gap within xs,
    ← s.state.push_congr key gap (other := reference.prune s.limit) same.1 same.2 xs]
  unfold push
  simp only [within,ite_true]
  cases s.state.push key gap xs <;> rfl

/-- A successful reference step produces the same events and leaves the
comparison valid for the next batch, whose gap may differ. -/
theorem push_matches {reference next : Debouncer K} {out : Timeline Nat E}
    (same : s.Matches reference) (within : gap ≤ s.limit)
    (ok : reference.push key gap xs = some (next,out)) :
    ∃ after, s.push key gap xs = .ok (after,out) ∧
      after.limit = s.limit ∧ after.Matches next := by
  have emitted := s.push_output key gap xs same within
  rw [ok] at emitted
  unfold push at emitted ⊢
  simp only [within,ite_true] at emitted ⊢
  cases hit : s.state.push key gap xs with
  | none => simp [hit,Except.toOption] at emitted
  | some result =>
    obtain ⟨actual,events⟩ := result
    simp [hit,Except.toOption] at emitted
    subst events
    have clock : actual.through = next.through := by
      rw [s.state.through_push key gap hit,reference.through_push key gap ok]
      exact congrArg _ same.1
    refine ⟨⟨s.limit,actual.prune s.limit⟩,rfl,rfl,clock,fun k => ?_⟩
    change (actual.prune s.limit).lastAccepted? k = (next.prune s.limit).lastAccepted? k
    have prior : s.state.lastAccepted? k = (reference.prune s.limit).lastAccepted? k := same.2 k
    rw [lastAccepted?_prune,lastAccepted?_prune,clock,
      s.state.lastAccepted?_push key gap hit,reference.lastAccepted?_push key gap ok,
      prior,lastAccepted?_prune]
    have mono := reference.through_mono key gap ok
    cases (out.reverse.find? (fun e => key e.event == k)) with
    | some => rfl
    | none =>
      cases reference.lastAccepted? k with
      | none => rfl
      | some t =>
        by_cases live : reference.through.getD 0 < t + s.limit
        · simp [Option.filter,live]
        · simp [Option.filter,live,show ¬ next.through.getD 0 < t + s.limit by omega]

end Bounded
end Gamelib.Timeline.Debouncer
