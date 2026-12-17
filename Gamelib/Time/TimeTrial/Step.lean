import Gamelib.Space.Crossing
import Gamelib.Time.TimeTrial
import Gamelib.Time.Order

/-! Feed within-step checkpoint offsets into a time trial. -/

namespace Gamelib.TimeTrial.State
variable {G : Type} [DecidableEq G] (s : State G)

/-- Add the unspent part of the frame only if the race is still running. -/
private def elapse (state : State G) (ticks : Nat) : State G :=
  if state.pending.isEmpty then state else {state with current := state.current + ticks}

private def frame (duration previous : Nat) (state : State G) :
    Timeline Nat (Mark G) → Option (State G)
  | [] => some (elapse state (duration - previous))
  | x :: xs =>
    if previous ≤ x.atTime ∧ x.atTime ≤ duration then
      frame duration x.atTime (state.cross ⟨x.atTime - previous,x.event⟩) xs
    else none

/-- Supply tick offsets from the beginning of the frame, including zero and
the duration. Equal offsets keep input order. Reject a backward or out-of-range
offset even after the finish. A finished timer ignores the rest of the frame. -/
def advance (duration : Nat) (events : Timeline Nat (Mark G)) : Option (State G) :=
  frame duration 0 s events

/-- Sweep the triggers and convert each exact fraction to a tick offset using
the caller's clock. A cutoff filters triggers only. Supply the active duration
separately if a collision also stops the clock. -/
def sweep (duration : Nat) (toTick : Rat → Nat) (mode : Gamelib.Crossing)
    (triggers : List (Gamelib.Crossing.Trigger (Mark G))) (cutoff : Option Rat := none) :=
  s.advance duration ((mode.sweep triggers cutoff).map fun x => ⟨toTick x.atTime,x.event⟩)

private theorem frame_iff (duration previous : Nat) (events : Timeline Nat (Mark G)) :
    (frame duration previous s events).isSome ↔
      TimeOrder.checkFrom Timed.atTime previous events ∧ ∀ x ∈ events, x.atTime ≤ duration := by
  induction events generalizing s previous with
  | nil => simp [frame,TimeOrder.checkFrom]
  | cons x xs ih =>
    rw [frame]
    split <;> simp [ih,TimeOrder.checkFrom] <;> grind

theorem advance_isSome_iff (duration : Nat) (events : Timeline Nat (Mark G)) :
    (s.advance duration events).isSome ↔
      events.Pairwise (fun a b => a.atTime ≤ b.atTime) ∧ ∀ x ∈ events, x.atTime ≤ duration := by
  rw [advance,frame_iff,← TimeOrder.check,TimeOrder.check_iff]

variable {duration previous : Nat} {events : Timeline Nat (Mark G)} {next : State G}

private theorem frame_elapsed (ok : frame duration previous s events = some next) :
    (s.elapsed ≤ next.elapsed ∧ next.elapsed ≤ s.elapsed + (duration - previous)) ∧
    (next.pending ≠ [] → next.elapsed = s.elapsed + (duration - previous)) ∧
    (s.pending = [] → next = s) := by
  induction events generalizing s previous with
  | nil =>
    simp only [frame,Option.some.injEq] at ok
    subst next
    by_cases done : s.pending = [] <;> simp [elapse,done,elapsed] <;> omega
  | cons x xs ih =>
    rw [frame] at ok
    split at ok
    · obtain ⟨bounds,active,frozen⟩ := ih _ ok
      by_cases done : s.pending = []
      · simp [cross,done] at frozen
        simp [frozen,done]
      · simp only [elapsed_cross,ite_eq_right done] at bounds active
        exact ⟨by omega,fun h => by have := active h; omega,fun h => (done h).elim⟩
    · contradiction

theorem advance_elapsed_bounds (ok : s.advance duration events = some next) :
    s.elapsed ≤ next.elapsed ∧ next.elapsed ≤ s.elapsed + duration :=
  (s.frame_elapsed ok).1

theorem advance_elapsed_of_pending (ok : s.advance duration events = some next)
    (pending : next.pending ≠ []) : next.elapsed = s.elapsed + duration :=
  (s.frame_elapsed ok).2.1 pending

theorem advance_frozen (ok : s.advance duration events = some next)
    (done : s.pending = []) : next = s :=
  (s.frame_elapsed ok).2.2 done

private theorem frame_marks (ok : frame duration previous s events = some next) :
    ∃ xs : List (Crossing G), xs.map Crossing.mark = events.map Timed.event ∧
      next.pending = (s.resume xs).pending := by
  induction events generalizing s previous with
  | nil =>
    simp only [frame,Option.some.injEq] at ok
    subst next
    exact ⟨[],rfl,by unfold elapse; split <;> rfl⟩
  | cons x xs ih =>
    rw [frame] at ok
    split at ok
    · obtain ⟨ys,marks,pending⟩ := ih _ ok
      exact ⟨⟨x.atTime - previous,x.event⟩ :: ys,by simp [marks],pending⟩
    · contradiction

/-- Completion depends on the order of the marks, including ties at one tick. -/
theorem advance_done_iff (ok : s.advance duration events = some next) :
    next.pending = [] ↔ s.pending.Sublist (events.map Timed.event) := by
  obtain ⟨xs,marks,pending⟩ := s.frame_marks ok
  rw [pending,s.done_iff,marks]

variable {toTick : Rat → Nat} {mode : Gamelib.Crossing}
  {triggers : List (Gamelib.Crossing.Trigger (Mark G))} {cutoff : Option Rat}

/-- A nondecreasing clock on the unit interval that fits in this frame
always accepts the sweep. Several crossings may map to the same tick. -/
theorem sweep_isSome (clock : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → toTick a ≤ toTick b)
    (fits : toTick 1 ≤ duration) :
    (s.sweep duration toTick mode triggers cutoff).isSome := by
  have bounds (x : Timed Rat (Mark G)) (hx : x ∈ mode.sweep triggers cutoff) :
      0 ≤ x.atTime ∧ x.atTime ≤ 1 := by
    obtain ⟨⟨_,_,hit,_⟩,_⟩ := (mode.mem_sweep_iff triggers cutoff x).mp hx
    have b := mode.fraction_bounds hit
    cases mode <;> grind
  rw [sweep,advance_isSome_iff,List.pairwise_map]
  constructor
  · exact (mode.sweep_ordered triggers cutoff).imp_of_mem fun a b h =>
      clock _ _ (bounds _ a).1 h (bounds _ b).2
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have b := bounds x hx
    exact Nat.le_trans (clock _ _ b.1 b.2 (by decide)) fits

/-- After a successful clock conversion, the remaining route must appear
as an ordered subsequence of the sweep for the trial to finish. -/
theorem sweep_done_iff (ok : s.sweep duration toTick mode triggers cutoff = some next) :
    next.pending = [] ↔
      s.pending.Sublist ((mode.sweep triggers cutoff).map Timed.event) := by
  unfold sweep at ok
  simpa [List.map_map,Function.comp_def] using s.advance_done_iff ok

end Gamelib.TimeTrial.State
