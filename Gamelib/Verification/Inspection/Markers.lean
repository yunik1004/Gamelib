import Gamelib.Core.Foundation.Checks
import Gamelib.Core.Foundation.Types
import Gamelib.Time.TickGrid.Basic

/-! Compare measured markers on independent tick grids that share a unit of time. -/

namespace Gamelib

/-- A recording with local ticks in `[0, duration)`. The grid gives the absolute
time of tick zero and the number of ticks per time unit. -/
structure MarkerFacts (E : Type) where
  grid : TickGrid
  duration : Nat
  markers : Timeline Nat E
  deriving DecidableEq, Repr

namespace MarkerFacts

inductive Issue where
  | missing
  | ambiguous (count : Nat)
  | outside (tick duration : Nat)
  deriving DecidableEq, Repr

inductive LagIssue where
  | source (issue : Issue)
  | target (issue : Issue)
  deriving DecidableEq, Repr

variable {E F : Type} [DecidableEq E] [DecidableEq F]

/-- Local ticks for the selected marker in report order, including duplicates
and out-of-range ticks. -/
def ticks (facts : MarkerFacts E) (event : E) : List Nat :=
  facts.markers.filterMap fun m => if m.event = event then some m.atTime else none

/-- Read one exact absolute time. Count matches before checking bounds.
Other events have no effect, even when their ticks are invalid. -/
def time (facts : MarkerFacts E) (event : E) : Except Issue Rat :=
  match facts.ticks event with
  | [] => .error .missing
  | [n] => if n < facts.duration then .ok (facts.grid.timeAt n)
           else .error (.outside n facts.duration)
  | _ :: _ :: rest => .error (.ambiguous (rest.length + 2))

theorem time_eq_ok_iff (facts : MarkerFacts E) (event : E) (t : Rat) :
    facts.time event = .ok t ↔
      ∃ n, facts.ticks event = [n] ∧ n < facts.duration ∧ facts.grid.timeAt n = t := by
  unfold time
  generalize facts.ticks event = ns
  rcases ns with _ | ⟨n,_ | ⟨m,rest⟩⟩ <;> simp
  split <;> simp_all <;> omega

/-- Target time minus source time, with no rounding. A negative result means
the target occurred first. Resolve the source before the target. -/
def lag (source : E) (target : F) (a : MarkerFacts E) (b : MarkerFacts F) :
    Except LagIssue Rat :=
  match a.time source with
  | .error issue => .error (.source issue)
  | .ok s =>
    match b.time target with
    | .error issue => .error (.target issue)
    | .ok t => .ok (t - s)

theorem lag_eq_ok_iff (source : E) (target : F) (a : MarkerFacts E) (b : MarkerFacts F)
    (delta : Rat) :
    lag source target a b = .ok delta ↔
      ∃ s t, a.time source = .ok s ∧ b.time target = .ok t ∧ t - s = delta := by
  unfold lag
  cases a.time source <;> cases b.time target <;> simp

/-- Compare the signed lag against inclusive bounds in the grids' common unit.
A missing, repeated or out-of-range selected marker fails the check. -/
def lagWithin (message : String) (source : E) (target : F) (allowed : Interval Rat) :
    Check (MarkerFacts E × MarkerFacts F) :=
  ⟨message,fun (a,b) =>
    match lag source target a b with
    | .error _ => false
    | .ok delta => decide (allowed.contains delta)⟩

theorem lagWithin_iff (message : String) (source : E) (target : F) (allowed : Interval Rat)
    (a : MarkerFacts E) (b : MarkerFacts F) :
    (lagWithin message source target allowed).test (a,b) = true ↔
      ∃ i j, a.ticks source = [i] ∧ b.ticks target = [j] ∧
        i < a.duration ∧ j < b.duration ∧ allowed.contains (b.grid.timeAt j - a.grid.timeAt i) := by
  have pass : (lagWithin message source target allowed).test (a,b) = true ↔
      ∃ d, lag source target a b = .ok d ∧ allowed.contains d := by
    unfold lagWithin
    cases h : lag source target a b <;> simp [h]
  rw [pass]
  simp only [lag_eq_ok_iff,time_eq_ok_iff]
  constructor
  · rintro ⟨_,⟨_,_,⟨i,hi,bi,rfl⟩,⟨j,hj,bj,rfl⟩,rfl⟩,ok⟩
    exact ⟨i,j,hi,hj,bi,bj,ok⟩
  · rintro ⟨i,j,hi,hj,bi,bj,ok⟩
    exact ⟨_,⟨_,_,⟨i,hi,bi,rfl⟩,⟨j,hj,bj,rfl⟩,rfl⟩,ok⟩

end MarkerFacts
end Gamelib
