import Gamelib.Presentation.Feedback.Rules
import Gamelib.Core.Foundation.Types

/-! Compare response times across two rules using the earliest and latest target ticks. -/

namespace Gamelib.CueRule

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (source target : CueRule E C I)

private def extend (bounds : Option (Nat × Nat)) (b : Timed Nat (Cue E C I)) :=
  if target.accepts b then
    match bounds with
    | none => some (b.atTime,b.atTime)
    | some (lo,hi) => some (min lo b.atTime,max hi b.atTime)
  else bounds

/-- Find the earliest and latest accepted tick, or none if no cue matches. -/
def acceptedBounds? (trace : Timeline Nat (Cue E C I)) :=
  trace.foldl (extend target) none

/-- Check both extremes of the target ticks against a source tick. Empty bounds pass. -/
def fitsLag (lag : Interval Int) (t : Nat) : Option (Nat × Nat) → Bool
  | none => true
  | some (lo,hi) => decide (lag.first ≤ (lo : Int) - t ∧ (hi : Int) - t ≤ lag.last)

private theorem fitsLag_extend (lag : Interval Int) (t : Nat) (bounds : Option (Nat × Nat))
    (b : Timed Nat (Cue E C I)) :
    fitsLag lag t (extend target bounds b) ↔ fitsLag lag t bounds ∧
      (target.accepts b → lag.contains ((b.atTime : Int) - t)) := by
  cases h : target.accepts b <;> cases bounds <;> simp [extend,h,fitsLag,Interval.contains]
  omega

private theorem fitsLag_fold (lag : Interval Int) (t : Nat) (trace : Timeline Nat (Cue E C I))
    (bounds : Option (Nat × Nat)) :
    fitsLag lag t (trace.foldl (extend target) bounds) ↔ fitsLag lag t bounds ∧
      ∀ b ∈ trace, target.accepts b → lag.contains ((b.atTime : Int) - t) := by
  induction trace generalizing bounds with
  | nil => simp
  | cons b bs ih => simp [ih,fitsLag_extend,and_assoc]

theorem fitsLag_iff (trace : Timeline Nat (Cue E C I)) (lag : Interval Int) (t : Nat) :
    fitsLag lag t (target.acceptedBounds? trace) ↔
      ∀ b ∈ trace, target.accepts b → lag.contains ((b.atTime : Int) - t) := by
  simpa [fitsLag,acceptedBounds?] using fitsLag_fold target lag t trace none

/-- Check the inclusive range of target minus source ticks for every pair of accepted
responses. Negative values mean the target came first. A cue can match both rules
and pair with itself. If either rule accepts no cue, the check passes.
Use the rules' count checks to require responses. -/
def withinLag (trace : Timeline Nat (Cue E C I)) (lag : Interval Int) : Bool :=
  let bounds := target.acceptedBounds? trace
  trace.all fun a => !source.accepts a || fitsLag lag a.atTime bounds

theorem withinLag_iff (trace : Timeline Nat (Cue E C I)) (lag : Interval Int) :
    source.withinLag target trace lag ↔ ∀ a ∈ trace, source.accepts a →
      ∀ b ∈ trace, target.accepts b → lag.contains ((b.atTime : Int) - a.atTime) := by
  simp only [withinLag,List.all_eq_true,Bool.or_eq_true,fitsLag_iff]
  apply forall_congr'
  intro a
  cases source.accepts a <;> simp

end Gamelib.CueRule
