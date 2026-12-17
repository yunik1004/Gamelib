import Gamelib.Core.Foundation.Types
import Gamelib.Time.Spacetime.Basic

namespace Gamelib

variable {I C E : Type} [DecidableEq I] [DecidableEq C]

/-- A response to one trigger occurrence. Use distinct occurrence IDs for repeated inputs. -/
structure Cue (Event Channel Id : Type) where
  cause : Event
  channel : Channel
  asset : Id
  deriving DecidableEq, Repr

/-- Count accepted variants within an inclusive delay range. A maximum of zero forbids a cue. -/
structure CueRule (Event Channel Id : Type) where
  trigger : Timed Nat Event
  channel : Channel
  variants : List Id
  delay : Interval Nat
  count : Interval Nat

namespace CueRule
variable [DecidableEq E] (r : CueRule E C I)

def accepts (c : Timed Nat (Cue E C I)) : Bool :=
  c.event.cause == r.trigger.event && c.event.channel == r.channel &&
  r.variants.contains c.event.asset && r.trigger.atTime ≤ c.atTime &&
  decide (r.delay.contains (c.atTime - r.trigger.atTime))

def satisfied (trace : Timeline Nat (Cue E C I)) : Bool :=
  decide (r.count.contains (trace.countP r.accepts))

theorem satisfied_iff (trace : Timeline Nat (Cue E C I)) :
    r.satisfied trace = true ↔
      r.count.first ≤ trace.countP r.accepts ∧ trace.countP r.accepts ≤ r.count.last := by
  simp [satisfied, Interval.contains]

/-- Every response counted by the narrower rule also counts against the broader cap. -/
def exceeds (cap : CueRule E C I) : Bool :=
  r.trigger.event == cap.trigger.event && r.trigger.atTime == cap.trigger.atTime &&
  r.channel == cap.channel && r.variants.all cap.variants.contains &&
  cap.delay.first ≤ r.delay.first && r.delay.last ≤ cap.delay.last &&
  cap.count.last < r.count.first

def conflicts (s : CueRule E C I) : Bool := r.exceeds s || s.exceeds r

private theorem exceeds_impossible (s : CueRule E C I) (h : r.exceeds s = true)
    (trace : Timeline Nat (Cue E C I)) (hr : r.satisfied trace = true)
    (hs : s.satisfied trace = true) : False := by
  simp [exceeds] at h
  obtain ⟨⟨⟨⟨⟨⟨e,t⟩,c⟩,v⟩,a⟩,b⟩,limit⟩ := h
  have le : trace.countP r.accepts ≤ trace.countP s.accepts := by
    apply List.countP_mono_left
    intro x _ hx
    simp [accepts, Interval.contains, e, t, c] at hx ⊢
    obtain ⟨⟨⟨⟨event,channel⟩,member⟩,time⟩,lo,hi⟩ := hx
    exact ⟨⟨⟨⟨event,channel⟩,v _ member⟩,time⟩,by omega,by omega⟩
  rw [satisfied_iff] at hr hs
  omega

theorem incompatible (s : CueRule E C I) (h : r.conflicts s = true)
    (trace : Timeline Nat (Cue E C I)) (hr : r.satisfied trace = true) :
    s.satisfied trace = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact r.exceeds_impossible s h trace hr hs
  · exact s.exceeds_impossible r h trace hs hr

end CueRule
end Gamelib
