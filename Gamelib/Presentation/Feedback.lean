import Gamelib.Presentation.Representation

namespace Gamelib

/-- An asset can support more than one channel. Duplicate IDs remain ambiguous. -/
structure Catalog (Id Channel : Type) where
  entries : List (Id × List Channel)

inductive BindingIssue where
  | missing | ambiguous | wrongChannel
  deriving DecidableEq, Repr

variable {I C E : Type} [DecidableEq I] [DecidableEq C]

def Catalog.issue (catalog : Catalog I C) (key : I) (channel : C) : Option BindingIssue :=
  match catalog.entries.filter (·.1 == key) with
  | [] => some .missing
  | [(_, channels)] => if channels.contains channel then none else some .wrongChannel
  | _ => some .ambiguous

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

/-- The same tick unit applies to the file duration and both loop points. -/
def Audio.loopFits (duration first stop : Nat) : Bool :=
  first < stop && stop ≤ duration

/-- Measure the final display string using the caller's font, code point or cell metric. -/
def textFits (measure : String → Nat) (limit : Nat) (value : String) : Bool :=
  measure value ≤ limit

end Gamelib

namespace Gamelib.Animation
variable {P : Type}

/-- Count entries into a visible state. Holding that state across frames counts once. -/
def pulses (clip : Animation Nat P) (visible : P → Bool) : Nat :=
  let states := clip.frames.map (visible ·.event)
  ((false :: states).zip states).countP fun (before,after) => !before && after

/-- Full clips begin at tick zero, with distinct keys strictly before the end. -/
def fits (clip : Animation Nat P) (duration frameCount : Nat) : Bool :=
  let times := clip.frames.map Timed.atTime
  times.length == frameCount && times.head? == some 0 &&
    (times.zip (times.drop 1)).all (fun (a,b) => a < b) && times.all (· < duration)

end Gamelib.Animation
