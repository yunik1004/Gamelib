import Gamelib.Space.Crossing

/-! Detect forward crossings of finite, directed line segments. -/

namespace Gamelib.Crossing

/-- Travel from the right of the directed segment `a → b` to its left.
Both endpoints belong to the gate. A zero-length gate never fires. -/
structure Gate (E : Type) where
  event : E
  a : Rat × Rat
  b : Rat × Rat
  priority : Nat := 0
  deriving Repr, DecidableEq

variable {E : Type}

namespace Gate
variable (g : Gate E)

/-- Signed cross product. Points to the left have positive values. -/
def side (p : Rat × Rat) : Rat :=
  (g.b.1 - g.a.1) * (p.2 - g.a.2) - (g.b.2 - g.a.2) * (p.1 - g.a.1)

/-- Position at fraction `t` along the movement step. -/
def point (start stop : Rat × Rat) (t : Rat) : Rat × Rat :=
  (start.1 + t * (stop.1 - start.1), start.2 + t * (stop.2 - start.2))

/-- Closed bounding box of the segment. On its line this selects the finite gate. -/
abbrev inside (p : Rat × Rat) : Prop :=
  min g.a.1 g.b.1 ≤ p.1 ∧ p.1 ≤ max g.a.1 g.b.1 ∧
  min g.a.2 g.b.2 ≤ p.2 ∧ p.2 ≤ max g.a.2 g.b.2

variable (mode : Crossing) (start stop : Rat × Rat)

/-- Keep the original signed values for ordering the trigger with other hits. -/
def trigger? : Option (Trigger E) := do
  let before := g.side start
  let after := g.side stop
  let t ← mode.fraction? before after
  if g.inside (point start stop t) then some ⟨g.event,before,after,g.priority⟩ else none

theorem side_point_zero {t : Rat} (hit : mode.fraction? (g.side start) (g.side stop) = some t) :
    g.side (point start stop t) = 0 := by
  rw [show g.side (point start stop t) =
    g.side start + t * (g.side stop - g.side start) by simp only [side,point]; grind]
  exact mode.fraction_zero hit

theorem trigger?_eq_some_iff (x : Trigger E) :
    g.trigger? mode start stop = some x ↔
      (∃ t, mode.fraction? (g.side start) (g.side stop) = some t ∧
        g.inside (point start stop t)) ∧ x = ⟨g.event,g.side start,g.side stop,g.priority⟩ := by
  cases h : mode.fraction? (g.side start) (g.side stop) <;> simp [trigger?,h] <;> grind

theorem trigger?_of_degenerate (same : g.a = g.b) :
    g.trigger? mode start stop = none := by
  have zero (p : Rat × Rat) : g.side p = 0 := by unfold side; rw [same]; grind
  cases mode <;> simp [trigger?,zero,fraction?]

end Gate

/-- Sweep finite gates in crossing order with the same priorities and strict
collision cutoff as `sweep`. -/
def sweepGates (mode : Crossing) (start stop : Rat × Rat) (gates : List (Gate E))
    (cutoff : Option Rat := none) : Timeline Rat E :=
  mode.sweep (gates.filterMap (·.trigger? mode start stop)) cutoff

/-- Every reported hit is on a finite gate at the reported fraction.
A gate's endpoints are inclusive, so shared endpoints can give several hits. -/
theorem mem_sweepGates_iff (mode : Crossing) (start stop : Rat × Rat) (gates : List (Gate E))
    (cutoff : Option Rat) (y : Timed Rat E) :
    y ∈ mode.sweepGates start stop gates cutoff ↔
      (∃ g ∈ gates, g.event = y.event ∧
        mode.fraction? (g.side start) (g.side stop) = some y.atTime ∧
        g.inside (Gate.point start stop y.atTime)) ∧
      ∀ endTime, cutoff = some endTime → y.atTime < endTime := by
  rw [sweepGates,mem_sweep_iff]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨x,hx,hit,same⟩
    obtain ⟨g,hg,trigger⟩ := List.mem_filterMap.mp hx
    obtain ⟨⟨t,found,inside⟩,rfl⟩ := (g.trigger?_eq_some_iff mode start stop x).mp trigger
    have eq : t = y.atTime := Option.some.inj (found.symm.trans hit)
    exact ⟨g,hg,same,hit,eq ▸ inside⟩
  · rintro ⟨g,hg,same,hit,inside⟩
    refine ⟨⟨g.event,g.side start,g.side stop,g.priority⟩,?_,hit,same⟩
    exact List.mem_filterMap.mpr ⟨g,hg,(g.trigger?_eq_some_iff mode start stop _).mpr
      ⟨⟨_,hit,inside⟩,rfl⟩⟩

end Gamelib.Crossing
