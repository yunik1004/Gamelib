import Gamelib.Time.CycleIndices

/-! Query one recurring window or count active windows at a tick. -/

namespace Gamelib.Cycle

/-- A recurring half-open window. Width zero never activates. -/
structure Pulse where
  cycle : Cycle
  width : Nat

namespace Pulse
variable (p : Pulse)

def Active (t : Nat) : Prop :=
  ∃ i, p.cycle.due i ≤ t ∧ t < p.cycle.due i + p.width

/-- Test one tick without expanding the window into individual offsets. -/
def active (t : Nat) : Bool :=
  p.cycle.first ≤ t && (t - p.cycle.first) % p.cycle.period < p.width

theorem active_iff (t : Nat) : p.active t ↔ p.Active t := by
  simp only [active,Bool.and_eq_true,decide_eq_true_eq,Active,due]
  have pos := p.cycle.positive
  have eq := Nat.mod_add_div (t-p.cycle.first) p.cycle.period
  rw [Nat.mul_comm p.cycle.period] at eq
  constructor
  · rintro ⟨le,h⟩
    exact ⟨(t-p.cycle.first)/p.cycle.period,by omega,by omega⟩
  · rintro ⟨i,lo,hi⟩
    have n := (Nat.le_div_iff_mul_le pos).mpr
      (show i*p.cycle.period ≤ t-p.cycle.first by omega)
    have := Nat.mul_le_mul_right p.cycle.period n
    omega

/-- Windows at least one period wide stay active from their first tick. -/
theorem active_continuous (wide : p.cycle.period ≤ p.width) (t : Nat) :
    p.Active t ↔ p.cycle.first ≤ t := by
  rw [← active_iff, active, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact and_iff_left (Nat.lt_of_lt_of_le (Nat.mod_lt _ p.cycle.positive) wide)

/-- Keep the latest start at or before `t` if the window is active at `t`.
Otherwise begin with the first start strictly after `t`. -/
def fromTick (t : Nat) : Pulse :=
  {p with cycle := {p.cycle with first := p.cycle.due (p.cycle.count t - if p.active t then 1 else 0)}}

theorem fromTick_active (t u : Nat) (le : t ≤ u) :
    (p.fromTick t).Active u ↔ p.Active u := by
  let k := p.cycle.count t - if p.active t then 1 else 0
  have shift (i : Nat) : (p.fromTick t).cycle.due i = p.cycle.due (k+i) := by
    simp [fromTick, due, k, Nat.add_mul, Nat.add_assoc]
  simp only [Active, shift, show (p.fromTick t).width = p.width from rfl]
  constructor
  · rintro ⟨i,lo,hi⟩
    exact ⟨k+i,lo,hi⟩
  · rintro ⟨i,lo,hi⟩
    by_cases h : k ≤ i
    · exact ⟨i-k,by rwa [Nat.add_sub_of_le h],by rwa [Nat.add_sub_of_le h]⟩
    · have past : p.cycle.due k ≤ t := by
        apply (p.cycle.lt_count k t).mp
        unfold k at *
        split
        · omega
        · next off =>
            have before := (p.cycle.lt_count i t).mp (by omega)
            exact False.elim (off ((p.active_iff t).mpr ⟨i,before,by omega⟩))
      have prior := p.cycle.due_mono (show i ≤ k by omega)
      exact ⟨0,Nat.le_trans past le,Nat.lt_of_lt_of_le hi (Nat.add_le_add_right prior _)⟩

theorem fromTick_early (t u : Nat) (lt : u < t) (h : (p.fromTick t).Active u) :
    p.Active t := by
  by_cases on : p.active t
  · exact (p.active_iff t).mp on
  have first := ((p.fromTick t).active_iff u).mpr h
  simp only [active, Bool.and_eq_true, decide_eq_true_eq] at first
  have start := first.1
  simp only [fromTick, ite_eq_right on, Nat.sub_zero] at start
  exact False.elim (Nat.lt_irrefl _ ((p.cycle.lt_count _ t).mpr (by omega)))

/-- Earliest active tick at or after `t`. Return `t` inside a window and
`none` for width zero. Skip gaps without enumerating ticks or offsets. -/
def nextActive (t : Nat) : Option Nat :=
  if p.width = 0 then none
  else if p.active t then some t else some (p.cycle.nextTick t)

theorem nextActive_spec (t : Nat) :
    match p.nextActive t with
    | none => ∀ u, t ≤ u → ¬ p.Active u
    | some v => t ≤ v ∧ p.Active v ∧ ∀ u, t ≤ u → p.Active u → v ≤ u := by
  by_cases zero : p.width = 0
  · rw [nextActive,ite_eq_left zero]
    rintro u _ ⟨i,lo,hi⟩
    omega
  rw [nextActive,ite_eq_right zero]
  by_cases active : p.active t
  · rw [ite_eq_left active]
    exact ⟨Nat.le_refl _,(p.active_iff t).mp active,fun _ le _ => le⟩
  rw [ite_eq_right active]
  obtain ⟨le,first⟩ := p.cycle.nextTick_spec t
  refine ⟨le,⟨p.cycle.before t,Nat.le_refl _,Nat.lt_add_of_pos_right (by omega)⟩,?_⟩
  rintro u tu ⟨i,lo,hi⟩
  have later : t ≤ p.cycle.due i := by
    apply Nat.le_of_not_gt
    intro early
    exact active ((p.active_iff t).mpr ⟨i,by omega,by omega⟩)
  exact Nat.le_trans (first i later) lo

/-- Each active window counts once even if successive copies overlap. -/
def concurrent (ps : List Pulse) (t : Nat) := ps.countP (fun q => q.active t)

end Pulse
end Gamelib.Cycle
