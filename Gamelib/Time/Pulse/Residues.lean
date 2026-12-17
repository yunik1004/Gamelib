import Gamelib.Time.CycleIntersection
import Gamelib.Time.Pulse.Basic

/-! Represent one recurring window as a union of event cycles. -/

namespace Gamelib.Cycle.Pulse
variable (p : Pulse)

/-- A width of at least one period gives uninterrupted coverage after
the first start. Represent that case by a single cycle of period one. -/
def count := if p.cycle.period ≤ p.width then 1 else p.width

/-- Enumerate active offsets from the first start in increasing order.
Continuous coverage needs just one cycle of period one. Use `count`
to check the list size before constructing it. -/
def residues : List Cycle :=
  if p.cycle.period ≤ p.width then [⟨p.cycle.first,1,by decide⟩]
  else (List.range p.width).map fun i => {p.cycle with first := p.cycle.first + i}

theorem length_residues : p.residues.length = p.count := by
  unfold residues count
  split <;> simp

theorem residue_iff (t : Nat) :
    (∃ c ∈ p.residues, c.Occurs t) ↔ p.Active t := by
  unfold residues
  split
  next full =>
    simp [Occurs,Active,due]
    constructor
    · intro le
      let i := (t - p.cycle.first) / p.cycle.period
      have lo : i * p.cycle.period ≤ t - p.cycle.first := Nat.div_mul_le_self ..
      have hi : t - p.cycle.first < (i+1) * p.cycle.period :=
        (Nat.div_lt_iff_lt_mul p.cycle.positive).mp (Nat.lt_succ_self i)
      rw [Nat.succ_mul] at hi
      exact ⟨i,by omega,by omega⟩
    · rintro ⟨i,lo,_⟩
      omega
  next =>
    simp only [Active,List.mem_map,List.mem_range,occurs_iff,due]
    constructor
    · rintro ⟨_,⟨j,h,rfl⟩,i,eq⟩
      dsimp only at eq
      exact ⟨i,by omega,by omega⟩
    · rintro ⟨i,lo,hi⟩
      let j := t - (p.cycle.first + i * p.cycle.period)
      refine ⟨_,⟨j,by unfold j; omega,rfl⟩,i,?_⟩
      dsimp only
      unfold j
      omega

end Gamelib.Cycle.Pulse
