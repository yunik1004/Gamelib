import Gamelib.Core.FloorSum
import Gamelib.Time.Pulse.Basic
import Gamelib.Time.CycleIntersection

/-! Find when two recurring windows overlap. -/

namespace Gamelib.Cycle.Pulse

/-- A one-tick window is active exactly when its cycle fires. -/
theorem active_one_iff (p : Pulse) (one : p.width = 1) (t : Nat) :
    p.Active t ↔ p.cycle.Occurs t := by
  rw [Active,one,occurs_iff]
  exact exists_congr fun _ => by omega

/-- If two windows overlap at a tick, the later of their two starts already
lies inside the other window. -/
theorem overlap_starts (p q : Pulse) {t : Nat} (hp : p.Active t) (hq : q.Active t) :
    (∃ i, p.cycle.due i ≤ t ∧ q.Active (p.cycle.due i)) ∨
    (∃ j, q.cycle.due j ≤ t ∧ p.Active (q.cycle.due j)) := by
  obtain ⟨i,pi,pe⟩ := hp
  obtain ⟨j,qj,qe⟩ := hq
  rcases Nat.le_total (p.cycle.due i) (q.cycle.due j) with le | le
  · exact .inr ⟨j,qj,i,le,Nat.lt_of_le_of_lt qj pe⟩
  · exact .inl ⟨i,pi,j,le,Nat.lt_of_le_of_lt pi qe⟩

-- Ignore starts before q opens. Each subsequent start advances the phase
-- inside q by p's period.
private def startsInside (p q : Pulse) (t : Nat) : Bool :=
  let k := p.cycle.before q.cycle.first
  Series.hasResidue (p.cycle.count t - k) p.cycle.period
    (p.cycle.due k - q.cycle.first) q.cycle.period q.width

private theorem startsInside_iff (p q : Pulse) (t : Nat) :
    startsInside p q t ↔ ∃ i, p.cycle.due i ≤ t ∧ q.Active (p.cycle.due i) := by
  let k := p.cycle.before q.cycle.first
  have start : q.cycle.first ≤ p.cycle.due k :=
    Nat.le_of_not_gt fun h => Nat.lt_irrefl k ((p.cycle.lt_before _ _).mpr h)
  have phase (j : Nat) : q.Active (p.cycle.due (k+j)) ↔
      (p.cycle.period*j + (p.cycle.due k - q.cycle.first)) % q.cycle.period < q.width := by
    have eq : p.cycle.due (k+j) = p.cycle.due k + p.cycle.period*j := by
      simp [due,Nat.add_mul,Nat.mul_comm j,Nat.add_assoc]
    rw [← active_iff,active,eq,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    rw [show p.cycle.due k + p.cycle.period*j - q.cycle.first =
      p.cycle.period*j + (p.cycle.due k - q.cycle.first) by omega]
    exact and_iff_right (by omega)
  unfold startsInside
  rw [Series.hasResidue_iff _ _ _ _ _ q.cycle.positive]
  constructor
  · rintro ⟨j,lt,ok⟩
    exact ⟨k+j,(p.cycle.lt_count _ _).mp (by omega),(phase j).mpr ok⟩
  · rintro ⟨i,le,ok⟩
    have lower : k ≤ i := by
      have h := (q.active_iff _).mpr ok
      simp only [active,Bool.and_eq_true,decide_eq_true_eq] at h
      exact Nat.le_of_not_gt fun lt => Nat.not_lt.mpr h.1 ((p.cycle.lt_before _ _).mp lt)
    have := (p.cycle.lt_count _ _).mpr le
    exact ⟨i-k,by omega,(phase _).mp (by rwa [Nat.add_sub_of_le lower])⟩

/-- Do these windows share a tick at or before the inclusive deadline?
Test both sequences of starts without enumerating their occurrences. -/
def hasOverlapBy (p q : Pulse) (t : Nat) : Bool :=
  0 < p.width && 0 < q.width && (startsInside p q t || startsInside q p t)

theorem hasOverlapBy_iff (p q : Pulse) (t : Nat) :
    p.hasOverlapBy q t ↔ ∃ u ≤ t, p.Active u ∧ q.Active u := by
  simp only [hasOverlapBy,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,startsInside_iff]
  constructor
  · rintro ⟨⟨hp,hq⟩,⟨i,le,on⟩ | ⟨i,le,on⟩⟩
    · exact ⟨_,le,⟨i,Nat.le_refl _,by omega⟩,on⟩
    · exact ⟨_,le,on,i,Nat.le_refl _,by omega⟩
  · rintro ⟨u,le,hp,hq⟩
    have event := overlap_starts p q hp hq
    obtain ⟨_,_,_⟩ := hp
    obtain ⟨_,_,_⟩ := hq
    refine ⟨⟨by omega,by omega⟩,?_⟩
    rcases event with ⟨i,l,on⟩ | ⟨i,l,on⟩
    · exact .inl ⟨i,Nat.le_trans l le,on⟩
    · exact .inr ⟨i,Nat.le_trans l le,on⟩

end Gamelib.Cycle.Pulse
