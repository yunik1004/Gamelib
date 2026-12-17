import Gamelib.Time.Capacity.Excess
import Gamelib.Presentation.Particles.Emitter
import Gamelib.Presentation.Particles.Playback
import Gamelib.Presentation.Particles.Schedule

namespace Gamelib.Particle

variable {I : Type}

variable (effects : List (Emitter I)) (cost : I → Nat)

/-- Earliest peak time and weighted particle count. An empty scene peaks at zero. -/
def peak : Nat × Nat :=
  let tick := (budget 0 cost).peakTime () (schedule effects)
  (tick,loadAt effects cost tick)

theorem peak_spec (tick : Nat) :
    loadAt effects cost tick ≤ (peak effects cost).2 ∧
      (loadAt effects cost tick = (peak effects cost).2 → (peak effects cost).1 ≤ tick) := by
  have h := (budget 0 cost).peak_spec () (schedule effects) tick
  simp only [Capacity.peak,schedule_load] at h
  exact h

theorem peak_le_iff (limit : Nat) :
    (peak effects cost).2 ≤ limit ↔ ∀ t, loadAt effects cost t ≤ limit :=
  ⟨fun bound t => Nat.le_trans (peak_spec effects cost t).1 bound,
    fun ok => ok (peak effects cost).1⟩

/-- Earliest tick strictly exceeding the budget. -/
def firstOverload (limit : Nat) :=
  (budget limit cost).firstOverload? () (schedule effects)

theorem firstOverload_spec (limit : Nat) :
    match firstOverload effects cost limit with
    | none => ∀ t, loadAt effects cost t ≤ limit
    | some t => limit < loadAt effects cost t ∧ ∀ u < t, loadAt effects cost u ≤ limit := by
  have h := (budget limit cost).firstOverload_spec () (schedule effects)
  unfold firstOverload
  split <;> rename_i hit <;> rw [hit] at h <;> simp only [schedule_load] at h <;> exact h

end Gamelib.Particle
