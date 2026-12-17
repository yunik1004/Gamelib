import Gamelib.Time.TrackPeak.Load
import Gamelib.Core.Threshold.Basic
import Gamelib.Time.Pulse.Search

/-! Search the four possible combinations of extra windows on a two-track bus. -/

namespace Gamelib.Cadence.Mix

private def Earliest (P : Nat → Prop) (x : Option Nat) :=
  (∀ t ∈ x, P t) ∧ ∀ u, P u → ∃ t ∈ x, t ≤ u

private def earlier (x y : Option Nat) : Option Nat :=
  match x, y with
  | none, z | z, none => z
  | some a, some b => some (min a b)

private theorem earlier_spec {P Q : Nat → Prop} {x y : Option Nat}
    (hx : Earliest P x) (hy : Earliest Q y) :
    Earliest (fun t => P t ∨ Q t) (earlier x y) := by
  cases x <;> cases y <;> simp [Earliest,earlier] at * <;> grind

variable {K : Type} (mix : Mix K)

-- Once the baseline covers the remaining copies, wait for the chosen
-- extra windows. The baseline never decreases during that wait.
private def ready (target n : Nat) :=
  Threshold.find? (fun t => target ≤ mix.baseline t + n) mix.settled

private theorem ready_spec (target n : Nat) :
    Earliest (fun t => target ≤ mix.baseline t + n) (mix.ready target n) := by
  have spec := Threshold.find_spec (fun t => decide (target ≤ mix.baseline t + n))
    (fun t => target ≤ mix.baseline t + n) (fun _ => decide_eq_true_iff)
    (fun hit le => Nat.le_trans hit (Nat.add_le_add_right (mix.baseline_le (.inl le)) n))
    mix.settled
  unfold ready
  cases h : Threshold.find? _ mix.settled <;> rw [h] at spec
  · refine ⟨by simp,fun u ok => ?_⟩
    exact False.elim (spec _ (Nat.le_refl _) (Nat.le_trans ok
      (Nat.add_le_add_right (mix.baseline_le (.inr (Nat.le_refl _))) n)))
  · exact ⟨by simpa using spec.1,fun u ok => ⟨_,rfl,spec.2.2 u ok⟩⟩

private theorem wait_spec (target n : Nat) (P : Nat → Prop) (seek : Nat → Option Nat)
    (spec : ∀ t, match seek t with
      | none => ∀ u, t ≤ u → ¬ P u
      | some v => t ≤ v ∧ P v ∧ ∀ u, t ≤ u → P u → v ≤ u) :
    Earliest (fun t => target ≤ mix.baseline t + n ∧ P t)
      ((mix.ready target n).bind seek) := by
  have r := mix.ready_spec target n
  cases h : mix.ready target n with
  | none =>
    refine ⟨by simp,fun u ok => ?_⟩
    obtain ⟨_,mem,_⟩ := r.2 u ok.1
    simp [h] at mem
  | some t =>
    have le (u) (ok : target ≤ mix.baseline u + n) : t ≤ u := by
      obtain ⟨v,mem,l⟩ := r.2 u ok
      simp [h] at mem
      exact mem ▸ l
    specialize spec t
    rw [Option.bind_some]
    cases hit : seek t with
    | none =>
      rw [hit] at spec
      exact ⟨by simp,fun u ok => False.elim (spec u (le u ok.1) ok.2)⟩
    | some v =>
      rw [hit] at spec
      have pass := Nat.le_trans (r.1 t h) (Nat.add_le_add_right (mix.baseline_le (.inl spec.1)) n)
      exact ⟨by simpa using And.intro pass spec.2.1,
        fun u ok => ⟨v,rfl,spec.2.2 u (le u ok.1) ok.2⟩⟩

namespace Internal

/-- Earliest threshold crossing from the baseline and two extra windows. -/
def pairDemand (target : Nat) (a b : Cycle.Pulse) :=
  let one := mix.ready target 1
  earlier (mix.ready target 0) (earlier (one.bind a.nextActive)
    (earlier (one.bind b.nextActive) ((mix.ready target 2).bind (a.nextOverlap b))))

theorem pairDemand_spec (target : Nat) (a b : Cycle.Pulse) (h : mix.extras = [a,b]) :
    match pairDemand mix target a b with
    | none => ∀ t, mix.demand t < target
    | some t => target ≤ mix.demand t ∧ ∀ u, target ≤ mix.demand u → t ≤ u := by
  have spec := earlier_spec (mix.ready_spec target 0)
    (earlier_spec (mix.wait_spec target 1 a.Active a.nextActive a.nextActive_spec)
      (earlier_spec (mix.wait_spec target 1 b.Active b.nextActive b.nextActive_spec)
        (mix.wait_spec target 2 (fun t => a.Active t ∧ b.Active t) (a.nextOverlap b)
          (a.nextOverlap_spec b))))
  have eq (t : Nat) : target ≤ mix.demand t ↔
      target ≤ mix.baseline t + 0 ∨ (target ≤ mix.baseline t + 1 ∧ a.Active t) ∨
      (target ≤ mix.baseline t + 1 ∧ b.Active t) ∨
      (target ≤ mix.baseline t + 2 ∧ a.Active t ∧ b.Active t) := by
    rw [mix.decomposition t,h]
    simp only [Cycle.Pulse.concurrent,List.countP_cons,List.countP_nil,← Cycle.Pulse.active_iff]
    cases ha : a.active t <;> cases hb : b.active t <;> simp <;> omega
  unfold pairDemand
  split
  · next miss =>
      intro t
      apply Nat.lt_of_not_ge
      intro ok
      obtain ⟨_,mem,_⟩ := spec.2 t ((eq t).mp ok)
      simp [miss] at mem
  · next t hit =>
      refine ⟨(eq t).mpr (spec.1 t hit),fun u ok => ?_⟩
      obtain ⟨v,mem,le⟩ := spec.2 u ((eq u).mp ok)
      simp [hit] at mem
      exact mem ▸ le

end Internal
end Gamelib.Cadence.Mix
