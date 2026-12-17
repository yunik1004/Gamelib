import Gamelib.Interaction.DoubleTap.Timing
import Gamelib.Logic.Bands.Fitting

/-! Fit per-key latency constraints or identify a conflicting pair of trials. -/

namespace Gamelib.DoubleTap

inductive Requirement where
  | pair (elapsed : Nat)
  | separate (elapsed : Nat)
  | singleWithin (ticks : Nat)
  | singleAt (ticks : Nat)
  deriving Repr, DecidableEq

structure Trial (K Id : Type) where
  id : Id
  key : K
  want : Requirement
  deriving Repr, DecidableEq

variable {K Id : Type}

/-- Test the release interval or the worst delay of an isolated single. -/
def Requirement.fits (want : Requirement) (gap : Option Nat) : Prop :=
  match want with
  | .pair d => d < latency gap
  | .separate d => latency gap ≤ d
  | .singleWithin t => latency gap ≤ t
  | .singleAt t => latency gap = t

instance (want : Requirement) (gap : Option Nat) : Decidable (want.fits gap) := by
  cases want <;> unfold Requirement.fits <;> infer_instance

/-- Return the first trial that fails under the current key settings, in list order. -/
def firstFailedTrial? (gap : K → Option Nat) (trials : List (Trial K Id)) :=
  trials.find? fun t => decide (¬ t.want.fits (gap t.key))

theorem firstFailedTrial_eq_none_iff (gap : K → Option Nat) (trials : List (Trial K Id)) :
    firstFailedTrial? gap trials = none ↔ ∀ t ∈ trials, t.want.fits (gap t.key) := by
  simp [firstFailedTrial?,List.find?_eq_none]

theorem firstFailedTrial_eq_some_iff (gap : K → Option Nat) (trials : List (Trial K Id))
    (t : Trial K Id) :
    firstFailedTrial? gap trials = some t ↔
      ¬ t.want.fits (gap t.key) ∧ ∃ pre post, trials = pre ++ t :: post ∧
        ∀ x ∈ pre, x.want.fits (gap x.key) := by
  simp [firstFailedTrial?,List.find?_eq_some_iff_append]

private def limit (t : Trial K Id) : Band (Trial K Id) :=
  match t.want with
  | .pair d => ⟨"",d+1,none,t⟩
  | .separate d | .singleWithin d => ⟨"",0,some (d+1),t⟩
  | .singleAt d => ⟨"",d,some (d+1),t⟩

private theorem limit_iff (t : Trial K Id) (g : Option Nat) :
    (limit t).accepts (latency g) ↔ t.want.fits g := by
  cases h : t.want <;> simp [limit,h,Band.accepts,Requirement.fits] <;> omega

section
variable [DecidableEq K] (gap : K → Option Nat) (trials : List (Trial K Id))

/-- Preserve trial order and labels when grouping latency ranges by key. -/
def Internal.trialLimits := trials.map fun t => (t.key,limit t)

/-- Minimize the change in single-tap latency per key. Conflicts retain both trials. -/
def tune : Except (Trial K Id × Trial K Id) (K → Option Nat) :=
  match Band.fit (Internal.trialLimits trials) (fun k => latency (gap k)) with
  | .error (_,a,b) => .error (a.output,b.output)
  | .ok values => .ok fun k => gapForLatency (values k)

def distance (a b : Option Nat) :=
  (latency a - latency b) + (latency b - latency a)

theorem tune_spec :
    match tune gap trials with
    | .error (a,b) => a ∈ trials ∧ b ∈ trials ∧ a.key = b.key ∧
        ∀ g, ¬ (a.want.fits g ∧ b.want.fits g)
    | .ok out =>
        (∀ t ∈ trials, t.want.fits (out t.key)) ∧
        ∀ k g, (∀ t ∈ trials, t.key = k → t.want.fits g) → g ≠ out k →
          distance (out k) (gap k) < distance g (gap k) := by
  have spec := Band.fit_spec (Internal.trialLimits trials) (fun k => latency (gap k))
  unfold tune
  cases h : Band.fit (Internal.trialLimits trials) (fun k => latency (gap k)) <;> rw [h] at spec
  · rename_i err
    obtain ⟨k,r,s⟩ := err
    obtain ⟨hr,hs,bad⟩ := spec
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp hr
    obtain ⟨b,hb,eq'⟩ := List.mem_map.mp hs
    simp only [Prod.mk.injEq] at eq eq'
    obtain ⟨ka,rfl⟩ := eq
    obtain ⟨kb,rfl⟩ := eq'
    have out : ∀ t : Trial K Id, (limit t).output = t := by
      intro t
      cases e : t.want <;> simp [limit,e]
    simp only [out]
    refine ⟨ha,hb,ka.trans kb.symm,fun g => ?_⟩
    simpa only [limit_iff] using bad (latency g)
  · rename_i values
    constructor
    · intro t ht
      apply (limit_iff t _).mp
      rw [latency_gapForLatency]
      exact spec.1 t.key (limit t) (List.mem_map_of_mem ht)
    · intro k g valid ne
      simp only [distance,latency_gapForLatency]
      apply spec.2 k (latency g)
      · intro r hr
        obtain ⟨t,ht,eq⟩ := List.mem_map.mp hr
        simp only [Prod.mk.injEq] at eq
        rw [← eq.2]
        exact (limit_iff t _).mpr (valid t ht eq.1)
      · intro eq
        apply ne
        change g = gapForLatency (values k)
        rw [← eq]
        exact (gapForLatency_latency g).symm

theorem tune_passes {out : K → Option Nat} (ok : tune gap trials = .ok out) :
    firstFailedTrial? out trials = none := by
  have spec := tune_spec gap trials
  rw [ok] at spec
  exact (firstFailedTrial_eq_none_iff out trials).mpr spec.1

end

end Gamelib.DoubleTap
