import Gamelib.Core.History
import Gamelib.Core.Threshold.Witness
import Gamelib.Time.Transition.Basic

/-! Find the first failed cut and the longest interval that tolerates a delay. -/

namespace Gamelib.TransitionRule

variable (rule : TransitionRule)

private def failures :=
  (rule.breaks.map (·+1)).filter fun t => !rule.test t

private theorem mem_failures (t : Nat) :
    t ∈ rule.failures ↔ (∃ n ∈ rule.breaks, n+1 = t) ∧ ¬ rule.test t := by
  simp [failures,List.mem_map]

private theorem failure_before {start t : Nat} (le : start ≤ t) (bad : ¬ rule.test t) :
    ∃ u, (u = start ∨ u ∈ rule.failures) ∧ start ≤ u ∧ u ≤ t ∧ ¬ rule.test u := by
  let cuts := start :: rule.breaks.map (·+1)
  obtain ⟨u,mem,ut,same⟩ := boundaryRepresentative cuts t ⟨start,by simp [cuts],le⟩
  have fail : ¬ rule.test u := by
    intro ok
    apply bad
    apply rule.mono u t ut _ ok
    intro n hn
    have rel := same (n+1) (by simp [cuts,hn])
    omega
  refine ⟨u,?_,(same start (by simp [cuts])).mp le,ut,fail⟩
  rcases List.mem_cons.mp mem with eq|hit
  · exact .inl eq
  · exact .inr ((rule.mem_failures u).mpr ⟨List.mem_map.mp hit,fail⟩)

/-- First failing tick at or after `start`. A passing rule can first fail
only immediately after one of its breaks. -/
def firstFailure? (start : Nat) :=
  if rule.test start then (rule.failures.filter (start < ·)).min? else some start

theorem firstFailure_spec (start : Nat) :
    match rule.firstFailure? start with
    | none => ∀ t, start ≤ t → rule.test t
    | some u => start ≤ u ∧ ¬ rule.test u ∧ ∀ t, start ≤ t → ¬ rule.test t → u ≤ t := by
  unfold firstFailure?
  by_cases ok : rule.test start
  · rw [ite_eq_left ok]
    have witness : ∀ t, start ≤ t → ¬ rule.test t →
        ∃ u ∈ rule.failures.filter (start < ·), u ≤ t := by
      intro t le bad
      obtain ⟨u,mem,lo,hi,fail⟩ := rule.failure_before le bad
      have ne : u ≠ start := by rintro rfl; contradiction
      exact ⟨u,List.mem_filter.mpr ⟨mem.resolve_left ne,decide_eq_true (by omega)⟩,hi⟩
    cases eq : (rule.failures.filter (start < ·)).min? with
    | none =>
      intro t le
      apply Classical.byContradiction
      intro bad
      obtain ⟨u,mem,_⟩ := witness t le bad
      rw [List.min?_eq_none_iff.mp eq] at mem
      contradiction
    | some u =>
      obtain ⟨mem,first⟩ := List.min?_eq_some_iff.mp eq
      obtain ⟨hit,lt⟩ := List.mem_filter.mp mem
      refine ⟨Nat.le_of_lt (of_decide_eq_true lt),((rule.mem_failures _).mp hit).2,?_⟩
      intro t le bad
      obtain ⟨k,h,kt⟩ := witness t le bad
      exact Nat.le_trans (first _ h) kt
  · rw [ite_eq_right ok]
    exact ⟨Nat.le_refl _,ok,fun _ le _ => le⟩

private def safe (resets : List Nat) (delay start : Nat) :=
  rule.test start && resets.all (fun u => u ≤ start || start + delay < u)

private theorem safe_iff (delay start : Nat) :
    rule.safe rule.failures delay start ↔ ∀ t, start ≤ t → t ≤ start+delay → rule.test t := by
  simp only [safe,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,rest⟩ t lo hi
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,mem,le,ut,fail⟩ := rule.failure_before lo bad
    have ne : u ≠ start := by rintro rfl; contradiction
    have := rest u (mem.resolve_left ne)
    omega
  · intro all
    refine ⟨all start (Nat.le_refl _) (by omega),?_⟩
    intro u mem
    have := ((rule.mem_failures u).mp mem).2
    by_cases h : u ≤ start ∨ start+delay < u
    · exact h
    · exact (this (all u (by omega) (by omega))).elim

/-- Require every actual cut from the requested tick through `delay` ticks
later to pass. The search bounds on this rule constrain the requested tick. -/
def tolerate (delay : Nat) : TransitionRule :=
  { test := rule.safe rule.failures delay
    breaks := rule.breaks.map (· - delay)
    mono := by
      intro a b le stable ok
      apply (rule.safe_iff delay b).mpr
      have pass := (rule.safe_iff delay a).mp ok
      intro t bt hi
      by_cases inside : t ≤ a+delay
      · exact pass t (by omega) inside
      apply rule.mono (a+delay) t (by omega) _ (pass _ (by omega) (Nat.le_refl _))
      intro n mem
      have := stable _ (List.mem_map.mpr ⟨n,mem,rfl⟩)
      omega }

theorem tolerate_iff (delay start : Nat) :
    (rule.tolerate delay).test start ↔ ∀ t, start ≤ t → t ≤ start+delay → rule.test t :=
  rule.safe_iff delay start

-- Evaluate the rule at reset ticks once across the entire search for a length.
private def candidate (lo hi : Nat) : Nat → Option Nat :=
  let resets := rule.failures
  fun slack =>
    let delay := hi-lo-slack
    Threshold.firstBetween? (rule.safe resets delay) lo (hi-delay)
      (rule.breaks.map (· - delay))

private def Covers (lo hi slack start : Nat) :=
  lo ≤ start ∧ start+(hi-lo-slack) ≤ hi ∧
    ∀ t, start ≤ t → t ≤ start+(hi-lo-slack) → rule.test t

private theorem candidate_spec (lo hi slack : Nat) :
    match rule.candidate lo hi slack with
    | none => ∀ s, ¬ rule.Covers lo hi slack s
    | some s => rule.Covers lo hi slack s ∧ ∀ u, rule.Covers lo hi slack u → s ≤ u := by
  let delay := hi-lo-slack
  have spec := (rule.tolerate delay).earliest_spec lo (hi-delay)
  rw [show rule.candidate lo hi slack = (rule.tolerate delay).earliest? lo (hi-delay) from rfl]
  cases eq : (rule.tolerate delay).earliest? lo (hi-delay) <;> rw [eq] at spec
  · rintro s ⟨l,r,ok⟩
    exact spec s l (by unfold delay; omega) ((rule.tolerate_iff ..).mpr ok)
  · obtain ⟨a,b,ok,first⟩ := spec
    refine ⟨⟨a,by unfold delay at b; omega,(rule.tolerate_iff ..).mp ok⟩,?_⟩
    rintro u ⟨l,r,pass⟩
    exact first u l (by unfold delay; omega) ((rule.tolerate_iff ..).mpr pass)

/-- Longest consecutive run of passing ticks in the inclusive range.
Return a half-open window, choosing the earliest start among ties. -/
def longestWindow? (lo hi : Nat) : Option Window :=
  (Threshold.findWith? (rule.candidate lo hi) (hi-lo)).map fun (slack,s) =>
    ⟨s,s+(hi-lo-slack)+1,by omega⟩

theorem longestWindow_spec (lo hi : Nat) :
    match rule.longestWindow? lo hi with
    | none => ∀ t, lo ≤ t → t ≤ hi → ¬ rule.test t
    | some w =>
      lo ≤ w.start ∧ w.stop ≤ hi+1 ∧ (∀ t, w.active t → rule.test t) ∧
      ∀ v : Window, lo ≤ v.start → v.stop ≤ hi+1 → (∀ t, v.active t → rule.test t) →
        v.stop-v.start ≤ w.stop-w.start ∧
        (v.stop-v.start = w.stop-w.start → w.start ≤ v.start) := by
  let P := fun n => ∃ s, rule.Covers lo hi n s
  have check : ∀ n, (rule.candidate lo hi n).isSome ↔ P n := by
    intro n
    have h := rule.candidate_spec lo hi n
    cases eq : rule.candidate lo hi n <;> rw [eq] at h
    · exact iff_of_false (by simp) (fun ⟨s,ok⟩ => h s ok)
    · exact iff_of_true rfl ⟨_,h.1⟩
  have spec := Threshold.findWith_spec P _ check (by
    rintro a b ⟨s,l,r,ok⟩ le
    exact ⟨s,l,by omega,fun t x y => ok t x (by omega)⟩) (hi-lo)
  unfold longestWindow?
  cases eq : Threshold.findWith? (rule.candidate lo hi) (hi-lo) with
  | none =>
    rw [eq] at spec
    intro t l r ok
    apply spec (hi-lo) (Nat.le_refl _)
    exact ⟨t,l,by omega,fun u tu ut => by rwa [show u = t by omega]⟩
  | some pair =>
    obtain ⟨n,s⟩ := pair
    rw [eq] at spec
    obtain ⟨hit,_,bound,least⟩ := spec
    have found := rule.candidate_spec lo hi n
    rw [hit] at found
    obtain ⟨⟨l,r,ok⟩,first⟩ := found
    simp only [Option.map_some,Window.active,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨l,by omega,fun t h => ok t h.1 (by omega),?_⟩
    intro v vl vr pass
    have ord := v.ordered
    have best := least (hi-lo-(v.stop-v.start-1))
      ⟨v.start,vl,by omega,fun t a b => pass t ⟨a,by omega⟩⟩
    refine ⟨by omega,?_⟩
    intro same
    exact first v.start ⟨vl,by omega,fun t a b => pass t ⟨a,by omega⟩⟩

end Gamelib.TransitionRule
