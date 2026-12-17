import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Feedback.Plan
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Threshold.Candidates
import Gamelib.Presentation.CueCompletion.Search

namespace Gamelib.CuePlan

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

variable (start through : Nat)

private abbrev Output (E C I : Type) := Timed Nat (Cue E C I)

inductive CompletionTiming (E C I : Type) where
  | complete
  | impossible
  | latest (tick : Nat) (additions : Timeline Nat (Cue E C I))
  deriving Repr, DecidableEq

-- Each interval ends just before a rule opens or just as a rule closes.
private def ends :=
  (distinctFirst ((plan.completionBoundaries (through+1)).map (· - 1))).filter (fun n => start ≤ n && n ≤ through)

private theorem delayToEnd (budget : Nat) (fixed : Timeline Nat (Cue E C I)) (k : Nat)
    (lo : start ≤ k) (hi : k ≤ through) (ok : plan.canCompleteWithin k through budget fixed) :
    ∃ t ∈ plan.ends start through, k ≤ t ∧ plan.canCompleteWithin t through budget fixed := by
  let ts := (plan.ends start through).filter (k ≤ ·)
  have horizon : through ∈ ts := by simp [ts,ends,distinctFirst_eq,completionBoundaries,hi,Nat.le_trans lo hi]
  let t := ts.min (List.ne_nil_of_mem horizon)
  obtain ⟨mem,kt⟩ := List.mem_filter.mp (List.min_mem (l := ts) (List.ne_nil_of_mem horizon))
  have ht : t ≤ through := List.min_le_of_mem horizon
  have bound (n : Nat) (m : n ∈ plan.completionBoundaries (through+1)) (later : k < n) : t < n := by
    by_cases h : n ≤ through
    · have mn : n-1 ∈ ts := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_filter.mpr ⟨?_,?_⟩,?_⟩
        · rw [distinctFirst_eq]
          exact List.mem_eraseDups.mpr (List.mem_map_of_mem m)
        all_goals simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
      exact Nat.lt_of_le_of_lt (List.min_le_of_mem mn) (by omega)
    omega
  let shift := fun x : Output E C I => {x with atTime := max x.atTime t}
  obtain ⟨xs,pass,times,len⟩ := (plan.canCompleteWithin_iff k through budget fixed).mp ok
  have same (r : CueRule E C I) (hr : r ∈ plan.rules) (x : Output E C I) (hx : x ∈ xs) :
      r.accepts (shift x) ↔ r.accepts x := by
    apply Bool.eq_iff_iff.mp
    apply plan.accepts_eq_between_boundaries (through+1) x (max x.atTime t) _ r hr
    intro n mn
    have := times x hx
    have := bound n mn
    omega
  refine ⟨t,mem,of_decide_eq_true kt,(plan.canCompleteWithin_iff _ _ _ _).mpr
    ⟨xs.map shift,?_,?_,by simpa using len⟩⟩
  · obtain ⟨rules,events⟩ := (plan.accepts_iff _ _).mp pass
    apply (plan.accepts_iff _ _).mpr
    constructor
    · intro r hr
      obtain ⟨d,v,c⟩ := rules r hr
      refine ⟨d,v,?_⟩
      simpa only [CueRule.satisfied,List.countP_append,List.countP_map,
        List.countP_congr (p := r.accepts ∘ shift) (same r hr)] using c
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact events y (List.mem_append_left _ h)
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨le,r,hr,hit⟩ := events x (List.mem_append_right _ hx)
      exact ⟨Nat.max_le.mpr ⟨le,ht⟩,r,hr,(same r hr x hx).mpr hit⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact Nat.le_max_right ..

/-- Delay the first new output within the count budget, then minimize the number of additions. -/
def latestCompletionWithin (budget : Nat) (fixed : Timeline Nat (Cue E C I)) : CompletionTiming E C I :=
  if plan.accepts through fixed then .complete else
    match Threshold.greatestAmong? (fun n => plan.canCompleteWithin n through budget fixed)
        (plan.ends start through) with
    | none => .impossible
    | some n =>
      match plan.completionWithin? n through budget fixed with
      | none => .impossible
      | some xs => .latest n xs

theorem latestCompletionWithin_spec (budget : Nat) (fixed : Timeline Nat (Cue E C I)) :
    match plan.latestCompletionWithin start through budget fixed with
    | .complete => plan.accepts through fixed
    | .impossible => ¬ plan.canCompleteWithin start through budget fixed
    | .latest t xs => ¬ plan.accepts through fixed ∧ start ≤ t ∧ t ≤ through ∧
        plan.completion? t through fixed = some xs ∧ plan.accepts through (fixed ++ xs) ∧
        xs.length ≤ budget ∧
        (∃ x tail, xs = x :: tail ∧ x.atTime = t) ∧
        (∀ k, plan.canCompleteWithin k through budget fixed ↔ k ≤ t) ∧
        (∀ other : Timeline Nat (Cue E C I), plan.accepts through (fixed ++ other) →
          (∀ x ∈ other, t ≤ x.atTime) → xs.length ≤ other.length) := by
  unfold latestCompletionWithin
  by_cases missing : plan.accepts through fixed
  · rw [ite_eq_left missing]
    exact missing
  rw [ite_eq_right missing]
  have bound (k : Nat) (ok : plan.canCompleteWithin k through budget fixed) : k ≤ through := by
    obtain ⟨xs,pass,times,_⟩ := (plan.canCompleteWithin_iff k through budget fixed).mp ok
    cases xs with
    | nil => exact False.elim (missing (by simpa using pass))
    | cons x tail =>
      exact Nat.le_trans (times x (by simp))
        (((plan.accepts_iff through _).mp pass).2 x (List.mem_append_right _ (by simp))).1
  have h := Threshold.greatestAmong_spec (fun n => plan.canCompleteWithin n through budget fixed)
    (fun n => plan.canCompleteWithin n through budget fixed = true) (fun _ => Iff.rfl)
    (plan.ends start through)
    (fun _ _ ok le => plan.canCompleteWithin_mono through fixed le (Nat.le_refl _) ok)
  cases eq : Threshold.greatestAmong? _ _ with
  | none =>
    rw [eq] at h
    intro ok
    obtain ⟨t,mem,_,pass⟩ := plan.delayToEnd start through budget fixed start
      (Nat.le_refl _) (bound _ ok) ok
    exact h t mem pass
  | some n =>
    rw [eq] at h
    obtain ⟨mem,ok,last⟩ := h
    have lo : start ≤ n := by
      have h := (List.mem_filter.mp mem).2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1
    have upper (k : Nat) (pass : plan.canCompleteWithin k through budget fixed) : k ≤ n := by
      by_cases early : k ≤ start
      · omega
      obtain ⟨t,m,le,hit⟩ :=
        plan.delayToEnd start through budget fixed k (by omega) (bound _ pass) pass
      exact Nat.le_trans le (last t m hit)
    have spec := plan.completion_spec n through fixed
    simp only [completionWithin?_eq]
    cases hit : plan.completion? n through fixed with
    | none =>
      rw [hit] at spec
      obtain ⟨xs,pass,times,_⟩ := (plan.canCompleteWithin_iff _ _ _ _).mp ok
      exact False.elim (spec xs times pass)
    | some xs =>
      rw [hit] at spec
      obtain ⟨pass,times,sorted,_⟩ := spec
      obtain ⟨ys,valid,after,size⟩ := (plan.canCompleteWithin_iff _ _ _ _).mp ok
      have fits := Nat.le_trans (plan.completion_shortest _ _ _ _ ys hit valid after) size
      simp only [Option.filter_some,decide_eq_true fits,ite_true]
      refine ⟨missing,lo,bound _ ok,hit,pass,fits,?_,
        fun k => ⟨upper k,fun le => plan.canCompleteWithin_mono through fixed le (Nat.le_refl _) ok⟩,
        fun other => plan.completion_shortest _ _ _ _ other hit⟩
      cases xs with
      | nil => exact False.elim (missing (by simpa using pass))
      | cons x tail =>
        refine ⟨x,tail,rfl,Nat.le_antisymm (upper _ ?_) (times x (by simp)).1⟩
        apply (plan.canCompleteWithin_iff _ _ _ _).mpr
        refine ⟨x :: tail,pass,?_,fits⟩
        intro y mem
        rcases List.mem_cons.mp mem with rfl | hy
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp sorted).1 y hy

/-- Delay the first new output as long as possible, then minimize the number of additions. -/
def latestCompletion (fixed : Timeline Nat (Cue E C I)) : CompletionTiming E C I :=
  plan.latestCompletionWithin start through (plan.unmetCount fixed) fixed

theorem latestCompletion_spec (fixed : Timeline Nat (Cue E C I)) :
    match plan.latestCompletion start through fixed with
    | .complete => plan.accepts through fixed
    | .impossible => ¬ plan.canComplete start through fixed
    | .latest t xs => ¬ plan.accepts through fixed ∧ start ≤ t ∧ t ≤ through ∧
        plan.completion? t through fixed = some xs ∧ plan.accepts through (fixed ++ xs) ∧
        (∃ x tail, xs = x :: tail ∧ x.atTime = t) ∧
        (∀ k, plan.canComplete k through fixed ↔ k ≤ t) ∧
        (∀ other : Timeline Nat (Cue E C I), plan.accepts through (fixed ++ other) →
          (∀ x ∈ other, t ≤ x.atTime) → xs.length ≤ other.length) := by
  have h := plan.latestCompletionWithin_spec start through (plan.unmetCount fixed) fixed
  simp only [canCompleteWithin_saturated _ _ _ _ fixed (Nat.le_refl _)] at h
  unfold latestCompletion
  cases hit : plan.latestCompletionWithin _ _ _ _ <;> rw [hit] at h
  · exact h
  · exact h
  · obtain ⟨missing,lo,hi,found,pass,_,first,last,shortest⟩ := h
    exact ⟨missing,lo,hi,found,pass,first,last,shortest⟩

/-- Once the budget covers all unmet counts, extra capacity cannot change the result. -/
theorem latestCompletionWithin_saturated (budget : Nat) (fixed : Timeline Nat (Cue E C I))
    (enough : (plan.rules.map fun r => r.count.first - fixed.countP r.accepts).sum ≤ budget) :
    plan.latestCompletionWithin start through budget fixed =
      plan.latestCompletion start through fixed := by
  unfold latestCompletion latestCompletionWithin
  simp only [plan.canCompleteWithin_saturated _ through budget fixed enough,
    plan.canCompleteWithin_saturated _ through _ fixed (Nat.le_refl _),
    plan.completionWithin?_saturated _ through budget fixed enough,
    plan.completionWithin?_saturated _ through _ fixed (Nat.le_refl _)]

end Gamelib.CuePlan
