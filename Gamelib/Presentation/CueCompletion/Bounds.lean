import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Feedback.Plan

namespace Gamelib.CueRule

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]

/-- Can both rules count a single output at or after the given tick?
Counts and catalog validity are separate checks. -/
def sharesAfter (r s : CueRule E C I) (start : Nat) :=
  r.trigger.event == s.trigger.event && r.channel == s.channel &&
    r.variants.any s.variants.contains &&
    max start (max (r.trigger.atTime+r.delay.first) (s.trigger.atTime+s.delay.first)) ≤
      min (r.trigger.atTime+r.delay.last) (s.trigger.atTime+s.delay.last)

theorem sharesAfter_iff (r s : CueRule E C I) (start : Nat) :
    r.sharesAfter s start ↔ ∃ x : Timed Nat (Cue E C I),
      start ≤ x.atTime ∧ r.accepts x ∧ s.accepts x := by
  simp only [sharesAfter, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.contains_iff_mem,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨event,channel⟩,v,vr,vs⟩,bound⟩
    let t := max start (max (r.trigger.atTime+r.delay.first) (s.trigger.atTime+s.delay.first))
    refine ⟨⟨t,r.trigger.event,r.channel,v⟩,Nat.le_max_left _ _,?_,?_⟩ <;>
      simp [accepts,Interval.contains,vr,vs,event,channel,t] <;> omega
  · rintro ⟨x,after,left,right⟩
    simp [accepts,Interval.contains] at left right
    obtain ⟨⟨⟨⟨er,cr⟩,vr⟩,_⟩,_,_⟩ := left
    obtain ⟨⟨⟨⟨es,cs⟩,vs⟩,_⟩,_,_⟩ := right
    exact ⟨⟨⟨er.symm.trans es,cr.symm.trans cs⟩,x.event.asset,vr,vs⟩,by omega⟩

end Gamelib.CueRule

namespace Gamelib.CuePlan

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

variable (start through : Nat)

/-- A partial recording must already respect deadlines, bindings and upper counts.
Missing outputs can still be supplied later. -/
def allowed (trace : Timeline Nat (Cue E C I)) :=
  plan.rules.all (fun r => r.trigger.atTime + r.delay.last ≤ through &&
    r.variants.all (fun v => (plan.catalog.issue v r.channel).isNone) &&
    trace.countP r.accepts ≤ r.count.last) &&
    trace.all (fun c => c.atTime ≤ through && plan.rules.any (fun r => r.accepts c))

theorem allowed_iff (trace : Timeline Nat (Cue E C I)) :
    plan.allowed through trace ↔
      (∀ r ∈ plan.rules, r.trigger.atTime + r.delay.last ≤ through ∧
        (∀ v ∈ r.variants, plan.catalog.issue v r.channel = none) ∧
        trace.countP r.accepts ≤ r.count.last) ∧
      ∀ x ∈ trace, x.atTime ≤ through ∧ ∃ r ∈ plan.rules, r.accepts x := by
  simp [allowed,List.any_eq_true,and_assoc]

theorem allowed_of_accepts {xs ys : Timeline Nat (Cue E C I)} (sub : xs.Sublist ys)
    (pass : plan.accepts through ys) : plan.allowed through xs := by
  obtain ⟨rules,events⟩ := (plan.accepts_iff _ _).mp pass
  apply (plan.allowed_iff _ _).mpr
  refine ⟨?_,fun x hx => events x (sub.subset hx)⟩
  intro r hr
  obtain ⟨d,assets,sat⟩ := rules r hr
  exact ⟨d,assets,Nat.le_trans sub.countP_le ((r.satisfied_iff _).mp sat).2⟩

-- Keep unmet rules that cannot count the same future output. Later rules
-- are considered first, so a broad cap with no deficit never displaces a need.
private def pack (trace : Timeline Nat (Cue E C I)) : List (CueRule E C I) → List (CueRule E C I)
  | [] => []
  | r::rs =>
    let kept := pack trace rs
    if decide (trace.countP r.accepts < r.count.first) && !kept.any (fun s => r.sharesAfter s start) then r::kept else kept

private theorem pack_spec (trace : Timeline Nat (Cue E C I)) (rs : List (CueRule E C I)) :
    (pack start trace rs).Sublist rs ∧
    (pack start trace rs).Pairwise (fun r s => ¬r.sharesAfter s start) := by
  induction rs with
  | nil => simp [pack]
  | cons r rs ih =>
    rw [pack]
    split
    · rename_i kept
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at kept
      exact ⟨ih.1.cons_cons _, List.pairwise_cons.mpr ⟨fun s mem => by
        simpa using kept.2 s mem,ih.2⟩⟩
    · exact ⟨ih.1.cons _,ih.2⟩

private theorem disjoint_count (rs : List (CueRule E C I))
    (apart : rs.Pairwise fun r s => ¬r.sharesAfter s start)
    (extra : Timeline Nat (Cue E C I)) (times : ∀ x ∈ extra, start ≤ x.atTime) :
    (rs.map fun r => extra.countP r.accepts).sum ≤ extra.length := by
  induction rs generalizing extra with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    let rest := extra.filter fun x => !r.accepts x
    have same : (rs.map fun s => extra.countP s.accepts) =
        (rs.map fun s => rest.countP s.accepts) := by
      apply List.map_congr_left
      intro s mem
      unfold rest
      rw [List.countP_filter]
      apply List.countP_congr
      intro x hx
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨fun hit => ⟨hit,Bool.eq_false_iff.mpr fun both =>
        head s mem ((r.sharesAfter_iff s start).mpr ⟨x,times x hx,both,hit⟩)⟩,And.left⟩
    have partition : extra.countP r.accepts + rest.length = extra.length := by
      unfold rest
      clear times same rest
      induction extra with
      | nil => rfl
      | cons x xs ih =>
        cases h : r.accepts x <;> simp [h] <;> omega
    have bound := ih tail rest (fun x hx => times x (List.mem_filter.mp hx).1)
    rw [List.map_cons,List.sum_cons,same]
    omega

/-- A lower bound on the number of new outputs. Overlapping rules can make
the bound depend on declaration order. -/
def completionLowerBound (fixed : Timeline Nat (Cue E C I)) :=
  ((pack start fixed plan.rules).map fun r => r.count.first - fixed.countP r.accepts).sum

theorem completionLowerBound_le (fixed extra : Timeline Nat (Cue E C I))
    (pass : plan.accepts through (fixed ++ extra)) (times : ∀ x ∈ extra, start ≤ x.atTime) :
    plan.completionLowerBound start fixed ≤ extra.length := by
  obtain ⟨sub,apart⟩ := pack_spec start fixed plan.rules
  apply Nat.le_trans _ (disjoint_count start _ apart extra times)
  unfold completionLowerBound
  generalize pack start fixed plan.rules = rs at *
  clear apart
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have mem := sub.subset (List.mem_cons_self (a := r) (l := rs))
    have low := ((r.satisfied_iff _).mp (((plan.accepts_iff _ _).mp pass).1 r mem).2.2).1
    rw [List.countP_append] at low
    apply Nat.add_le_add _ (ih (((List.Sublist.refl rs).cons r).trans sub))
    exact Nat.sub_le_iff_le_add.mpr (Nat.le_trans low (Nat.le_of_eq (Nat.add_comm _ _)))

/-- Sum the rules’ unmet minimum counts. One addition can satisfy several rules. -/
def unmetCount (fixed : Timeline Nat (Cue E C I)) :=
  (plan.rules.map fun r => r.count.first - fixed.countP r.accepts).sum

/-- The search interval is ordered even when the plan has no valid completion. -/
theorem completionLowerBound_le_unmetCount (fixed : Timeline Nat (Cue E C I)) :
    plan.completionLowerBound start fixed ≤ plan.unmetCount fixed := by
  have sum_le {xs ys : List Nat} (sub : xs.Sublist ys) : xs.sum ≤ ys.sum := by
    induction sub with
    | slnil => exact Nat.le_refl _
    | cons _ _ ih => rw [List.sum_cons]; omega
    | cons_cons _ _ ih => rw [List.sum_cons,List.sum_cons]; omega
  exact sum_le ((pack_spec start fixed plan.rules).1.map
    (fun r => r.count.first - fixed.countP r.accepts))

end Gamelib.CuePlan
