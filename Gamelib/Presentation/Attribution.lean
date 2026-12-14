import Gamelib.Presentation.Feedback
import Gamelib.Verification.Matching

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

/-- Each recording position lists the indices of rules that can own it. -/
def matching (trace : Timeline Nat (Cue E C I)) : Matching :=
  ⟨trace.map fun c => plan.rules.zipIdx.filterMap fun (r,i) =>
      if r.accepts c then some i else none,
    plan.rules.map CueRule.count⟩

theorem matching_valid (trace : Timeline Nat (Cue E C I)) : (plan.matching trace).valid := by
  simp only [Matching.valid,matching,List.all_eq_true,List.mem_map,List.length_map,
    decide_eq_true_eq]
  rintro row ⟨c,_,rfl⟩ i hi
  obtain ⟨⟨r,j⟩,entry,h⟩ := List.mem_filterMap.mp hi
  simp at h
  simpa [h.2] using (List.mem_zipIdx entry).2.1

/-- Keep all recording diagnostics except positive-cap counts, which depend on
attribution. A zero cap forbids a matching cue even if another rule accepts it. -/
def assignmentIssues (through : Nat) (trace : Timeline Nat (Cue E C I)) :=
  (plan.issues through trace).filter fun issue => match issue with
    | .count i _ => plan.rules[i]?.any (fun r => r.count.last == 0)
    | _ => true

/-- Assign each recorded occurrence to exactly one rule. The owner list follows
recording order. Shortages and overloads refer to indices in the original plan. -/
def assign (through : Nat) (trace : Timeline Nat (Cue E C I)) :
    Except (List (CueIssue I)) MatchResult :=
  match plan.assignmentIssues through trace with
  | [] => .ok (plan.matching trace).solve
  | issues => .error issues

private theorem checked {through : Nat} {trace : Timeline Nat (Cue E C I)} {result : MatchResult}
    (h : plan.assign through trace = .ok result) :
    plan.assignmentIssues through trace = [] ∧ (plan.matching trace).solve = result := by
  unfold assign at h
  split at h
  · cases h
    exact ⟨by assumption,rfl⟩
  · contradiction

theorem assign_sound {through : Nat} {trace : Timeline Nat (Cue E C I)} {owners : List Nat}
    (h : plan.assign through trace = .ok (.assigned owners)) :
    plan.assignmentIssues through trace = [] ∧
    owners.length = trace.length ∧
    (∀ (i : Nat) (c : Timed Nat (Cue E C I)), trace[i]? = some c →
      ∃ (j : Nat) (r : CueRule E C I), owners[i]? = some j ∧
      plan.rules[j]? = some r ∧ r.accepts c = true) ∧
    ∀ (j : Nat) (r : CueRule E C I), plan.rules[j]? = some r → r.count.contains (owners.count j) := by
  obtain ⟨clean,solved⟩ := plan.checked h
  have ok := (plan.matching trace).solve_sound solved
  have eligible := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨clean,?_,?_,?_⟩
  · simpa [matching] using Matching.eligible_length eligible
  · intro i c atCue
    have row := Matching.eligible_at eligible (i := i) (by
      simp only [matching,List.getElem?_map,atCue,Option.map_some]; rfl)
    obtain ⟨j,hj,owner⟩ := row
    obtain ⟨⟨r,k⟩,mem,accepted⟩ := List.mem_filterMap.mp hj
    simp at accepted
    exact ⟨j,r,owner,accepted.2 ▸ List.mem_zipIdx_iff_getElem?.mp mem,accepted.1⟩
  · intro j r hj
    apply (plan.matching trace).count_bounds ok (i := j)
    simp [matching,hj]

theorem assign_impossible {through : Nat} {trace : Timeline Nat (Cue E C I)} {bins : List Nat}
    (h : plan.assign through trace = .ok (.shortage bins) ∨
      plan.assign through trace = .ok (.overload bins)) (owners : List Nat) :
    (plan.matching trace).accepts owners = false :=
  (plan.matching trace).solve_impossible
    (h.imp (fun e => (plan.checked e).2) (fun e => (plan.checked e).2)) owners

end Gamelib.CuePlan
