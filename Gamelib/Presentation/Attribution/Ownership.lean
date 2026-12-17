import Gamelib.Presentation.Attribution.Offsets
import Gamelib.Verification.Matching.Basic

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

/-- Check all pairs of occurrences owned by the two rules, in either trace order. -/
def offsetCheck (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) : Matching.PairCheck :=
  let times := (trace.map Timed.atTime).toArray
  fun (a,i) (b,j) =>
    match times[i]?,times[j]? with
    | some ta,some tb => offsets.all fun o => o.allows a b ta tb
    | _,_ => false

end Gamelib.CuePlan
