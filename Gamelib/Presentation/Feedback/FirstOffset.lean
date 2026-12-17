import Gamelib.Core.IndexedSearch
import Gamelib.Presentation.Feedback.Alignment

/-! Find the first timing violation without enumerating every accepted pair. -/

namespace Gamelib

namespace CueRule
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (source target : CueRule E C I) (trace : Timeline Nat (Cue E C I)) (lag : Interval Int)

private def miss (t i : Nat) (b : Timed Nat (Cue E C I)) (j : Nat) : Option LagIssue :=
  let actual := (b.atTime : Int) - t
  if lag.contains actual then none else some ⟨i,j,actual⟩

/-- Find the first violating pair in recording order. Compare each accepted source
with the target bounds and scan targets only for the first failing source. -/
def firstLagIssue? : Option LagIssue :=
  let bounds := target.acceptedBounds? trace
  findSomeIndexed? source.accepts (fun a i =>
    if fitsLag lag a.atTime bounds then none
    else findSomeIndexed? target.accepts (miss lag a.atTime i) 0 trace) 0 trace

theorem firstLagIssue?_eq :
    source.firstLagIssue? target trace lag = (source.lagIssues target trace lag).head? := by
  simp only [firstLagIssue?,findSomeIndexed?_eq,lagIssues,List.head?_flatMap,List.head?_filterMap]
  apply congrArg (fun f => (trace.zipIdx.filter fun (x,_) => source.accepts x).findSome? f)
  funext ⟨a,i⟩
  dsimp only
  split
  · rename_i passes
    symm
    apply List.findSome?_eq_none_iff.mpr
    rintro ⟨b,j⟩ h
    obtain ⟨hb,ok⟩ := List.mem_filter.mp h
    have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hb)
    exact ite_eq_left ((target.fitsLag_iff trace lag _).mp passes b mem ok)
  · rfl

end CueRule

namespace CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)

/-- Stop at the first invalid offset or violating pair in offset order.
Use `issues` separately to check counts, deadlines and bindings. -/
def firstOffsetIssue? : Option OffsetIssue :=
  findSomeIndexed? (fun _ => true) (fun o i =>
    match plan.rulePair? o with
    | none => some (.invalid i)
    | some (a,b) => (a.firstLagIssue? b trace o.lag).map (.outside i)) 0 offsets

theorem firstOffsetIssue?_eq :
    plan.firstOffsetIssue? trace offsets = (plan.offsetIssues trace offsets).head? := by
  simp only [firstOffsetIssue?,findSomeIndexed?_eq,offsetIssues,List.head?_flatMap]
  rw [List.filter_eq_self.mpr (by simp)]
  apply congrArg (fun f => offsets.zipIdx.findSome? f)
  funext ⟨o,i⟩
  cases h : plan.rulePair? o <;> simp [reportOffset,h,CueRule.firstLagIssue?_eq]

end CuePlan
end Gamelib
