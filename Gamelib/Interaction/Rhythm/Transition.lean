import Gamelib.Core.Foundation.Types
import Gamelib.Time.Transition.Grid
import Gamelib.Interaction.Rhythm.Tempo
import Gamelib.Time.Transition.Plan
import Gamelib.Core.Threshold.Witness

namespace Gamelib

namespace TransitionRule
variable (request cut : TransitionRule) (duration : Interval Nat)
variable (rule : TransitionRule) (g : BeatGrid) (m : TempoMap)

/-- Apply a tick rule at each grid index. A reset after tick t comes
after the last index due at or before t, including coincident beats. -/
def onGrid : TransitionRule := rule.onEvents (g.toEventGrid m)

/-- Earliest passing playback tick in the inclusive range. -/
def earliestOnGrid? (lo hi : Nat) : Option Nat :=
  rule.earliestOnEvents? (g.toEventGrid m) lo hi

theorem earliestOnGrid_spec (lo hi : Nat) :
    match rule.earliestOnGrid? g m lo hi with
    | none => ∀ t, lo ≤ t → t ≤ hi → g.Occurs m t → ¬ rule.test t
    | some t => lo ≤ t ∧ t ≤ hi ∧ g.Occurs m t ∧ rule.test t ∧
        ∀ u, lo ≤ u → u ≤ hi → g.Occurs m u → rule.test u → t ≤ u := by
  have spec := rule.earliestOnEvents_spec (g.toEventGrid m) lo hi
  unfold earliestOnGrid?
  cases h : rule.earliestOnEvents? (g.toEventGrid m) lo hi <;> rw [h] at spec <;> exact spec

/-- One request must meet the same musical cut for every preparation time.
The wait after completion may not exceed hold ticks. -/
def bufferedOnGrid? (lo hi hold : Nat) : Option Plan :=
  if h : duration.last ≤ duration.first + hold then
    let lead := Interval.mk duration.last (duration.first + hold) h
    ((all [cut,request.withLead lead]).earliestOnGrid? g m lo hi).bind fun t =>
      (request.requestFor? lead t).map fun r => ⟨r,t⟩
  else none

theorem bufferedOnGrid_spec (lo hi hold : Nat) :
    let valid := fun p : Plan => g.Occurs m p.cut ∧ request.Buffered cut duration [] lo hi hold p
    match request.bufferedOnGrid? cut duration g m lo hi hold with
    | none => ∀ p, ¬ valid p
    | some p => valid p ∧ ∀ q, valid q →
        p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request) := by
  simp only [bufferedOnGrid?,buffered_iff,List.not_mem_nil,false_implies,implies_true,true_and]
  by_cases h : duration.last ≤ duration.first + hold
  · rw [dite_eq_left h]
    let lead := Interval.mk duration.last (duration.first + hold) h
    let both := all [cut,request.withLead lead]
    have pass (t : Nat) : both.test t ↔ cut.test t ∧
        ∃ r, request.test r ∧ r + duration.last ≤ t ∧ t ≤ r + duration.first + hold := by
      unfold both
      rw [all_iff,List.forall_mem_cons,List.forall_mem_singleton,
        withLead_iff]
      simp [lead,Nat.add_assoc]
    have spec := both.earliestOnGrid_spec g m lo hi
    cases e : both.earliestOnGrid? g m lo hi with
    | none =>
      rw [e] at spec
      simp only [Option.bind_none]
      rintro p ⟨on,l,u,ok,req,early,late⟩
      exact spec p.cut l u on ((pass _).mpr ⟨ok,p.request,req,early,late⟩)
    | some t =>
      rw [e] at spec
      obtain ⟨l,u,on,ok,least⟩ := spec
      obtain ⟨cutOk,r,req,early,late⟩ := (pass t).mp ok
      have ready : (request.requestFor? lead t).isSome :=
        (request.withLead_iff lead t).mpr ⟨r,req,early,by simpa [lead,Nat.add_assoc] using late⟩
      obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp ready
      have best := request.requestFor_spec lead t
      rw [found] at best
      simp only [lead] at best
      unfold lead at found
      simp only [Option.bind_some,found,Option.map_some]
      refine ⟨⟨on,l,u,cutOk,best.1,best.2.1,by simpa [Nat.add_assoc] using best.2.2.1⟩,?_⟩
      rintro q ⟨grid,x,y,accept,test,low,high⟩
      refine ⟨least _ x y grid ((pass _).mpr ⟨accept,q.request,test,low,high⟩),?_⟩
      intro same
      change t = q.cut at same
      exact best.2.2.2 _ test (by omega) (by omega)
  · rw [dite_eq_right h]
    rintro p ⟨_,_,_,_,_,early,late⟩
    omega

/-- Minimize the maximum wait, then the cut tick, then the request tick. -/
def minimumHoldOnGrid? (lo hi : Nat) : Option (Nat × Plan) :=
  Threshold.findWith? (request.bufferedOnGrid? cut duration g m lo hi) hi

theorem minimumHoldOnGrid_spec (lo hi : Nat) :
    let valid := fun n (p : Plan) =>
      g.Occurs m p.cut ∧ request.Buffered cut duration [] lo hi n p
    match request.minimumHoldOnGrid? cut duration g m lo hi with
    | none => ∀ n p, ¬ valid n p
    | some (n,p) => valid n p ∧ ∀ k q, valid k q →
        n ≤ k ∧ (n = k → p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request)) :=
  request.minimumHoldFor_spec cut duration [] lo hi (fun p => g.Occurs m p.cut)
    (request.bufferedOnGrid? cut duration g m lo hi)
    (request.bufferedOnGrid_spec cut duration g m lo hi)

theorem minimumHoldOnGrid_exact (lo hi : Nat) {hold : Nat} {p : Plan}
    (hit : request.minimumHoldOnGrid? cut duration g m lo hi = some (hold,p)) :
    p.waitAfter duration.first = hold := by
  have spec := request.minimumHoldOnGrid_spec cut duration g m lo hi
  rw [hit] at spec
  obtain ⟨⟨on,valid⟩,least⟩ := spec
  apply Nat.le_antisymm (valid.waitAfter (elapsed := duration.first)
    ⟨Nat.le_refl _,duration.ordered⟩).2
  exact (least _ p ⟨on,valid.tighten⟩).1
end TransitionRule

end Gamelib
