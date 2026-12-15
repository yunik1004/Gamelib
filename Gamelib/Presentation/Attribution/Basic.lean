import Gamelib.Presentation.Attribution.Offsets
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

/-- Check all pairs of occurrences owned by the two rules, in either trace order. -/
def offsetCheck (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) : Matching.PairCheck :=
  let times := (trace.map Timed.atTime).toArray
  fun (a,i) (b,j) =>
    match times[i]?,times[j]? with
    | some ta,some tb => offsets.all fun o => o.allows a b ta tb
    | _,_ => false

inductive SyncResult (I : Type) where
  | issues (errors : List (CueIssue I))
  | invalidOffset (index : Nat)
  | impossible
  | assigned (owners : List Nat)
  deriving Repr, DecidableEq

/-- Find one exclusive assignment satisfying both the count limits and relative timings. -/
def synchronize (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    SyncResult I :=
  match plan.assignmentIssues through trace with
  | e :: es => .issues (e :: es)
  | [] =>
    match offsets.zipIdx.find? (fun (o,_) => !o.valid plan.rules.length) with
    | some (_,i) => .invalidOffset i
    | none =>
      match (plan.matching trace).solvePairs (offsetCheck trace offsets) with
      | some owners => .assigned owners
      | none => .impossible

def SyncSpec (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    SyncResult I → Prop
  | .issues errors => errors = plan.assignmentIssues through trace ∧ errors ≠ []
  | .invalidOffset i =>
    ∃ o, offsets[i]? = some o ∧ o.valid plan.rules.length = false
  | result =>
    plan.assignmentIssues through trace = [] ∧ (∀ o ∈ offsets, o.valid plan.rules.length) ∧
    match result with
    | .assigned owners => (plan.matching trace).acceptsPairs (offsetCheck trace offsets) owners
    | .impossible => ∀ owners, (plan.matching trace).acceptsPairs (offsetCheck trace offsets) owners = false
    | _ => False

theorem synchronize_spec (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    plan.SyncSpec through trace offsets (plan.synchronize through trace offsets) := by
  unfold synchronize
  split
  · exact ⟨by symm; assumption,by simp⟩
  rename_i clean
  split
  · rename_i o i hit
    exact ⟨o,List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit),
      by simpa using List.find?_some hit⟩
  rename_i good
  have valid : ∀ o ∈ offsets, o.valid plan.rules.length := by
    intro o mem
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
    have yes := List.find?_eq_none.mp good (o,i) (List.mem_zipIdx_iff_getElem?.mpr atIndex)
    simpa using yes
  have spec := (plan.matching trace).solvePairs_spec (offsetCheck trace offsets)
  cases h : (plan.matching trace).solvePairs (offsetCheck trace offsets) <;> rw [h] at spec <;>
    exact ⟨clean,valid,spec⟩

theorem synchronize_sound {through : Nat} {trace : Timeline Nat (Cue E C I)}
    {offsets : List Offset} {owners : List Nat}
    (hit : plan.synchronize through trace offsets = .assigned owners) :
    (plan.matching trace).accepts owners ∧
    ∀ (i j a b : Nat) (x y : Timed Nat (Cue E C I)), i < j → owners[i]? = some a → owners[j]? = some b →
      trace[i]? = some x → trace[j]? = some y →
      ∀ o ∈ offsets, o.allows a b x.atTime y.atTime := by
  have spec := plan.synchronize_spec through trace offsets
  rw [hit,SyncSpec] at spec
  have ok := Bool.and_eq_true_iff.mp spec.2.2
  refine ⟨ok.1,?_⟩
  intro i j a b x y lt hi hj tx ty
  have pairs := List.pairwise_iff_getElem.mp (of_decide_eq_true ok.2)
  have left : owners.zipIdx[i]? = some (a,i) := by simp [List.getElem?_zipIdx,hi]
  have right : owners.zipIdx[j]? = some (b,j) := by simp [List.getElem?_zipIdx,hj]
  obtain ⟨li,ei⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨lj,ej⟩ := List.getElem?_eq_some_iff.mp right
  have pair := pairs i j li lj lt
  rw [ei,ej] at pair
  simpa [offsetCheck,tx,ty] using pair

/-- Feasibility for a fixed recording, after validating the rule indices and recording. -/
def CanSync (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) : Prop :=
  ∃ owners, (plan.matching trace).acceptsPairs (offsetCheck trace offsets) owners

theorem canSync_sublist {trace : Timeline Nat (Cue E C I)} {xs ys : List Offset}
    (sub : ys.Sublist xs) (ok : plan.CanSync trace xs) : plan.CanSync trace ys := by
  obtain ⟨owners,ok⟩ := ok
  simp only [Matching.acceptsPairs,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨owners,Bool.and_eq_true_iff.mpr ⟨ok.1,decide_eq_true (ok.2.imp ?_)⟩⟩
  intro a b yes
  unfold offsetCheck at yes ⊢
  dsimp only at yes ⊢
  split at yes <;> simp_all only [List.all_eq_true,Bool.false_eq_true]
  exact fun o m => yes o (sub.subset m)

theorem canSync_nil (trace : Timeline Nat (Cue E C I)) :
    plan.CanSync trace [] ↔ ∃ owners, (plan.matching trace).accepts owners := by
  constructor
  · rintro ⟨owners,ok⟩
    exact ⟨owners,(Bool.and_eq_true_iff.mp ok).1⟩
  · rintro ⟨owners,ok⟩
    have len : owners.length = trace.length := by
      simpa [matching] using Matching.eligible_length
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    refine ⟨owners,Bool.and_eq_true_iff.mpr ⟨ok,decide_eq_true ?_⟩⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    have li : i < trace.length := by simpa [len] using hi
    have lj : j < trace.length := by simpa [len] using hj
    simp [offsetCheck,List.getElem_zipIdx,li,lj]

end Gamelib.CuePlan
