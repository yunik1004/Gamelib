import Gamelib.Core.Threshold
import Gamelib.Verification.Assignment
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

/-- Inclusive bounds on target time minus source time, in the trace's time unit. -/
structure Offset where
  source : Nat
  target : Nat
  lag : Interval Int

def Offset.valid (size : Nat) (o : Offset) : Bool :=
  o.source < size && o.target < size && o.source != o.target

def Offset.allows (o : Offset) (a b : Nat) (ta tb : Nat) : Bool :=
  if a == o.source && b == o.target then decide (o.lag.contains ((tb : Int) - ta))
  else if b == o.source && a == o.target then decide (o.lag.contains ((ta : Int) - tb))
  else true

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

private def testOffsets (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (indices : List Nat) :=
  ((plan.matching trace).solvePairs
    (offsetCheck trace (indices.filterMap (offsets[·]?)))).isSome

private theorem testOffsets_iff (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (indices : List Nat) :
    plan.testOffsets trace offsets indices ↔
      plan.CanSync trace (indices.filterMap (offsets[·]?)) := by
  exact (plan.matching trace).solvePairs_iff _

private theorem allOffsets (offsets : List Offset) :
    (List.range offsets.length).filterMap (offsets[·]?) = offsets := by
  induction offsets with
  | nil => rfl
  | cons o os ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,
      List.getElem?_cons_zero,List.filterMap_map,Function.comp_def,List.getElem?_cons_succ,ih]

inductive SyncDiagnosis (I : Type) where
  | issues (errors : List (CueIssue I))
  | invalidOffset (index : Nat)
  | assigned (owners : List Nat)
  | shortage (rules : List Nat)
  | overload (rules : List Nat)
  | unassignable
  | conflict (offsetIndices : List Nat)
  deriving Repr, DecidableEq

/-- Explain failed synchronization without relaxing cue counts or removing any recording. -/
def explainSync (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    SyncDiagnosis I :=
  match plan.synchronize through trace offsets with
  | .issues errors => .issues errors
  | .invalidOffset i => .invalidOffset i
  | .assigned owners => .assigned owners
  | .impossible =>
    match (plan.matching trace).solve with
    | .shortage rules => .shortage rules
    | .overload rules => .overload rules
    | _ =>
      let core := Assignment.isolate (plan.testOffsets trace offsets) (List.range offsets.length)
      if core.isEmpty then .unassignable else .conflict core

def ExplanationSpec (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)
    (result : SyncDiagnosis I) : Prop :=
  let verdict := plan.synchronize through trace offsets
  let m := plan.matching trace
  match result with
  | .issues errors => verdict = .issues errors
  | .invalidOffset i => verdict = .invalidOffset i
  | .assigned owners => verdict = .assigned owners
  | .shortage rules => verdict = .impossible ∧ m.shortage rules
  | .overload rules => verdict = .impossible ∧ m.overload rules
  | .unassignable => verdict = .impossible ∧ ¬ ∃ owners, m.accepts owners
  | .conflict core =>
    let works := fun indices : List Nat => plan.CanSync trace (indices.filterMap (offsets[·]?))
    verdict = .impossible ∧ core.Sublist (List.range offsets.length) ∧ core ≠ [] ∧
      ¬ works core ∧ ∀ ys, ys.Sublist core → ys.length < core.length → works ys

theorem explainSync_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) :
    plan.ExplanationSpec through trace offsets (plan.explainSync through trace offsets) := by
  unfold explainSync
  cases hit : plan.synchronize through trace offsets with
  | issues | invalidOffset | assigned => exact hit
  | impossible =>
    have spec := plan.synchronize_spec through trace offsets
    rw [hit,SyncSpec] at spec
    have bad : ¬ plan.CanSync trace offsets := fun ⟨xs,ok⟩ => by simp [spec.2.2] at ok
    have cap := (plan.matching trace).solve_spec
    dsimp only
    split
    · rename_i rules eq
      rw [eq,Matching.ResultSpec] at cap
      exact ⟨hit,cap⟩
    · rename_i rules eq
      rw [eq,Matching.ResultSpec] at cap
      exact ⟨hit,cap⟩
    · have minimal := Assignment.isolate_spec _ _ (plan.testOffsets_iff trace offsets)
        (fun sub ok => plan.canSync_sublist (sub.filterMap _) ok) (List.range offsets.length)
        (by simpa only [allOffsets] using bad)
      dsimp only at minimal ⊢
      generalize eq : Assignment.isolate _ (List.range offsets.length) = core at minimal ⊢
      obtain ⟨sub,fail,smaller⟩ := minimal
      split
      · rename_i empty
        have nil : core = [] := by simpa using empty
        rw [nil,List.filterMap_nil,canSync_nil] at fail
        exact ⟨hit,fail⟩
      · exact ⟨hit,sub,by simpa using ‹¬ core.isEmpty = true›,fail,smaller⟩

/-- Allow the target to arrive earlier or later relative to the source. -/
def Offset.extend (early late : Nat) (o : Offset) : Offset :=
  { o with lag := ⟨o.lag.first - early,o.lag.last + late,by have := o.lag.ordered; omega⟩ }

/-- Expand both endpoints by the same number of ticks. -/
def Offset.widen (ticks : Nat) (o : Offset) : Offset := o.extend ticks ticks

private theorem Offset.allows_mono (o : Offset) {e l e' l' : Nat} (he : e ≤ e') (hl : l ≤ l')
    (a b ta tb : Nat) (h : (o.extend e l).allows a b ta tb) :
    (o.extend e' l').allows a b ta tb := by
  by_cases f : (a == o.source && b == o.target) <;>
    by_cases g : (b == o.source && a == o.target) <;>
    simp only [allows,extend,Interval.contains,f,g,↓reduceIte] at h ⊢ <;>
    first | rfl | (apply decide_eq_true; have := of_decide_eq_true h; omega)

private theorem canSync_extend {R : Type} {trace : Timeline Nat (Cue E C I)} {items : List R}
    (base : R → Offset) (e l e' l' : R → Nat)
    (ok : plan.CanSync trace (items.map fun r => (base r).extend (e r) (l r)))
    (le : ∀ r ∈ items, e r ≤ e' r ∧ l r ≤ l' r) :
    plan.CanSync trace (items.map fun r => (base r).extend (e' r) (l' r)) := by
  obtain ⟨owners,ok⟩ := ok
  simp only [Matching.acceptsPairs,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨owners,Bool.and_eq_true_iff.mpr ⟨ok.1,decide_eq_true (ok.2.imp ?_)⟩⟩
  intro a b yes
  unfold offsetCheck at yes ⊢
  dsimp only at yes ⊢
  split at yes <;> simp_all only [List.all_eq_true,List.mem_map,Bool.false_eq_true]
  rintro _ ⟨o,m,rfl⟩
  exact (base o).allows_mono (le o m).1 (le o m).2 _ _ _ _ (yes _ ⟨o,m,rfl⟩)

theorem canSync_widen {trace : Timeline Nat (Cue E C I)} {offsets : List Offset}
    {n k : Nat} (ok : plan.CanSync trace (offsets.map (Offset.widen n))) (le : n ≤ k) :
    plan.CanSync trace (offsets.map (Offset.widen k)) :=
  plan.canSync_extend (items := offsets) id (fun _ => n) (fun _ => n)
    (fun _ => k) (fun _ => k) ok (fun _ _ => ⟨le,le⟩)

private def largest (values : List Nat) := values.max?.getD 0

private theorem le_largest {x : Nat} {values : List Nat} (mem : x ∈ values) :
    x ≤ largest values := by
  unfold largest
  cases eq : values.max? with
  | none => rw [List.max?_eq_none_iff.mp eq] at mem; contradiction
  | some v => exact (List.max?_eq_some_iff.mp eq).2 _ mem

private def radius (o : Offset) := max o.lag.first.natAbs o.lag.last.natAbs

private def ceiling (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :=
  largest (trace.map Timed.atTime) + largest (offsets.map radius)

private theorem ceiling_suffices {trace : Timeline Nat (Cue E C I)} (offsets : List Offset)
    (ok : plan.CanSync trace []) :
    plan.CanSync trace (offsets.map (Offset.widen (ceiling trace offsets))) := by
  obtain ⟨owners,accepted⟩ := (plan.canSync_nil trace).mp ok
  have len : owners.length = trace.length := by
    simpa [matching] using Matching.eligible_length
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  refine ⟨owners,Bool.and_eq_true_iff.mpr ⟨accepted,decide_eq_true ?_⟩⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj _
  have li : i < trace.length := by simpa [len] using hi
  have lj : j < trace.length := by simpa [len] using hj
  have ti := le_largest (List.mem_map_of_mem (f := Timed.atTime) (List.getElem_mem li))
  have tj := le_largest (List.mem_map_of_mem (f := Timed.atTime) (List.getElem_mem lj))
  simp [offsetCheck,List.getElem_zipIdx,li,lj]
  intro o m
  have bound := le_largest (List.mem_map_of_mem (f := radius) m)
  change max o.lag.first.natAbs o.lag.last.natAbs ≤ largest (offsets.map radius) at bound
  by_cases f : (owners[i] == o.source && owners[j] == o.target) <;>
    by_cases g : (owners[j] == o.source && owners[i] == o.target) <;>
    simp only [Offset.allows,Offset.widen,Offset.extend,Interval.contains,ceiling,f,g,↓reduceIte] <;>
    first | rfl | (apply decide_eq_true; omega)

private def findSlack (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) (expand : Nat → List Offset) (limit : Nat) : Option Nat :=
  if (plan.assignmentIssues through trace).isEmpty && offsets.all (Offset.valid plan.rules.length) then
    let m := plan.matching trace
    Threshold.find? (fun n => (m.solvePairs (offsetCheck trace (expand n))).isSome) limit
  else none

private theorem findSlack_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) (expand : Nat → List Offset) (limit : Nat)
    (mono : ∀ {n k}, plan.CanSync trace (expand n) → n ≤ k → plan.CanSync trace (expand k)) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ o ∈ offsets, o.valid plan.rules.length
    match plan.findSlack through trace offsets expand limit with
    | none => ¬ (valid ∧ plan.CanSync trace (expand limit))
    | some n => valid ∧ ∀ k, plan.CanSync trace (expand k) ↔ n ≤ k := by
  unfold findSlack
  by_cases ok : ((plan.assignmentIssues through trace).isEmpty &&
      offsets.all (Offset.valid plan.rules.length)) = true
  · rw [ite_eq_left ok]
    simp only [Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at ok
    let test := fun n => ((plan.matching trace).solvePairs (offsetCheck trace (expand n))).isSome
    have check (n : Nat) : test n ↔ plan.CanSync trace (expand n) :=
      (plan.matching trace).solvePairs_iff _
    have spec := Threshold.find_spec test _ check mono limit
    dsimp only
    cases h : Threshold.find? test limit <;> rw [h] at spec
    · exact fun v => spec _ (Nat.le_refl _) v.2
    · exact ⟨ok,fun k => ⟨spec.2.2 k,fun le => mono spec.1 le⟩⟩
  · rw [ite_eq_right ok]
    simp only [Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at ok
    exact fun v => ok v.1

/-- The least uniform allowance on relative timings. Absolute response windows,
recording checks and owner counts stay fixed. -/
def minimumSlack (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    Option Nat :=
  plan.findSlack through trace offsets (fun n => offsets.map (Offset.widen n)) (ceiling trace offsets)

theorem minimumSlack_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ o ∈ offsets, o.valid plan.rules.length
    match plan.minimumSlack through trace offsets with
    | none => ¬ (valid ∧ plan.CanSync trace [])
    | some n => valid ∧ ∀ k, plan.CanSync trace (offsets.map (Offset.widen k)) ↔ n ≤ k := by
  have spec := plan.findSlack_spec through trace offsets (fun n => offsets.map (Offset.widen n))
    (ceiling trace offsets) (fun ok le => plan.canSync_widen ok le)
  unfold minimumSlack
  cases h : plan.findSlack through trace offsets _ _ <;> rw [h] at spec
  · exact fun v => spec ⟨v.1,plan.ceiling_suffices offsets v.2⟩
  · exact spec

/-- A separate limit on each endpoint. An omitted limit fixes that endpoint. -/
structure OffsetBudget where
  offset : Offset
  early : Nat := 0
  late : Nat := 0

def OffsetBudget.apply (n : Nat) (b : OffsetBudget) :=
  b.offset.extend (min n b.early) (min n b.late)

def OffsetBudget.full (b : OffsetBudget) := b.offset.extend b.early b.late

private def maxBudget (bs : List OffsetBudget) := largest (bs.map fun b => max b.early b.late)

private theorem apply_maxBudget (bs : List OffsetBudget) :
    bs.map (OffsetBudget.apply (maxBudget bs)) = bs.map OffsetBudget.full := by
  apply List.map_congr_left
  intro b m
  have top : max b.early b.late ≤ maxBudget bs :=
    le_largest (List.mem_map_of_mem (f := fun b => max b.early b.late) m)
  simp only [OffsetBudget.apply,OffsetBudget.full,Nat.min_eq_right (show b.early ≤ maxBudget bs by omega),
    Nat.min_eq_right (show b.late ≤ maxBudget bs by omega)]

/-- Minimize the largest endpoint change while respecting every early and late limit. -/
def minimumSlackWithin (through : Nat) (trace : Timeline Nat (Cue E C I)) (bs : List OffsetBudget) :=
  plan.findSlack through trace (bs.map OffsetBudget.offset) (fun n => bs.map (OffsetBudget.apply n))
    (maxBudget bs)

theorem minimumSlackWithin_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ b ∈ bs, b.offset.valid plan.rules.length
    match plan.minimumSlackWithin through trace bs with
    | none => ¬ (valid ∧ plan.CanSync trace (bs.map OffsetBudget.full))
    | some n => valid ∧ ∀ k, plan.CanSync trace (bs.map (OffsetBudget.apply k)) ↔ n ≤ k := by
  have spec := plan.findSlack_spec through trace (bs.map OffsetBudget.offset)
    (fun n => bs.map (OffsetBudget.apply n)) (maxBudget bs) (by
      intro n k ok le
      exact plan.canSync_extend (items := bs) OffsetBudget.offset
        (fun b => min n b.early) (fun b => min n b.late)
        (fun b => min k b.early) (fun b => min k b.late) ok (by intros; constructor <;> omega))
  simpa [minimumSlackWithin,apply_maxBudget] using spec

/-- No other legal choice of endpoint changes can have a smaller maximum. -/
theorem minimumSlackWithin_le {through : Nat} {trace : Timeline Nat (Cue E C I)}
    {bs : List OffsetBudget} {n : Nat} (hit : plan.minimumSlackWithin through trace bs = some n)
    (early late : OffsetBudget → Nat) (k : Nat)
    (limits : ∀ b ∈ bs, early b ≤ b.early ∧ late b ≤ b.late ∧ early b ≤ k ∧ late b ≤ k)
    (works : plan.CanSync trace (bs.map fun b => b.offset.extend (early b) (late b))) : n ≤ k := by
  have spec := plan.minimumSlackWithin_spec through trace bs
  rw [hit] at spec
  apply (spec.2 k).mp
  exact plan.canSync_extend (items := bs) OffsetBudget.offset early late
    (fun b => min k b.early) (fun b => min k b.late) works (by
      intro b m
      have := limits b m
      constructor <;> omega)

end Gamelib.CuePlan
