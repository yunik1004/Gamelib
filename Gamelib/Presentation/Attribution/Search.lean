import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Attribution.Linked
import Gamelib.Presentation.Attribution.Labeled
import Gamelib.Verification.Assignment.Constraints
import Gamelib.Verification.Matching

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

private def ownersFor (rows : List (List (E × Nat))) : Matching :=
  ⟨rows.map (List.map Prod.snd),plan.rules.map CueRule.count⟩

omit [DecidableEq E] in
private theorem eligible_iff (rows : List (List (E × Nat))) (owners : List Nat) :
    Matching.eligible (rows.map (List.map Prod.snd)) owners ↔
    ∃ xs, Assignment.Picks rows xs ∧ xs.map Prod.snd = owners := by
  induction rows generalizing owners with
  | nil =>
    cases owners <;> simp [Matching.eligible]
    · trivial
    · rintro (_|⟨x,xs⟩) <;> simp [Assignment.Picks]
  | cons row rows ih =>
    cases owners with
    | nil => simp [Matching.eligible,Assignment.Picks]
    | cons o os =>
      simp only [List.map_cons,Matching.eligible,Bool.and_eq_true,List.contains_iff_mem,
        List.mem_map,ih]
      constructor
      · rintro ⟨⟨x,h,rfl⟩,xs,ok,rfl⟩
        exact ⟨x :: xs,⟨h,ok⟩,rfl⟩
      · rintro ⟨(_|⟨x,xs⟩),picks,eq⟩
        · contradiction
        · simp at eq
          exact ⟨⟨x,picks.1,eq.1⟩,xs,picks.2,eq.2⟩

private def resolve (m : Matching) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) :=
  if offsets.isEmpty then m.solveCounts? else m.solvePairs (causeLink trace offsets)

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem resolve_eq (m : Matching) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) : resolve m trace offsets = m.solvePairs (causeLink trace offsets) := by
  cases offsets with
  | nil => exact m.solveCounts_eq
  | cons => rfl

private def feasible (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) (rows : List (List (E × Nat))) :=
  (resolve (plan.ownersFor rows) trace offsets).isSome

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem quotas_of_accepts (rows : List (List (E × Nat))) (xs : List (E × Nat))
    (accepted : (plan.ownersFor rows).accepts (xs.map Prod.snd)) :
    ∀ q ∈ plan.causeQuotas, q.accepts xs := by
  intro q hq
  obtain ⟨⟨r,i⟩,mem,rfl⟩ := List.mem_map.mp hq
  have pos : plan.rules[i]? = some r := List.mem_zipIdx_iff_getElem?.mp mem
  have bound := (plan.ownersFor rows).count_bounds accepted (i := i) (bound := r.count)
    (by simp [ownersFor,pos])
  simpa [Assignment.CountRule.accepts,List.count_eq_countP,List.countP_map,
    Function.comp_def] using bound

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem accepts_of_quotas (rows : List (List (E × Nat))) (valid : (plan.ownersFor rows).valid)
    (xs : List (E × Nat)) (picks : Assignment.Picks rows xs) (counts : ∀ q ∈ plan.causeQuotas, q.accepts xs) :
    (plan.ownersFor rows).accepts (xs.map Prod.snd) := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨valid,(eligible_iff rows _).mpr ⟨xs,picks,rfl⟩⟩,List.all_eq_true.mpr ?_⟩
  intro i hi
  have lt : i < plan.rules.length := by simpa [ownersFor] using hi
  have mem : (plan.rules[i],i) ∈ plan.rules.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
  have h := counts _ (List.mem_map_of_mem (f := fun (r,j) =>
    (⟨fun x => x.2 == j,r.count⟩ : Assignment.CountRule (E × Nat))) mem)
  simpa [Assignment.CountRule.accepts,Interval.contains,Matching.minimum,Matching.maximum,
    ownersFor,lt,List.count_eq_countP,List.countP_map,Function.comp_def] using h

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem feasible_iff (trace : Timeline Nat (Cue (Option E) C I)) (offsets : List Offset)
    (rows : List (List (E × Nat))) (valid : (plan.ownersFor rows).valid) :
    plan.feasible trace offsets rows ↔
    ∃ xs, Assignment.Picks rows xs ∧ (∀ q ∈ plan.causeQuotas, q.accepts xs) ∧
      (xs.map Prod.snd).zipIdx.Pairwise (fun a b => causeLink trace offsets a b) := by
  rw [feasible,resolve_eq,Matching.solvePairs_iff]
  constructor
  · rintro ⟨os,h⟩
    have accepted := (Bool.and_eq_true_iff.mp h).1
    have eligible := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
    obtain ⟨xs,picks,rfl⟩ := (eligible_iff rows os).mp eligible
    refine ⟨xs,picks,?_,of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩
    exact plan.quotas_of_accepts rows _ accepted
  · rintro ⟨xs,picks,counts,pairs⟩
    refine ⟨xs.map Prod.snd,Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true pairs⟩⟩
    exact plan.accepts_of_quotas rows valid xs picks counts

private theorem validChoices (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    (plan.ownersFor (trace.map (plan.causeChoices through))).valid := by
  simp only [ownersFor,Matching.valid,List.all_eq_true,List.mem_map,List.length_map,decide_eq_true_eq]
  rintro _ ⟨_,⟨c,_,rfl⟩,rfl⟩ j hj
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hj
  obtain ⟨cause,j⟩ := x
  obtain ⟨r,pos,_⟩ := plan.rule_of_mem_causeChoices mem
  exact (List.getElem?_eq_some_iff.mp pos).choose

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem validRestrict (rows : List (List (E × Nat))) (i : Nat) (p : E × Nat → Bool)
    (valid : (plan.ownersFor rows).valid) :
    (plan.ownersFor (rows.modify i (List.filter p))).valid := by
  simp [ownersFor,Matching.valid] at valid ⊢
  induction rows generalizing i with
  | nil => simp
  | cons row rest ih =>
    cases i <;> simp [List.modify_cons] at * <;> grind

private def restore (rows : List (List (E × Nat))) (owners : List Nat) :=
  (rows.zipWith Prod.mk owners).filterMap fun (row,j) => row.find? fun x => x.2 == j

omit [DecidableEq E] in
private theorem restore_ok (rows : List (List (E × Nat))) (owners : List Nat)
    (ok : Matching.eligible (rows.map (List.map Prod.snd)) owners) :
    Assignment.Picks rows (restore rows owners) ∧ (restore rows owners).map Prod.snd = owners := by
  induction rows generalizing owners with
  | nil => cases owners <;> simp_all [Matching.eligible,restore,Assignment.Picks]
  | cons row rows ih =>
    cases owners with
    | nil => contradiction
    | cons j js =>
      simp only [List.map_cons,Matching.eligible,Bool.and_eq_true,List.contains_iff_mem,
        List.mem_map] at ok
      obtain ⟨⟨x,mem,eq⟩,tail⟩ := ok
      obtain ⟨picks,ids⟩ := ih js tail
      cases hit : row.find? (fun p => p.2 == j) with
      | none =>
        have := List.find?_eq_none.mp hit x mem
        simp [eq] at this
      | some y =>
        have owner : y.2 = j := by simpa using List.find?_some hit
        simp only [restore,List.zipWith_cons_cons,List.filterMap_cons,hit,Assignment.Picks,
          List.map_cons] at picks ids ⊢
        exact ⟨⟨List.mem_of_find?_eq_some hit,picks⟩,by rw [owner,ids]⟩

private def witness (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) (rows : List (List (E × Nat))) :=
  (resolve (plan.ownersFor rows) trace offsets).map (restore rows)

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem witness_spec (trace : Timeline Nat (Cue (Option E) C I)) (offsets : List Offset)
    (rows : List (List (E × Nat))) (valid : (plan.ownersFor rows).valid) :
    match plan.witness trace offsets rows with
    | none => ∀ xs, Assignment.Picks rows xs → (∀ q ∈ plan.causeQuotas, q.accepts xs) →
        ¬ (xs.map Prod.snd).zipIdx.Pairwise (fun a b => causeLink trace offsets a b)
    | some xs => Assignment.Picks rows xs ∧ (∀ q ∈ plan.causeQuotas, q.accepts xs) ∧
        (xs.map Prod.snd).zipIdx.Pairwise (fun a b => causeLink trace offsets a b) := by
  unfold witness
  rw [resolve_eq]
  cases h : (plan.ownersFor rows).solvePairs (causeLink trace offsets) with
  | none =>
    intro xs picks quotas pairs
    have yes := (plan.feasible_iff trace offsets rows valid).mpr ⟨xs,picks,quotas,pairs⟩
    simp [feasible,resolve_eq,h] at yes
  | some os =>
    have spec := (plan.ownersFor rows).solvePairs_spec (causeLink trace offsets)
    rw [h] at spec
    have accepted := (Bool.and_eq_true_iff.mp spec).1
    have eligible := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
    obtain ⟨picks,ids⟩ := restore_ok rows os eligible
    refine ⟨picks,?_,?_⟩
    rw [← ids] at accepted
    exact plan.quotas_of_accepts rows _ accepted
    rw [ids]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp spec).2

def explainWith? (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) :=
  if plan.assignmentIssues through [] = [] ∧ offsets.all (Offset.valid plan.rules.length) then
    plan.witness trace offsets (trace.map (plan.causeChoices through))
  else none

theorem explainWith_spec (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) :
    match plan.explainWith? through trace offsets with
    | none => ∀ xs, ¬ plan.ExplainsWith through trace offsets xs
    | some xs => plan.ExplainsWith through trace offsets xs := by
  unfold explainWith?
  by_cases valid : plan.assignmentIssues through [] = [] ∧ offsets.all (Offset.valid plan.rules.length)
  · rw [ite_eq_left valid]
    have spec := plan.witness_spec trace offsets _ (plan.validChoices through trace)
    cases h : plan.witness trace offsets (trace.map (plan.causeChoices through)) <;>
      rw [h] at spec <;> simpa [ExplainsWith,Explains,valid.1,← List.all_eq_true,valid.2,and_assoc] using spec
  · rw [ite_eq_right valid]
    exact fun _ h => valid ⟨h.1.1,List.all_eq_true.mpr h.2.1⟩

theorem explainWith_iff (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) :
    (plan.explainWith? through trace offsets).isSome ↔
      ∃ xs, plan.ExplainsWith through trace offsets xs := by
  have spec := plan.explainWith_spec through trace offsets
  cases h : plan.explainWith? through trace offsets <;> rw [h] at spec
  · exact ⟨by simp,fun ⟨xs,ok⟩ => (spec xs ok).elim⟩
  · exact iff_of_true rfl ⟨_,spec⟩

/-- Return one complete assignment in output order, if one exists. -/
def explain? (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :=
  plan.explainWith? through trace []

theorem explain_spec (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    match plan.explain? through trace with
    | none => ∀ xs, ¬ plan.Explains through trace xs
    | some xs => plan.Explains through trace xs := by
  simpa only [explain?,explainsWith_nil] using plan.explainWith_spec through trace []

/-- Classify cause sequences under signed offsets between rule starts. -/
def classifyCausesWith (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) : Assignment.Multiplicity (E × Nat) :=
  match plan.explainWith? through trace offsets with
  | none => .impossible
  | some xs =>
    let rows := trace.map (plan.causeChoices through)
    Assignment.Multiplicity.fromFirst Prod.fst xs fun i p =>
      plan.witness trace offsets (rows.modify i (List.filter p))

theorem classifyCausesWith_spec (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) :
    Assignment.Multiplicity.Spec Prod.fst (plan.ExplainsWith through trace offsets)
      (plan.classifyCausesWith through trace offsets) := by
  have spec := plan.explainWith_spec through trace offsets
  unfold classifyCausesWith
  cases h : plan.explainWith? through trace offsets <;> rw [h] at spec
  · exact spec
  · rename_i xs
    have first : plan.ExplainsWith through trace offsets xs := spec
    apply Assignment.Multiplicity.fromFirst_spec _ _ _ _ first
    · intro ys fit
      exact fit.1.2.1.length_eq.trans first.1.2.1.length_eq.symm
    intro i hi p
    let rows := trace.map (plan.causeChoices through)
    have lt : i < rows.length := first.1.2.1.length_eq ▸ hi
    have check := plan.witness_spec trace offsets _
      (plan.validRestrict rows i p (plan.validChoices through trace))
    cases result : plan.witness trace offsets (rows.modify i (List.filter p)) <;>
      rw [result] at check
    · intro ys fit y atY pass
      exact check ys ((Assignment.picks_modify p rows ys i lt).mpr ⟨fit.1.2.1,y,atY,pass⟩)
        fit.1.2.2 fit.2.2
    · rename_i ys
      obtain ⟨picks,counts,pairs⟩ := check
      obtain ⟨orig,hit⟩ := (Assignment.picks_modify p rows ys i lt).mp picks
      exact ⟨⟨⟨first.1.1,orig,counts⟩,first.2.1,pairs⟩,hit⟩

/-- Classify the cause sequence, ignoring differences in rule ownership. -/
def classifyCauses (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :=
  plan.classifyCausesWith through trace []

theorem classifyCauses_spec (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    Assignment.Multiplicity.Spec Prod.fst (plan.Explains through trace)
      (plan.classifyCauses through trace) := by
  simpa only [classifyCauses,explainsWith_nil] using plan.classifyCausesWith_spec through trace []

private def supportedAt (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) (rows : List (List (E × Nat)))
    (i : Nat) (row : List (E × Nat)) :=
  (row.map Prod.fst).eraseDups.filter fun e =>
    plan.feasible trace offsets (rows.modify i (List.filter fun x => x.1 == e))

omit [DecidableEq C] [DecidableEq I] in
private theorem supportedAt_iff (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) (rows : List (List (E × Nat)))
    (i : Nat) (hi : i < rows.length)
    (valid : (plan.ownersFor rows).valid) (e : E) :
    e ∈ plan.supportedAt trace offsets rows i rows[i] ↔
      ∃ xs, Assignment.Picks rows xs ∧ (∀ q ∈ plan.causeQuotas, q.accepts xs) ∧
        (xs.map Prod.snd).zipIdx.Pairwise (fun a b => causeLink trace offsets a b) ∧
        (xs.map Prod.fst)[i]? = some e := by
  simp only [supportedAt,List.mem_filter,List.mem_eraseDups,List.mem_map,
    plan.feasible_iff trace offsets _ (plan.validRestrict rows i _ valid),Assignment.picks_modify _ _ _ i hi,
    List.getElem?_map,Option.map_eq_some_iff,beq_iff_eq]
  constructor
  · rintro ⟨_,xs,⟨picks,h⟩,counts,pairs⟩
    exact ⟨xs,picks,counts,pairs,h⟩
  · rintro ⟨xs,picks,counts,pairs,x,atX,rfl⟩
    obtain ⟨row,atRow,mem⟩ := picks.at_index atX
    rw [List.getElem?_eq_getElem hi] at atRow
    cases atRow
    exact ⟨⟨x,mem,rfl⟩,xs,⟨picks,x,atX,rfl⟩,counts,pairs⟩

/-- All causes that occur in a complete explanation at each output position.
Choices for different positions need not be jointly feasible. -/
def causeSupportWith (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) :
    Option (List (List E)) :=
  let rows := trace.map (plan.causeChoices through)
  if plan.assignmentIssues through [] = [] ∧ offsets.all (Offset.valid plan.rules.length) ∧
      plan.feasible trace offsets rows then
    some (rows.zipIdx.map fun (row,i) => plan.supportedAt trace offsets rows i row)
  else none

theorem causeSupportWith_spec (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) :
    match plan.causeSupportWith through trace offsets with
    | none => ∀ xs, ¬ plan.ExplainsWith through trace offsets xs
    | some rows =>
      (∃ xs, plan.ExplainsWith through trace offsets xs) ∧ rows.length = trace.length ∧
      ∀ i (hi : i < rows.length) e, e ∈ rows[i] ↔
        ∃ xs, plan.ExplainsWith through trace offsets xs ∧ (xs.map Prod.fst)[i]? = some e := by
  let rows := trace.map (plan.causeChoices through)
  have valid := plan.validChoices through trace
  have possible : (plan.assignmentIssues through [] = [] ∧ offsets.all (Offset.valid plan.rules.length) ∧
      plan.feasible trace offsets rows) ↔
      ∃ xs, plan.ExplainsWith through trace offsets xs := by
    rw [plan.feasible_iff trace offsets _ valid]
    simp only [ExplainsWith,Explains,List.all_eq_true]
    grind
  unfold causeSupportWith
  dsimp only
  by_cases good : plan.assignmentIssues through [] = [] ∧ offsets.all (Offset.valid plan.rules.length) ∧
      plan.feasible trace offsets rows
  · rw [ite_eq_left good]
    refine ⟨possible.mp good,by simp,?_⟩
    intro i hi e
    have lt : i < rows.length := by simpa [rows] using hi
    rw [List.getElem_map,List.getElem_zipIdx]
    simpa only [ExplainsWith,Explains,good.1,← List.all_eq_true,good.2.1,true_and,Nat.zero_add,rows,and_assoc] using
      plan.supportedAt_iff trace offsets rows i lt valid e
  · rw [ite_eq_right good]
    exact fun xs ok => good (possible.mpr ⟨xs,ok⟩)

/-- All causes that occur in a complete explanation at each output position.
Choices for different positions need not be jointly feasible. -/
def causeSupport (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    Option (List (List E)) :=
  plan.causeSupportWith through trace []

theorem causeSupport_spec (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    match plan.causeSupport through trace with
    | none => ∀ xs, ¬ plan.Explains through trace xs
    | some rows =>
      (∃ xs, plan.Explains through trace xs) ∧ rows.length = trace.length ∧
      ∀ i (hi : i < rows.length) e, e ∈ rows[i] ↔
        ∃ xs, plan.Explains through trace xs ∧ (xs.map Prod.fst)[i]? = some e := by
  simpa only [causeSupport,explainsWith_nil] using plan.causeSupportWith_spec through trace []

section Cost
variable (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) (cost : List Nat → Nat)
    (mono : ∀ pre rest, cost pre ≤ cost (pre ++ rest))

/-- Minimize a monotone cost on the sequence of owner rule indices.
Prefixes give lower bounds for pruning the search. -/
def cheapestExplanation? : Option (Nat × List (E × Nat)) :=
  if plan.assignmentIssues through [] = [] ∧ offsets.all (Offset.valid plan.rules.length) then
    let rows := trace.map (plan.causeChoices through)
    ((plan.ownersFor rows).minimizePairsWith (causeLink trace offsets) cost cost mono).map
      fun (owners,n) => (n,restore rows owners)
  else none

theorem cheapestExplanation_spec :
    match plan.cheapestExplanation? through trace offsets cost mono with
    | none => ∀ xs, ¬ plan.ExplainsWith through trace offsets xs
    | some (n,xs) => plan.ExplainsWith through trace offsets xs ∧
      n = cost (xs.map Prod.snd) ∧
      ∀ ys, plan.ExplainsWith through trace offsets ys → n ≤ cost (ys.map Prod.snd) := by
  let rows := trace.map (plan.causeChoices through)
  let link := causeLink trace offsets
  have fits (ys) (ok : plan.ExplainsWith through trace offsets ys) :
      (plan.ownersFor rows).acceptsPairs link (ys.map Prod.snd) :=
    Bool.and_eq_true_iff.mpr ⟨plan.accepts_of_quotas _ (plan.validChoices through trace)
      ys ok.1.2.1 ok.1.2.2,decide_eq_true ok.2.2⟩
  unfold cheapestExplanation?
  by_cases h : plan.assignmentIssues through [] = [] ∧ offsets.all (Offset.valid plan.rules.length)
  · rw [ite_eq_left h]
    have spec := (plan.ownersFor rows).minimizePairsWith_spec link cost cost mono
    dsimp only
    cases result : (plan.ownersFor rows).minimizePairsWith link cost cost mono with
    | none =>
      rw [result] at spec
      exact fun xs ok => spec _ (fits xs ok)
    | some pair =>
      obtain ⟨os,n⟩ := pair
      rw [result] at spec
      obtain ⟨ok,rfl,best⟩ := spec
      obtain ⟨accept,pairs⟩ := Bool.and_eq_true_iff.mp ok
      have eligible := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accept).1).2
      obtain ⟨picks,ids⟩ := restore_ok rows os eligible
      refine ⟨⟨⟨h.1,picks,?_⟩,List.all_eq_true.mp h.2,?_⟩,?_,fun ys yes => best _ (fits ys yes)⟩
      · rw [← ids] at accept
        exact plan.quotas_of_accepts rows _ accept
      · rw [ids]
        exact of_decide_eq_true pairs
      · rw [ids]
  · rw [ite_eq_right h]
    exact fun _ ok => h ⟨ok.1.1,List.all_eq_true.mpr ok.2.1⟩

end Cost

private theorem known_matching (through : Nat) (trace : Timeline Nat (Cue E C I))
    (clean : ∀ c ∈ trace, plan.Admissible through c) :
    plan.ownersFor ((trace.map knownCause).map (plan.causeChoices through)) = plan.matching trace := by
  unfold ownersFor matching
  congr 1
  simp only [List.map_map,Function.comp_def]
  exact List.map_congr_left fun c mem => (plan.causeChoices_known through c).2 (clean c mem)

private theorem known_admissible (through : Nat) (trace : Timeline Nat (Cue E C I))
    {xs} (ok : plan.Explains through (trace.map knownCause) xs) :
    ∀ c ∈ trace, plan.Admissible through c := by
  intro c mem
  apply (plan.causeChoices_known through c).1
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
  have hi : i < xs.length := by
    rw [ok.2.1.length_eq,List.length_map,List.length_map]
    exact (List.getElem?_eq_some_iff.mp h).choose
  obtain ⟨row,atRow,member⟩ := ok.2.1.at_index (List.getElem?_eq_getElem hi)
  simp [h] at atRow
  subst row
  exact List.ne_nil_of_mem member

private theorem known_sync_iff (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) (clean : ∀ c ∈ trace, plan.Admissible through c) :
    (∃ xs, plan.ExplainsWith through (trace.map knownCause) offsets xs) ↔
      plan.assignmentIssues through [] = [] ∧ (∀ o ∈ offsets, o.valid plan.rules.length) ∧
      plan.CanSync trace offsets := by
  have fit := plan.feasible_iff (trace.map knownCause) offsets _
    (plan.validChoices through (trace.map knownCause))
  rw [feasible,resolve_eq,plan.known_matching through trace clean,Matching.solvePairs_iff] at fit
  have same : (∃ os, (plan.matching trace).acceptsPairs (causeLink (trace.map knownCause) offsets) os) ↔
      plan.CanSync trace offsets := by
    cases offsets with
    | nil => simp [canSync_nil,Matching.acceptsPairs,causeLink,List.pairwise_iff_getElem]
    | cons o rest => simp [CanSync,causeLink,offsetCheck,List.map_map,Function.comp_def,knownCause]
  rw [same] at fit
  rw [fit]
  constructor
  · rintro ⟨xs,⟨a,b,c⟩,d,e⟩
    exact ⟨a,d,xs,b,c,e⟩
  · rintro ⟨a,d,xs,b,c,e⟩
    exact ⟨xs,⟨a,b,c⟩,d,e⟩

/-- With all cause IDs present, inference and labeled synchronization agree on
feasibility, even when several rules can own the same output. -/
theorem explainWith_known_iff (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) :
    (plan.explainWith? through (trace.map knownCause) offsets).isSome ↔
      ∃ os, plan.synchronize through trace offsets = .assigned os := by
  rw [plan.explainWith_iff,plan.synchronize_iff,plan.assignmentIssues_iff]
  by_cases clean : ∀ c ∈ trace, plan.Admissible through c
  · rw [plan.known_sync_iff through trace offsets clean]
    exact ⟨fun h => ⟨⟨h.1,clean⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  · refine iff_of_false ?_ (fun h => clean h.1.2)
    rintro ⟨xs,ok⟩
    exact clean (plan.known_admissible through trace ok.1)

end Gamelib.CuePlan
