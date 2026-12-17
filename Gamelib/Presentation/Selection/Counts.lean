import Gamelib.Verification.Assignment.Isolation
import Gamelib.Presentation.Selection.Basic
import Gamelib.Verification.Assignment.Optimization.Feasibility

namespace Gamelib
namespace AssetPlan

variable {I S D R : Type} (plan : AssetPlan I S D) [DecidableEq I] [DecidableEq S]

/-- Build direct attachments in catalog order, backtracking when the completed
assembly fails the final test. Duplicate IDs or slots give none. -/
def assembleWhere (root : Asset I D) (slots : List S) (accept : Assembly I S D → Bool) :
    Option (Assembly I S D) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup then
    let p := plan.forRoot root
    (Assignment.solveWhere p.compatible (slots.map p.choices)
      (fun bs => accept (plan.joined root bs))).map (plan.joined root)
  else none

/-- Count selected bindings, including repeated uses of one asset in distinct
slots. Apply the optional final test only to complete assemblies. -/
def assembleCounted (root : Asset I D) (slots : List S)
    (rules : List (Assignment.CountRule (S × Asset I D)))
    (accept : Assembly I S D → Bool := fun _ => true) : Option (Assembly I S D) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup then
    let p := plan.forRoot root
    (Assignment.solveCounted p.compatible (slots.map p.choices) rules
      (fun bs => accept (plan.joined root bs))).map (plan.joined root)
  else none

theorem assembleCounted_spec (root : Asset I D) (slots : List S)
    (rules : List (Assignment.CountRule (S × Asset I D))) (accept : Assembly I S D → Bool) :
    match plan.assembleCounted root slots rules accept with
    | some parts =>
      parts.issues = [] ∧ parts.resolve root.id [] = some root ∧ accept parts ∧
      ∃ bs, (plan.forRoot root).Fits slots bs ∧ (∀ r ∈ rules, r.accepts bs) ∧
        parts = plan.joined root bs ∧
        ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2
    | none =>
      (plan.catalog.map Asset.id).Nodup → slots.Nodup →
        ∀ bs, (plan.forRoot root).Fits slots bs → (∀ r ∈ rules, r.accepts bs) →
          accept (plan.joined root bs) = false := by
  unfold assembleCounted
  by_cases valid : (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
  · rw [ite_eq_left valid]
    obtain ⟨ids,unique⟩ := valid
    let p := plan.forRoot root
    dsimp only
    rw [Assignment.solveCounted_eq]
    have spec := Assignment.solveWhere_spec p.compatible (slots.map p.choices)
      (fun bs => (rules.all fun r => r.accepts bs) && accept (plan.joined root bs))
    cases h : Assignment.solveWhere p.compatible (slots.map p.choices)
        (fun bs => (rules.all fun r => r.accepts bs) && accept (plan.joined root bs)) with
    | none =>
      rw [h] at spec
      intro _ _ bs fit counts
      have pass := List.all_eq_true.mpr counts
      simpa [pass] using spec bs ((p.fits_iff slots bs).mpr fit)
    | some bs =>
      rw [h] at spec
      have fit := (p.fits_iff slots bs).mp spec.1
      obtain ⟨counts,pass⟩ := Bool.and_eq_true_iff.mp spec.2
      exact ⟨plan.joined_valid ids unique fit,by simp [Assembly.resolve,Assembly.findPart,joined],
        pass,bs,fit,List.all_eq_true.mp counts,rfl,plan.joined_resolves ids unique fit⟩
  · rw [ite_eq_right valid]
    exact fun ids unique => (valid ⟨ids,unique⟩).elim

section Counts

inductive CountDiagnosis (I S D R : Type) where
  | duplicateIds
  | duplicateSlots
  | impossible
  | assembled (parts : Assembly I S D)
  | conflict (labels : List R)
  deriving Repr

variable (root : Asset I D) (slots : List S) (rule : R → Assignment.CountRule (S × Asset I D))

/-- Keep the slot list, root and final check fixed while removing redundant counts. -/
def diagnoseCounts (labels : List R) (accept : Assembly I S D → Bool := fun _ => true) :
    CountDiagnosis I S D R :=
  if (plan.catalog.map Asset.id).Nodup then
    if slots.Nodup then
      let attempt := fun rs => plan.assembleCounted root slots (rs.map rule) accept
      match attempt labels with
      | some parts => .assembled parts
      | none =>
        let core := Assignment.isolate (fun rs => (attempt rs).isSome) labels
        if core.isEmpty then .impossible else .conflict core
    else .duplicateSlots
  else .duplicateIds

def CountsFeasible (labels : List R) (accept : Assembly I S D → Bool) : Prop :=
  ∃ bs, (plan.forRoot root).Fits slots bs ∧ (∀ r ∈ labels, (rule r).accepts bs) ∧
    accept (plan.joined root bs)

theorem diagnoseCounts_spec (labels : List R) (accept : Assembly I S D → Bool) :
    let ids := (plan.catalog.map Asset.id).Nodup
    let valid := ids ∧ slots.Nodup
    let feasible := fun rs => plan.CountsFeasible root slots rule rs accept
    match plan.diagnoseCounts root slots rule labels accept with
    | .duplicateIds => ¬ ids
    | .duplicateSlots => ids ∧ ¬ slots.Nodup
    | .impossible => valid ∧ ¬ feasible []
    | .assembled parts =>
      valid ∧ parts.issues = [] ∧ parts.resolve root.id [] = some root ∧ accept parts ∧
      ∃ bs, (plan.forRoot root).Fits slots bs ∧ (∀ r ∈ labels, (rule r).accepts bs) ∧
        parts = plan.joined root bs ∧ ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2
    | .conflict core =>
      valid ∧ core.Sublist labels ∧ core ≠ [] ∧ ¬ feasible labels ∧ ¬ feasible core ∧
      ∀ rs, rs.Sublist core → rs.length < core.length → feasible rs := by
  unfold diagnoseCounts
  dsimp only
  by_cases ids : (plan.catalog.map Asset.id).Nodup
  case neg => rw [ite_eq_right ids]; exact ids
  rw [ite_eq_left ids]
  by_cases unique : slots.Nodup
  case neg => rw [ite_eq_right unique]; exact ⟨ids,unique⟩
  rw [ite_eq_left unique]
  let test := fun rs : List R => (plan.assembleCounted root slots (rs.map rule) accept).isSome
  let feasible := fun rs => plan.CountsFeasible root slots rule rs accept
  have check : ∀ rs, test rs ↔ feasible rs := by
    intro rs
    have spec := plan.assembleCounted_spec root slots (rs.map rule) accept
    unfold test
    cases h : plan.assembleCounted root slots (rs.map rule) accept <;> rw [h] at spec
    · refine iff_of_false (by simp) ?_
      rintro ⟨bs,fit,counts,ok⟩
      rw [spec ids unique bs fit (by simpa using counts)] at ok
      contradiction
    · obtain ⟨_,_,ok,bs,fit,counts,rfl,_⟩ := spec
      exact iff_of_true rfl ⟨bs,fit,by simpa using counts,ok⟩
  have spec := plan.assembleCounted_spec root slots (labels.map rule) accept
  cases h : plan.assembleCounted root slots (labels.map rule) accept <;> rw [h] at spec
  · have bad : ¬ feasible labels := fun ok => by
      have yes := (check _).mpr ok
      simp [test,h] at yes
    have down : ∀ {xs ys}, ys.Sublist xs → feasible xs → feasible ys := by
      rintro xs ys sub ⟨bs,fit,counts,ok⟩
      exact ⟨bs,fit,fun r mem => counts r (sub.subset mem),ok⟩
    obtain ⟨sub,no,smaller⟩ := Assignment.isolate_spec test feasible check down labels bad
    change ¬ feasible (Assignment.isolate test labels) at no
    cases eq : Assignment.isolate test labels with
    | nil =>
      rw [eq] at no
      exact ⟨⟨ids,unique⟩,no⟩
    | cons r rs =>
      rw [eq] at sub no smaller
      exact ⟨⟨ids,unique⟩,sub,List.cons_ne_nil _ _,bad,no,smaller⟩
  · exact ⟨⟨ids,unique⟩,by simpa using spec⟩

end Counts

theorem assembleWhere_spec (root : Asset I D) (slots : List S) (accept : Assembly I S D → Bool) :
    match plan.assembleWhere root slots accept with
    | some parts =>
      parts.issues = [] ∧ parts.resolve root.id [] = some root ∧ accept parts ∧
      ∃ bs, (plan.forRoot root).Fits slots bs ∧ parts = plan.joined root bs ∧
        ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2
    | none =>
      (plan.catalog.map Asset.id).Nodup → slots.Nodup →
        ∀ bs, (plan.forRoot root).Fits slots bs → accept (plan.joined root bs) = false := by
  have eq : plan.assembleCounted root slots [] accept = plan.assembleWhere root slots accept := by
    simp [assembleCounted,assembleWhere,Assignment.solveCounted_eq]
  have spec := plan.assembleCounted_spec root slots [] accept
  rw [eq] at spec
  cases h : plan.assembleWhere root slots accept <;> rw [h] at spec <;> simpa using spec

theorem assembleWhere_iff (root : Asset I D) (slots : List S) (accept : Assembly I S D → Bool) :
    (plan.assembleWhere root slots accept).isSome ↔
      (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧
        ∃ bs, (plan.forRoot root).Fits slots bs ∧ accept (plan.joined root bs) := by
  have spec := plan.assembleWhere_spec root slots accept
  cases h : plan.assembleWhere root slots accept <;> rw [h] at spec
  · constructor
    · intro bad; contradiction
    · rintro ⟨ids,unique,bs,fit,pass⟩
      rw [spec ids unique bs fit] at pass
      contradiction
  · obtain ⟨_,_,pass,bs,fit,rfl,_⟩ := spec
    unfold assembleWhere at h
    split at h
    · rename_i valid
      exact iff_of_true rfl ⟨valid.1,valid.2,bs,fit,pass⟩
    · contradiction

/-- Evidence for a rule across direct attachments. A uniform verdict always
includes a complete assembly. Mixed results carry the pass first. -/
inductive RuleAudit (I S D : Type) where
  | duplicateIds
  | duplicateSlots
  | infeasible
  | always (pass : Assembly I S D)
  | never (fail : Assembly I S D)
  | mixed (pass fail : Assembly I S D)
  deriving Repr

section Audit
variable (root : Asset I D) (slots : List S)
  (counts : List (Assignment.CountRule (S × Asset I D)))
  (test admit : Assembly I S D → Bool)

/-- Audit a rule without assuming it in the selection constraints. Search
for one admitted assembly, then for one with the opposite verdict. -/
def auditRule (test : Assembly I S D → Bool)
    (admit : Assembly I S D → Bool := fun _ => true) : RuleAudit I S D :=
  if (plan.catalog.map Asset.id).Nodup then
    if slots.Nodup then
      match plan.assembleCounted root slots counts admit with
      | none => .infeasible
      | some first =>
        let verdict := test first
        match plan.assembleCounted root slots counts (fun parts =>
            admit parts && test parts != verdict) with
        | some other => if verdict then .mixed first other else .mixed other first
        | none => if verdict then .always first else .never first
    else .duplicateSlots
  else .duplicateIds

/-- The domain of an audit, including slot relations, quotas and the
independent admission predicate. -/
def Admitted (parts : Assembly I S D) : Prop :=
  (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ admit parts ∧ ∃ bs, (plan.forRoot root).Fits slots bs ∧
    (∀ r ∈ counts, r.accepts bs) ∧ parts = plan.joined root bs

theorem admitted_valid
    {parts : Assembly I S D} (ok : plan.Admitted root slots counts admit parts) :
    parts.issues = [] ∧ parts.resolve root.id [] = some root ∧
    ∀ s ∈ slots, ∃ a, parts.resolve root.id [s] = some a ∧ a ∈ plan.catalog := by
  obtain ⟨ids,unique,_,bs,fit,_,rfl⟩ := ok
  refine ⟨plan.joined_valid ids unique fit,by simp [Assembly.resolve,Assembly.findPart,joined],?_⟩
  intro s mem
  rw [← fit.1] at mem
  obtain ⟨⟨slot,a⟩,ha,rfl⟩ := List.mem_map.mp mem
  exact ⟨a,plan.joined_resolves ids unique fit _ ha,(fit.2.1 _ ha).1⟩

/-- Universal results cover every admitted assembly. Infeasibility means
no assembly meets the assumptions, independently of the tested rule. -/
theorem auditRule_spec :
    let eligible := plan.Admitted root slots counts admit
    match plan.auditRule root slots counts test admit with
    | .duplicateIds => ¬(plan.catalog.map Asset.id).Nodup
    | .duplicateSlots => (plan.catalog.map Asset.id).Nodup ∧ ¬slots.Nodup
    | .infeasible => (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ ∀ p, ¬eligible p
    | .always p => eligible p ∧ ∀ q, eligible q → test q = true
    | .never p => eligible p ∧ ∀ q, eligible q → test q = false
    | .mixed p q => eligible p ∧ test p = true ∧ eligible q ∧ test q = false := by
  unfold auditRule
  by_cases ids : (plan.catalog.map Asset.id).Nodup
  · by_cases unique : slots.Nodup
    · simp only [ids,unique,↓reduceIte]
      have initial := plan.assembleCounted_spec root slots counts admit
      cases h : plan.assembleCounted root slots counts admit with
      | none =>
        rw [h] at initial
        refine ⟨trivial,trivial,?_⟩
        rintro p ⟨_,_,ok,bs,fit,quota,rfl⟩
        exact Bool.noConfusion (ok.symm.trans (initial ids unique bs fit quota))
      | some p =>
        rw [h] at initial
        obtain ⟨_,_,ok,bs,fit,quota,eq,_⟩ := initial
        have first : plan.Admitted root slots counts admit p := ⟨ids,unique,ok,bs,fit,quota,eq⟩
        let opposite := fun q => admit q && test q != test p
        have second := plan.assembleCounted_spec root slots counts opposite
        dsimp only
        cases other : plan.assembleCounted root slots counts opposite with
        | none =>
          rw [other] at second
          have same (q) (mem : plan.Admitted root slots counts admit q) : test q = test p := by
            obtain ⟨_,_,yes,ys,fy,cy,rfl⟩ := mem
            simpa [opposite,yes] using second ids unique ys fy cy
          cases verdict : test p <;> simp [first] <;> exact fun q mem => (same q mem).trans verdict
        | some q =>
          rw [other] at second
          obtain ⟨_,_,both,ys,fy,cy,eqy,_⟩ := second
          simp [opposite] at both
          have next : plan.Admitted root slots counts admit q := ⟨ids,unique,both.1,ys,fy,cy,eqy⟩
          cases verdict : test p <;> simp [first,next,verdict] <;> grind
    · simp [ids,unique]
  · simp [ids]

end Audit
end AssetPlan
end Gamelib
