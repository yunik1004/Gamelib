import Gamelib.Presentation.Assembly.Index
import Gamelib.Presentation.Assembly.Validation
import Gamelib.Core.Grouping.Distinct
import Std.Data.ExtHashSet

/-! Check graph structure using hash tables and reuse the results across content edits. -/

namespace Gamelib
namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (a : Assembly I S D)

section IndexedIssues

private def counts {K : Type} [DecidableEq K] [Hashable K] (xs : List K) : Std.HashMap K Nat :=
  xs.foldr (fun k table => table.insert k (table[k]?.getD 0 + 1)) ∅

private theorem counts_eq {K : Type} [DecidableEq K] [Hashable K] (xs : List K) (k : K) :
    (counts xs)[k]?.getD 0 = xs.count k := by
  induction xs with
  | nil => simp [counts]
  | cons x xs ih =>
    unfold counts at ih ⊢
    rw [List.foldr_cons,Std.HashMap.getElem?_insert,List.count_cons]
    by_cases h : x = k <;> simp [h,ih]

private def repeated {K : Type} [DecidableEq K] [Hashable K] (xs : List K) :=
  let table := counts xs
  (distinctFirst xs).filter fun k => table[k]?.getD 0 > 1

private theorem repeated_eq {K : Type} [DecidableEq K] [Hashable K] (xs : List K) :
    repeated xs = xs.eraseDups.filter (fun k => xs.count k > 1) := by
  simp only [repeated,distinctFirst_eq,counts_eq]

private theorem fold_map {X Y Z E : Type} (pack : X → Y)
    (f : X → Z → Except E X) (g : Y → Z → Except E Y)
    (eq : ∀ x z, g (pack x) z = (f x z).map pack) (xs : List Z) (x : X) :
    xs.foldlM g (pack x) = (xs.foldlM f x).map pack := by
  induction xs generalizing x with
  | nil => rfl
  | cons z zs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,eq]
    cases f x z with
    | error => rfl
    | ok y => exact ih y

variable [Hashable I]

private def packed (xs : List I) : Std.ExtHashSet I :=
  xs.foldr (fun i s => s.insert i) ∅

omit [DecidableEq S] in
private theorem packed_contains (xs : List I) (k : I) :
    (packed xs).contains k = xs.contains k := by
  induction xs with
  | nil => simp [packed]
  | cons x xs ih =>
    unfold packed at ih ⊢
    rw [List.foldr_cons,Std.ExtHashSet.contains_insert,ih,List.contains_cons]
    have eq : (x == k) = (k == x) := Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using (eq_comm (a := x) (b := k)))
    rw [eq]

private abbrev WalkState (K : Type) [DecidableEq K] [Hashable K] :=
  Std.ExtHashSet K × Std.ExtHashSet K

private def walkState (path seen : List I) : WalkState I := (packed path, packed seen)

omit [DecidableEq S] in
private theorem pop_path (path : List I) (id : I) (fresh : ¬ path.contains id) :
    (packed (id :: path)).erase id = packed path := by
  apply Std.ExtHashSet.ext_mem
  intro k
  have absent : id ∉ packed path := by
    simpa only [← Std.ExtHashSet.contains_iff_mem,packed_contains] using fresh
  change k ∈ ((packed path).insert id).erase id ↔ _
  simp
  grind

-- Thread both sets through the children so nested calls can update the active
-- path in place. Remove the parent before returning to its siblings.
private def Index.visit (idx : Index I S D) (path : List I)
    (id : I) : Nat → WalkState I → Except (List I) (WalkState I)
  | 0, _ => .error (path.reverse ++ [id])
  | fuel+1, (active,seen) => do
    if seen.contains id then return (active,seen)
    if active.contains id then
      let cycle := path.takeWhile (· != id)
      throw (id :: cycle.reverse ++ [id])
    let some p := idx.findPart id | return (active,seen)
    let (stack,done) ← p.children.foldlM
      (fun acc m => idx.visit (id::path) m.child fuel acc) (active.insert id,seen)
    return (stack.erase id,done.insert id)

private inductive Task (I : Type) where
  | enter (path : List I) (id : I) (fuel : Nat)
  | leave (id : I)

-- Count even the subtrees skipped by cycle and duplicate checks. This upper
-- bound is used only by the termination proof.
private def Index.cost (idx : Index I S D) (id : I) : Nat → Nat
  | 0 => 1
  | n+1 =>
    match idx.findPart id with
    | none => 1
    | some p => (p.children.map fun m => idx.cost m.child n).sum + 2

private def Index.weight (idx : Index I S D) : Task I → Nat
  | .enter _ i n => idx.cost i n
  | .leave _ => 1

private def Index.run (idx : Index I S D) (tasks : List (Task I)) (state : WalkState I) :
    Except (List I) (WalkState I) :=
  match tasks with
  | [] => .ok state
  | .leave id :: rest => idx.run rest (state.1.erase id,state.2.insert id)
  | .enter path id 0 :: _ => .error (path.reverse ++ [id])
  | .enter path id (n+1) :: rest =>
    if state.2.contains id then idx.run rest state
    else if state.1.contains id then
      .error (id :: (path.takeWhile (· != id)).reverse ++ [id])
    else
      match _h : idx.findPart id with
      | none => idx.run rest state
      | some p =>
        let children := p.children.map fun m => Task.enter (id::path) m.child n
        idx.run (children ++ .leave id :: rest) (state.1.insert id,state.2)
termination_by (tasks.map idx.weight).sum
decreasing_by
  · simp [Index.weight]
  · simp only [List.map_cons,List.sum_cons,Index.weight,Index.cost]
    cases idx.findPart id <;> simp <;> omega
  · simp [Index.weight,Index.cost,_h]
  · simp only [List.map_append,List.map_map,Function.comp_def,List.map_cons,
      List.sum_append,List.sum_cons,Index.weight,Index.cost,_h]
    omega

omit [DecidableEq S] in
private theorem Index.run_enter (idx : Index I S D) (n : Nat) (path : List I) (id : I)
    (rest : List (Task I)) (state : WalkState I) :
    idx.run (.enter path id n :: rest) state =
      (idx.visit path id n state).bind (idx.run rest) := by
  induction n generalizing path id rest state with
  | zero => rw [Index.run,Index.visit]; rfl
  | succ n ih =>
    obtain ⟨active,seen⟩ := state
    rw [Index.run,Index.visit]
    by_cases hs : seen.contains id <;> simp only [hs,↓reduceIte,Bool.false_eq_true]
    · rfl
    by_cases hp : active.contains id <;> simp only [hp,↓reduceIte,Bool.false_eq_true]
    · rfl
    cases h : idx.findPart id with
    | none => rfl
    | some p =>
      let f := fun acc (m : Mount S I) => idx.visit (id::path) m.child n acc
      let tasks := fun (xs : List (Mount S I)) => xs.map fun m => Task.enter (id::path) m.child n
      have batch (xs : List (Mount S I)) (st : WalkState I) :
          idx.run (tasks xs ++ .leave id :: rest) st =
            (xs.foldlM f st).bind (idx.run (.leave id :: rest)) := by
        induction xs generalizing st with
        | nil => rfl
        | cons x xs step =>
          simp only [tasks,f,List.map_cons,List.cons_append,ih,List.foldlM_cons]
          cases hx : idx.visit (id::path) x.child n st with
          | error => rfl
          | ok next => exact step next
      dsimp only [tasks,f] at batch
      simp only [batch]
      cases hx : p.children.foldlM (fun acc m => idx.visit (id::path) m.child n acc)
          (active.insert id,seen) with
      | error => rfl
      | ok pair =>
        obtain ⟨stack,done⟩ := pair
        change idx.run (.leave id :: rest) (stack,done) = _
        rw [Index.run]
        rfl

omit [DecidableEq S] in
private theorem Index.run_root (idx : Index I S D) (id : I) (fuel : Nat) (st : WalkState I) :
    idx.run [.enter [] id fuel] st = idx.visit [] id fuel st := by
  rw [Index.run_enter]
  cases idx.visit [] id fuel st with
  | error => rfl
  | ok result =>
    change idx.run [] result = .ok result
    rw [Index.run]

variable [Hashable S]

private theorem index_visit (fuel : Nat) (path : List I) (id : I) (seen : List I) :
    a.index.visit path id fuel (walkState path seen) =
      (Internal.visit a path id fuel seen).map (walkState path) := by
  induction fuel generalizing path id seen with
  | zero => rfl
  | succ n ih =>
    rw [Internal.visit,walkState,Index.visit,packed_contains,packed_contains,index_findPart]
    by_cases hs : seen.contains id <;> simp only [hs,↓reduceIte,Bool.false_eq_true]
    · rfl
    by_cases hp : path.contains id <;> simp only [hp,↓reduceIte,Bool.false_eq_true]
    · rfl
    cases a.findPart id with
    | none => rfl
    | some p =>
      let f := fun acc (m : Mount S I) => Internal.visit a (id::path) m.child n acc
      let g := fun acc (m : Mount S I) => a.index.visit (id::path) m.child n acc
      have h := fold_map (walkState (id::path)) f g (fun acc m => ih _ _ _) p.children seen
      change p.children.foldlM g ((packed path).insert id,packed seen) = _ at h
      dsimp only [f,g] at h
      simp only [h]
      cases hx : p.children.foldlM f seen with
      | error => rfl
      | ok done =>
        change Except.ok ((packed (id::path)).erase id,(packed done).insert id) = _
        rw [pop_path path id hp]
        rfl

private def indexedIssues (idx : Index I S D) (ids : List I) : List (AssetIssue I S) :=
  let duplicates := (repeated ids).map AssetIssue.duplicate
  let links := a.flatMap fun p =>
    let used := (repeated (p.children.map Mount.slot)).map (AssetIssue.occupied p.asset.id)
    used ++ p.children.filterMap fun m =>
      if (idx.findPart m.child).isSome then none else some (.missing p.asset.id m.slot m.child)
  let fuel := ids.length + 1
  match ids.foldlM (fun seen i => idx.run [.enter [] i fuel] seen) (∅,∅) with
  | .ok _ => duplicates ++ links
  | .error path => duplicates ++ links ++ [.cycle path]

private theorem indexedIssues_eq :
    a.indexedIssues a.index (a.map (·.asset.id)) = a.issues := by
  let ids := a.map (·.asset.id)
  let f := fun seen i => Internal.visit a [] i (ids.length+1) seen
  let g := fun seen i => a.index.visit [] i (ids.length+1) seen
  have walk : ids.foldlM g (∅,∅) = (ids.foldlM f []).map (walkState []) :=
    fold_map (walkState []) f g (fun seen i => a.index_visit _ [] i seen) ids []
  have found (i : I) : (a.findPart i).isSome = ids.contains i := by
    apply Bool.eq_iff_iff.mpr
    simp [findPart,ids,List.find?_isSome]
  simp only [indexedIssues,issues,repeated_eq,index_findPart,found,Index.run_root]
  rw [walk]
  cases ids.foldlM f [] <;> rfl

/-- Check duplicates, links and cycles with hash tables, retaining diagnostic order. -/
def issuesIndexed : List (AssetIssue I S) :=
  a.indexedIssues a.index (a.map (·.asset.id))

@[simp] theorem issuesIndexed_eq : a.issuesIndexed = a.issues := a.indexedIssues_eq

end IndexedIssues

end Assembly
end Gamelib

namespace Gamelib.Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)

/-- Reuse structural diagnostics and slot lookups across payload variants. -/
structure AuditPlan (I S D : Type) where
  private mk ::
  index : Index I S D
  errors : List (AssetIssue I S)
  /-- Source order, including repeated IDs in malformed input. -/
  ids : List I
  private build : (I → D → D) → Assembly I S D
  private build_eq : ∀ f, build f = (build (fun _ d => d)).mapContent f

/-- Produce the complete ordered part list in one traversal, including parts
unreachable from the audited paths. This performs no validation. -/
def AuditPlan.materialize (plan : AuditPlan I S D) : Assembly I S D :=
  plan.build (fun _ d => d)

def prepareAudit [Hashable I] [Hashable S] : AuditPlan I S D :=
  let idx := parts.index
  let ids := parts.map (·.asset.id)
  ⟨idx,parts.indexedIssues idx ids,ids,parts.mapContent,by simp⟩

@[simp] theorem prepareAudit_errors [Hashable I] [Hashable S] :
    parts.prepareAudit.errors = parts.issues := parts.indexedIssues_eq

def AuditPlan.mapContent (plan : AuditPlan I S D) (edit : I → D → D) : AuditPlan I S D :=
  ⟨plan.index.mapContent edit,plan.errors,plan.ids,
    fun next => plan.build (fun i d => next i (edit i d)), by
      intro next
      rw [plan.build_eq,plan.build_eq edit,mapContent_mapContent]⟩

@[simp] theorem prepareAudit_materialize [Hashable I] [Hashable S] :
    parts.prepareAudit.materialize = parts := by
  simp [prepareAudit,AuditPlan.materialize]

omit [DecidableEq I] [DecidableEq S] in
@[simp] theorem AuditPlan.materialize_mapContent (plan : AuditPlan I S D) (edit : I → D → D) :
    (plan.mapContent edit).materialize = plan.materialize.mapContent edit :=
  plan.build_eq edit

@[simp] theorem prepareAudit_mapContent [Hashable I] [Hashable S] (edit : I → D → D) :
    parts.prepareAudit.mapContent edit = (parts.mapContent edit).prepareAudit := by
  simp only [prepareAudit,AuditPlan.mapContent,index_mapContent,indexedIssues_eq,issues_mapContent]
  have ids : (parts.mapContent edit).map (·.asset.id) = parts.map (·.asset.id) := by
    simp only [mapContent,List.map_map,Function.comp_def]
  rw [ids]
  congr 1
  funext next
  exact (parts.mapContent_mapContent edit next).symm

end Gamelib.Assembly
