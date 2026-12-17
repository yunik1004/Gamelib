import Gamelib.Presentation.Revision.Patch

/-! Copy a single mounted branch and undo the copy without changing shared parts. -/

namespace Gamelib

/-- A local edit can fail on the source, the requested path or the resulting catalog. -/
inductive ForkIssue (I S R : Type) where
  | invalidSource (errors : List (AssetIssue I S))
  | unresolved (failure : PathFailure I S)
  | rejected (errors : List (MountIssue I S R))
  deriving Repr, DecidableEq

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S]
  (parts : Assembly I S D) (edit : D → D)

private def redirect (links : List (Mount S I)) (slot : S) (next : I) :=
  links.map fun m => if m.slot = slot then {m with child := next} else m

private def copyBranch (root fresh : I) :
    List (S × I) → Except (PathFailure I S) (Assembly I S D)
  | [] =>
    match parts.findPart root with
    | none => .error (.missingPart root)
    | some p => .ok [{p with asset := p.asset.variant fresh edit}]
  | (slot,next) :: rest => do
    let some p := parts.findPart root | throw (.missingPart root)
    let some child := parts.child root slot | throw (.missingSlot root slot)
    let copies ← copyBranch child next rest
    return ⟨{p.asset with id := fresh},redirect p.children slot next⟩ :: copies

variable (test : R → Asset I D → Bool) (root fresh : I) (route : List (S × I))
  (specs : List (MountSpec I S R))

/-- Append a new root and a copy of each part along the route. Each pair names
a slot and the new child ID. Edit only the final copy and share all side branches. -/
def forkAt (accept : R → Asset I D → Bool) (source newRoot : I) (steps : List (S × I))
    (change : D → D) (checks : List (MountSpec I S R)) :
    Except (ForkIssue I S R) (Assembly I S D) :=
  match parts.issues with
  | e :: es => .error (.invalidSource (e :: es))
  | [] =>
    match parts.copyBranch change source newRoot steps with
    | .error failure => .error (.unresolved failure)
    | .ok branch =>
      let result : Assembly I S D := parts ++ branch
      match result.audit accept checks with
      | e :: es => .error (.rejected (e :: es))
      | [] => .ok result

-- Accumulate the copied ancestors in reverse so deep paths need no return stack.
private def Index.copyRev (idx : Index I S D) (change : D → D)
    (source newRoot : I) (acc : Assembly I S D) :
    List (S × I) → Except (PathFailure I S) (Assembly I S D)
  | [] =>
    match idx.findPart source with
    | none => .error (.missingPart source)
    | some p => .ok ({p with asset := p.asset.variant newRoot change} :: acc).reverse
  | (slot,next) :: rest =>
    match idx.findPart source with
    | none => .error (.missingPart source)
    | some p =>
      match idx.child source slot with
      | none => .error (.missingSlot source slot)
      | some child =>
        let copy := Part.mk {p.asset with id := newRoot} (redirect p.children slot next)
        idx.copyRev change child next (copy :: acc) rest

private theorem index_copyRev [Hashable I] [Hashable S] (acc : Assembly I S D) :
    parts.index.copyRev edit root fresh acc route =
      (parts.copyBranch edit root fresh route).map (fun branch => acc.reverse ++ branch) := by
  induction route generalizing root fresh acc with
  | nil =>
    rw [Index.copyRev,copyBranch,index_findPart]
    cases parts.findPart root <;> simp [Except.map,List.reverse_cons]
  | cons pair tail ih =>
    obtain ⟨slot,next⟩ := pair
    rw [Index.copyRev,copyBranch,index_findPart]
    cases parts.findPart root with
    | none => rfl
    | some p =>
      simp only [index_child]
      cases parts.child root slot with
      | none => rfl
      | some child =>
        simp only [ih]
        cases parts.copyBranch edit child next tail <;>
          simp [Except.map,bind,Except.bind,pure,Except.pure,List.reverse_cons]

/-- Copy one placement using the source index. The combined catalog gets a
fresh index only after the complete route resolves. -/
def AuditPlan.forkAt [Hashable I] [Hashable S] (plan : AuditPlan I S D)
    (accept : R → Asset I D → Bool) (source newRoot : I) (steps : List (S × I))
    (change : D → D) (checks : List (MountSpec I S R)) :
    Except (ForkIssue I S R) (AuditPlan I S D) :=
  match plan.errors with
  | e :: es => .error (.invalidSource (e :: es))
  | [] =>
    match plan.index.copyRev change source newRoot [] steps with
    | .error failure => .error (.unresolved failure)
    | .ok branch =>
      let result := Assembly.prepareAudit (plan.materialize ++ branch)
      match result.audit accept checks with
      | e :: es => .error (.rejected (e :: es))
      | [] => .ok result

@[simp] theorem prepareAudit_forkAt [Hashable I] [Hashable S] :
    parts.prepareAudit.forkAt test root fresh route edit specs =
      (parts.forkAt test root fresh route edit specs).map (fun a => a.prepareAudit) := by
  unfold AuditPlan.forkAt forkAt
  rw [prepareAudit_errors,show parts.prepareAudit.index = parts.index from rfl,index_copyRev]
  cases parts.issues with
  | cons => rfl
  | nil =>
    cases parts.copyBranch edit root fresh route with
    | error => rfl
    | ok branch =>
      simp only [Except.map,List.reverse_nil,List.nil_append,prepareAudit_materialize,
        prepareAudit_audit]
      split <;> rfl

private theorem fork_result {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out) :
    ∃ branch, parts.copyBranch edit root fresh route = .ok branch ∧
      out = parts ++ branch ∧ out.audit test specs = [] ∧ parts.issues = [] := by
  unfold forkAt at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  dsimp only at ok
  split at ok
  · contradiction
  cases ok
  exact ⟨_,by assumption,rfl,by assumption,by assumption⟩

private theorem follow (i : I) (s : S) (tail : List S) :
    parts.resolve i (s :: tail) = (parts.child i s).bind (fun j => parts.resolve j tail) := by
  simp [resolve,List.foldlM_cons,Option.bind_assoc]

/-- A valid catalog contains the target of every resolved child link. -/
theorem findPart_of_child (valid : parts.issues = []) {parent childId : I} {slot : S}
    (link : parts.child parent slot = some childId) : ∃ p, parts.findPart childId = some p := by
  unfold child at link
  cases hp : parts.findPart parent with
  | none => simp [hp] at link
  | some p =>
    cases hm : p.children.find? (fun l => l.slot == slot) with
    | none => simp [hp,hm] at link
    | some m =>
      simp [hp,hm] at link
      subst childId
      have mem := List.mem_of_find?_eq_some hp
      have mount := List.mem_of_find?_eq_some hm
      have found : m.child ∈ parts.map (·.asset.id) := by
        apply Classical.byContradiction
        intro miss
        unfold issues at valid
        dsimp only at valid
        split at valid <;> simp only [List.append_eq_nil_iff,List.flatMap_eq_nil_iff] at valid
        · have noMissing := (valid.2 p mem).2
          have absent := List.filterMap_eq_nil_iff.mp noMissing m mount
          simp [miss] at absent
        · simp at valid
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp found
      exact ⟨q,eq ▸ parts.findPart_of_mem (parts.ids_nodup valid) q hq⟩

/-- Appending parts cannot add a path below an existing valid root, even
when a query ends at a missing slot. -/
theorem resolve_append_parts (valid : parts.issues = []) (extra : Assembly I S D)
    {i : I} {p : Part I S D} (found : parts.findPart i = some p) (path : List S) :
    Assembly.resolve (parts ++ extra) i path = parts.resolve i path := by
  induction path generalizing i p with
  | nil =>
    unfold findPart at found
    simp [resolve,findPart,List.find?_append,found]
  | cons s tail ih =>
    have same : Assembly.child (parts ++ extra) i s = parts.child i s := by
      unfold findPart at found
      simp [child,findPart,List.find?_append,found]
    rw [follow,follow,same]
    cases h : parts.child i s with
    | none => rfl
    | some j =>
      obtain ⟨q,hq⟩ := parts.findPart_of_child valid h
      exact ih hq

omit [DecidableEq I] in
private theorem redirected (links : List (Mount S I)) (slot : S) (next : I)
    (m : Mount S I) (hit : links.find? (fun l => l.slot == slot) = some m) :
    (redirect links slot next).find? (fun l => l.slot == slot) = some {m with child := next} := by
  unfold redirect
  rw [List.find?_map]
  have eq : (fun l : Mount S I =>
      (if l.slot = slot then {l with child := next} else l).slot == slot) =
      (fun l => l.slot == slot) := by
    funext l
    split <;> rfl
  have same : m.slot = slot := by simpa using List.find?_some hit
  simp only [Function.comp_def,eq,hit,Option.map_some,same,↓reduceIte]

omit [DecidableEq I] in
private theorem otherSlot (links : List (Mount S I)) (slot nextSlot : S) (next : I)
    (ne : nextSlot ≠ slot) :
    (redirect links slot next).find? (fun l => l.slot == nextSlot) =
      links.find? (fun l => l.slot == nextSlot) := by
  induction links with
  | nil => rfl
  | cons m ms ih =>
    simp only [redirect,List.map_cons,List.find?_cons] at ih ⊢
    by_cases h : m.slot = slot
    · simp [h,show (slot == nextSlot) = false by simp [Ne.symm ne],ih]
    · simp [h,ih]

private theorem copy_cons {slot : S} {next : I} {branch : Assembly I S D}
    (built : parts.copyBranch edit root fresh ((slot,next) :: route) = .ok branch) :
    ∃ p c rest, parts.findPart root = some p ∧ parts.child root slot = some c ∧
      parts.copyBranch edit c next route = .ok rest ∧
      branch = ⟨{p.asset with id := fresh},redirect p.children slot next⟩ :: rest := by
  rw [copyBranch] at built
  cases hp : parts.findPart root with
  | none => simp [hp,throw] at built
  | some p =>
    cases hc : parts.child root slot with
    | none => simp [hp,hc,throw] at built
    | some c =>
      cases hs : parts.copyBranch edit c next route with
      | error => simp [hp,hc,hs,bind,Except.bind] at built
      | ok rest =>
        simp [hp,hc,hs,bind,Except.bind,pure,Except.pure] at built
        exact ⟨p,c,rest,rfl,rfl,hs,built.symm⟩

private theorem copy_result {branch out : Assembly I S D}
    (built : parts.copyBranch edit root fresh route = .ok branch)
    (inside : branch ⊆ out) (valid : out.issues = [])
    (shared : ∀ i s j, parts.child i s = some j → ∀ path, out.resolve j path = parts.resolve j path) :
    (∃ a, parts.resolve root (route.map Prod.fst) = some a ∧
      out.resolve fresh (route.map Prod.fst) =
        some (a.variant (route.foldl (fun _ step => step.2) fresh) edit)) ∧
    ∀ path, ¬ path <+: route.map Prod.fst → out.resolve fresh path = parts.resolve root path := by
  have side (i j : I) (s : S) (xs : List S) (same : out.child j s = parts.child i s) :
      out.resolve j (s :: xs) = parts.resolve i (s :: xs) := by
    rw [follow,follow,same]
    cases h : parts.child i s with
    | none => rfl
    | some k => exact shared i s k h xs
  have lookup := out.findPart_of_mem (out.ids_nodup valid)
  induction route generalizing root fresh branch with
  | nil =>
    rw [copyBranch] at built
    cases h : parts.findPart root <;> simp [h] at built
    subst branch
    rename_i p
    have got := lookup _ (inside (List.mem_cons_self ..))
    simp only [Asset.variant] at got
    refine ⟨⟨p.asset,?_,?_⟩,?_⟩
    · simp [resolve,h]
    · simp [resolve,got,Asset.variant]
    · intro path outside
      cases path with
      | nil => simp at outside
      | cons s xs => exact side root fresh s xs (by simp [child,got,h])
  | cons step tail ih =>
    obtain ⟨slot,next⟩ := step
    obtain ⟨p,c,rest,hp,hc,hs,rfl⟩ := parts.copy_cons edit root fresh tail built
    obtain ⟨⟨a,old,new⟩,others⟩ := ih c next hs (fun _ mem => inside (List.mem_cons_of_mem _ mem))
    have got := lookup _ (inside (List.mem_cons_self ..))
    dsimp only at got
    have link : out.child fresh slot = some next := by
      unfold child at hc ⊢
      rw [hp] at hc
      rw [got]
      cases hm : p.children.find? (fun l => l.slot == slot) with
      | none => simp [hm] at hc
      | some m => simp [redirected p.children slot next m hm]
    refine ⟨⟨a,by simp [follow,hc,old],by simp [follow,link,new]⟩,?_⟩
    intro path outside
    cases path with
    | nil => simp at outside
    | cons s xs =>
      by_cases eq : s = slot
      · subst s
        have shorter : ¬ xs <+: tail.map Prod.fst := by
          rintro ⟨suffix,h⟩
          exact outside ⟨suffix,by simp [h]⟩
        simp [follow,link,hc,others xs shorter]
      · exact side root fresh s xs (by simp [child,hp,got,otherSlot _ _ _ next eq])

private theorem fork_paths {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out) :
    (∃ a, parts.resolve root (route.map Prod.fst) = some a ∧
      out.resolve fresh (route.map Prod.fst) =
        some (a.variant (route.foldl (fun _ step => step.2) fresh) edit)) ∧
    ∀ path, ¬ path <+: route.map Prod.fst → out.resolve fresh path = parts.resolve root path := by
  obtain ⟨branch,built,rfl,passed,valid⟩ := parts.fork_result edit test root fresh route specs ok
  apply parts.copy_result edit root fresh route built (by intro x h; simp [h])
    ((audit_iff _ _ _).mp passed).1
  intro i s j link path
  obtain ⟨_,found⟩ := parts.findPart_of_child valid link
  exact parts.resolve_append_parts valid branch found path

/-- Paths outside the copied chain keep their exact lookup result, including
missing slots and descendants below the edited endpoint. -/
theorem forkAt_shared {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out)
    (path : List S) (outside : ¬ path <+: route.map Prod.fst) :
    out.resolve fresh path = parts.resolve root path :=
  (parts.fork_paths edit test root fresh route specs ok).2 path outside

/-- The edited endpoint retains its intent. The complete result passes every
supplied check, including checks on the original root. -/
theorem forkAt_sound {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out) :
    out.audit test specs = [] ∧
      ∃ a, parts.resolve root (route.map Prod.fst) = some a ∧
        out.resolve fresh (route.map Prod.fst) =
          some (a.variant (route.foldl (fun _ step => step.2) fresh) edit) := by
  have paths := parts.fork_paths edit test root fresh route specs ok
  obtain ⟨_,_,_,passed,_⟩ := parts.fork_result edit test root fresh route specs ok
  exact ⟨passed,paths.1⟩

private theorem copy_ids {branch : Assembly I S D}
    (built : parts.copyBranch edit root fresh route = .ok branch) :
    branch.map (·.asset.id) = fresh :: route.map Prod.snd := by
  induction route generalizing root fresh branch with
  | nil =>
    rw [copyBranch] at built
    cases h : parts.findPart root <;> simp [h] at built
    subst branch
    rfl
  | cons step tail ih =>
    obtain ⟨slot,next⟩ := step
    obtain ⟨p,c,rest,hp,hc,hs,rfl⟩ := parts.copy_cons edit root fresh tail built
    simp [ih c next hs]

/-- A fork adds exactly one part for the new root and one per slot, in route order. -/
theorem forkAt_ids {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out) :
    out.map (·.asset.id) = parts.map (·.asset.id) ++ fresh :: route.map Prod.snd := by
  obtain ⟨_,built,rfl,_⟩ := parts.fork_result edit test root fresh route specs ok
  rw [List.map_append,parts.copy_ids edit root fresh route built]

/-- Every previously resolved placement still yields the identical asset. -/
theorem forkAt_preserves {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out)
    {i : I} {path : List S} {a : Asset I D} (hit : parts.resolve i path = some a) :
    out.resolve i path = some a := by
  obtain ⟨branch,_,rfl,_,valid⟩ := parts.fork_result edit test root fresh route specs ok
  cases h : parts.findPart i with
  | some p => exact (parts.resolve_append_parts valid branch h path).trans hit
  | none =>
    cases path with
    | nil => simp [resolve,h] at hit
    | cons => simp [follow,child,h] at hit

/-- A successful fork leaves every original part intact. Keeping the source
IDs in order restores the entire original catalog without comparing payloads. -/
theorem forkAt_undo {out : Assembly I S D}
    (ok : parts.forkAt test root fresh route edit specs = .ok out)
    (original : List (MountSpec I S R)) (passes : parts.audit test original = []) :
    out.applyPatch test (parts.map fun p => .keep p.asset.id) original = .ok parts := by
  obtain ⟨branch,_,rfl,checked,_⟩ := parts.fork_result edit test root fresh route specs ok
  have valid := ((audit_iff _ _ _).mp checked).1
  exact applyPatch_keep _ test parts original valid (by intro x h; simp [h]) passes

/-- Undo the fork on its immediate result using only the saved source IDs. -/
theorem AuditPlan.forkAt_undo [Hashable I] [Hashable S] {preview : AuditPlan I S D}
    (ok : parts.prepareAudit.forkAt test root fresh route edit specs = .ok preview)
    (original : List (MountSpec I S R)) (passes : parts.prepareAudit.audit test original = []) :
    preview.previewPatch test (parts.prepareAudit.ids.map PartEdit.keep) original =
      .ok parts.prepareAudit := by
  rw [prepareAudit_forkAt] at ok
  rw [prepareAudit_audit] at passes
  cases h : parts.forkAt test root fresh route edit specs with
  | error => simp [h,Except.map] at ok
  | ok updated =>
    simp only [h,Except.map,Except.ok.injEq] at ok
    subst preview
    rw [prepareAudit_previewPatch,
      show parts.prepareAudit.ids = parts.map (·.asset.id) from rfl,List.map_map]
    simp only [Function.comp_def,parts.forkAt_undo edit test root fresh route specs h original passes]
    rfl

end Assembly
end Gamelib
