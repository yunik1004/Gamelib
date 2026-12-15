import Std.Data.HashMap
import Gamelib.Presentation.Assembly
import Gamelib.Space.Rigid

namespace Gamelib

/-- The socket is relative to the parent. The pivot is relative to the child. -/
structure Joint3 where
  socket : Rigid3
  pivot : Rigid3 := {}
  deriving DecidableEq, Repr

inductive PlacementIssue (I S : Type) where
  | invalid (problems : List (AssetIssue I S))
  | missingRoot (root : I)
  | missingSlot (parent : I) (slot : S)
  | missingJoint (parent : I) (slot : S) (child : I)
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)
  (joint : I → S → I → Option Joint3)

private def descend (id : I) (pose : Rigid3) :
    List S → Except (PlacementIssue I S) (Asset I D × Rigid3)
  | [] =>
    match parts.findPart id with
    | none => .error (.missingRoot id)
    | some p => .ok (p.asset,pose)
  | slot :: rest =>
    match parts.child id slot with
    | none => .error (.missingSlot id slot)
    | some child =>
      match joint id slot child with
      | none => .error (.missingJoint id slot child)
      | some j => descend child (pose.attach j.socket j.pivot) rest

/-- Resolve a path and carry its world pose through each attachment.
Reject malformed assemblies even if the requested path avoids the defect. -/
def placeAt (root : I) (world : Rigid3) (path : List S) :
    Except (PlacementIssue I S) (Asset I D × Rigid3) :=
  if parts.issues = [] then
    if (parts.findPart root).isSome then parts.descend joint root world path
    else .error (.missingRoot root)
  else .error (.invalid parts.issues)

private theorem descend_sound {root : I} {world : Rigid3} {path : List S}
    {asset : Asset I D} {pose : Rigid3}
    (hit : parts.descend joint root world path = .ok (asset,pose)) :
    parts.resolve root path = some asset ∧ (parts.findPart asset.id).isSome ∧
      ∀ tail, parts.descend joint root world (path ++ tail) =
        parts.descend joint asset.id pose tail := by
  induction path generalizing root world with
  | nil =>
    rw [descend] at hit
    split at hit
    · contradiction
    · rename_i p found
      have eq : p.asset.id = root := by simpa using List.find?_some found
      cases hit
      simp [resolve,found,eq]
  | cons slot rest ih =>
    rw [descend] at hit
    split at hit
    · contradiction
    · rename_i child next
      split at hit
      · contradiction
      · rename_i j frame
        obtain ⟨resolved,known,resume⟩ := ih hit
        refine ⟨?_,known,fun tail => ?_⟩
        · unfold resolve
          rw [List.foldlM_cons,next]
          exact resolved
        · rw [List.cons_append,descend,next]
          simp [frame,resume]

variable {parts joint} {root : I} {world : Rigid3} {path : List S}
  {asset : Asset I D} {pose : Rigid3}

theorem placeAt_sound (hit : parts.placeAt joint root world path = .ok (asset,pose)) :
    parts.issues = [] ∧ parts.resolve root path = some asset := by
  unfold placeAt at hit
  split at hit
  · rename_i valid
    split at hit
    · exact ⟨valid,(descend_sound parts joint hit).1⟩
    · contradiction
  · contradiction

theorem placeAt_append (hit : parts.placeAt joint root world path = .ok (asset,pose))
    (tail : List S) :
    parts.placeAt joint root world (path ++ tail) = parts.placeAt joint asset.id pose tail := by
  unfold placeAt at hit ⊢
  split at hit
  · rename_i valid
    split at hit
    · rename_i known
      obtain ⟨_,found,resume⟩ := descend_sound parts joint hit
      simp [valid,known,found,resume]
    · contradiction
  · contradiction

/-- A successful extension uses the declared joint and aligns every pivot-space point. -/
theorem placeAt_child {child : Asset I D} {childPose : Rigid3} {slot : S}
    (parent : parts.placeAt joint root world path = .ok (asset,pose))
    (hit : parts.placeAt joint root world (path ++ [slot]) = .ok (child,childPose)) :
    parts.child asset.id slot = some child.id ∧
      ∃ j, joint asset.id slot child.id = some j ∧
        ∀ v, childPose.point (j.pivot.point v) = pose.point (j.socket.point v) := by
  rw [placeAt_append parent] at hit
  unfold placeAt at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rw [descend] at hit
  split at hit <;> try contradiction
  rename_i next link
  split at hit <;> try contradiction
  rename_i j geometry
  rw [descend] at hit
  split at hit <;> try contradiction
  rename_i p found
  have eq : p.asset.id = next := by simpa using List.find?_some found
  cases hit
  rw [eq]
  exact ⟨link,j,geometry,pose.attach_point j.socket j.pivot⟩

section Batch

private abbrev Result (I S D : Type) := Except (PlacementIssue I S) (Asset I D × Rigid3)
private abbrev Joints (I S : Type) := I → S → I → Option Joint3

/-- A fixed assembly, root and ordered list of paths. Supply new joint frames
and a root pose on each evaluation. -/
structure PlacementPlan (I S D : Type) where
  private mk ::
  run : (I → S → I → Option Joint3) → Rigid3 →
    List (Except (PlacementIssue I S) (Asset I D × Rigid3))

private structure Poses (I S D : Type) where
  here : Result I S D
  next : S → List S → Result I S D

private def Poses.lookup (p : Poses I S D) : List S → Result I S D
  | [] => p.here
  | s :: rest => p.next s rest

private def Poses.constant (r : Result I S D) : Poses I S D := ⟨r,fun _ _ => r⟩

private structure Branch (I S D : Type) where
  evaluate : Joints I S → Rigid3 → Poses I S D

variable [Hashable S]

private def groups (paths : List (List S)) : Std.HashMap S (List (List S)) :=
  paths.foldr (fun path m => match path with
    | [] => m
    | s :: rest => m.insert s (rest :: m.getD s [])) ∅

private theorem grouped {paths : List (List S)} {s : S} {rest : List S}
    (m : s :: rest ∈ paths) :
    ∃ tails, (groups paths)[s]? = some tails ∧ rest ∈ tails := by
  induction paths with
  | nil => contradiction
  | cons path paths ih =>
    cases path with
    | nil => exact ih (by simpa using m)
    | cons k ks =>
      change ((s :: rest) ∈ (k :: ks) :: paths) at m
      simp only [groups,List.foldr_cons,Std.HashMap.getElem?_insert,
        Std.HashMap.getD_eq_getD_getElem?] at ih ⊢
      by_cases eq : k = s
      · subst k
        rcases List.mem_cons.mp m with h | h
        · cases h; simp
        obtain ⟨tails,found,mem⟩ := ih h
        simp [found,mem]
      · simp [eq]
        exact ih (by simp at m; grind)

private def terminal (part : Option (Part I S D)) (id : I) (world : Rigid3) : Result I S D :=
  match part with
  | none => .error (.missingRoot id)
  | some p => .ok (p.asset,world)

private def build (a : Assembly I S D) (id : I) (paths : List (List S)) :
    Nat → Branch I S D
  | 0 =>
    let part := a.findPart id
    ⟨fun _ world => .constant (terminal part id world)⟩
  | fuel+1 =>
    let part := a.findPart id
    let children := (groups paths).map fun slot tails =>
      (a.child id slot).map fun child => (child,build a child tails fuel)
    ⟨fun frames world =>
      let poses := children.map fun slot child =>
        match child with
        | none => Poses.constant (.error (.missingSlot id slot))
        | some (next,branch) =>
          match frames id slot next with
          | none => Poses.constant (.error (.missingJoint id slot next))
          | some j => branch.evaluate frames (world.attach j.socket j.pivot)
      ⟨terminal part id world,fun slot rest =>
        match poses[slot]? with
        | none => .error (.missingSlot id slot)
        | some p => p.lookup rest⟩⟩

private theorem build_spec (a : Assembly I S D) (frames : Joints I S) (id : I)
    (paths : List (List S)) (fuel : Nat) (world : Rigid3) (path : List S)
    (m : path ∈ paths) (depth : path.length ≤ fuel) :
    ((build a id paths fuel).evaluate frames world).lookup path =
      a.descend frames id world path := by
  induction fuel generalizing id paths world path with
  | zero =>
    cases path with
    | nil => rfl
    | cons => simp at depth
  | succ fuel ih =>
    cases path with
    | nil => rfl
    | cons s rest =>
      obtain ⟨tails,found,mem⟩ := grouped m
      simp only [build,Poses.lookup,Std.HashMap.getElem?_map,found,Option.map_some,descend]
      cases a.child id s with
      | none => cases rest <;> rfl
      | some child =>
        simp only [Option.map_some]
        cases frames id s child with
        | none => cases rest <;> rfl
        | some j => exact ih child tails _ rest mem (by simpa using depth)

private def depth (paths : List (List S)) :=
  (0 :: paths.map List.length).max (by simp)

omit [DecidableEq S] [Hashable S] in
private theorem depth_le (paths : List (List S)) (path : List S) (m : path ∈ paths) :
    path.length ≤ depth paths :=
  List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem m))

-- Force tree construction before capturing the per-frame function.
@[noinline] private def fromTree (tree : Branch I S D) (paths : List (List S)) :
    PlacementPlan I S D :=
  ⟨fun frames rootPose =>
    let poses := tree.evaluate frames rootPose
    paths.map poses.lookup⟩

/-- Validate the assembly once and share transforms along common slot prefixes.
Failures retain the same positions as the requested paths. -/
def preparePlacements (a : Assembly I S D) (id : I) (paths : List (List S)) :
    PlacementPlan I S D :=
  let issues := a.issues
  if issues = [] then
    if (a.findPart id).isSome then
      fromTree (build a id paths (depth paths)) paths
    else ⟨fun _ _ => paths.map fun _ => .error (.missingRoot id)⟩
  else ⟨fun _ _ => paths.map fun _ => .error (.invalid issues)⟩

theorem preparePlacements_run (a : Assembly I S D) (id : I) (paths : List (List S))
    (frames : I → S → I → Option Joint3) (rootPose : Rigid3) :
    (a.preparePlacements id paths).run frames rootPose =
      paths.map (a.placeAt frames id rootPose) := by
  by_cases valid : a.issues = []
  · by_cases known : (a.findPart id).isSome
    · simp only [preparePlacements,fromTree,valid,known,ite_true]
      apply List.map_congr_left
      intro p m
      simp only [placeAt,valid,known,ite_true]
      exact build_spec a frames id paths _ rootPose p m (depth_le paths p m)
    · simp [preparePlacements,valid,known,placeAt]
  · simp [preparePlacements,valid,placeAt]

end Batch
end Assembly
end Gamelib
