import Std.Data.HashMap
import Gamelib.Core.Threshold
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

/-- Two points in separate model spaces. Both paths start at the same root.
The maximum gap uses the length unit of the joint positions. -/
structure MountContact (S : Type) where
  left : List S
  leftPoint : Vector3
  right : List S
  rightPoint : Vector3
  maxGap : Rat
  deriving DecidableEq, Repr

inductive ContactIssue (I S : Type) where
  | negativeLimit (limit : Rat)
  | left (issue : PlacementIssue I S)
  | right (issue : PlacementIssue I S)
  | separated (gapSq : Rat)
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D T : Type} [DecidableEq I] [DecidableEq S]
  (a : Assembly I S D) (root : I) (c : MountContact S)

private def compareContact (c : MountContact S) (l r : Result I S D) :
    Option (ContactIssue I S) :=
  if c.maxGap < 0 then some (.negativeLimit c.maxGap) else
  match l, r with
  | .error e, _ => some (.left e)
  | _, .error e => some (.right e)
  | .ok (_,p), .ok (_,q) =>
    let gapSq := (p.point c.leftPoint - q.point c.rightPoint).normSq
    if gapSq ≤ c.maxGap * c.maxGap then none else some (.separated gapSq)

/-- A nonnegative limit, two resolved placements and an inclusive distance bound. -/
def MeetsContact (frames : I → S → I → Option Joint3) (world : Rigid3) : Prop :=
  0 ≤ c.maxGap ∧ ∃ x p y q,
    a.placeAt frames root world c.left = .ok (x,p) ∧
    a.placeAt frames root world c.right = .ok (y,q) ∧
    (p.point c.leftPoint - q.point c.rightPoint).normSq ≤ c.maxGap * c.maxGap

private theorem descend_rebase (frames : Joints I S) (move : Rigid3)
    {id : I} {p q : Rigid3} (eq : ∀ v, q.point v = move.point (p.point v))
    {path : List S} {x : Asset I D} {r : Rigid3}
    (hit : a.descend frames id p path = .ok (x,r)) :
    ∃ t, a.descend frames id q path = .ok (x,t) ∧
      ∀ v, t.point v = move.point (r.point v) := by
  induction path generalizing id p q with
  | nil =>
    rw [descend] at hit ⊢
    split at hit <;> try contradiction
    cases hit
    exact ⟨q,rfl,eq⟩
  | cons slot rest ih =>
    rw [descend] at hit ⊢
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    apply ih _ hit
    intro v
    simp only [Rigid3.attach,Rigid3.compose_point,eq]

/-- Changing the root pose applies the same rigid motion to every resolved
point, including points below a nontrivial pivot. -/
theorem placeAt_rebase {frames : I → S → I → Option Joint3} {world : Rigid3}
    {path : List S} {x : Asset I D} {p : Rigid3}
    (hit : a.placeAt frames root world path = .ok (x,p)) (target : Rigid3) :
    ∃ q, a.placeAt frames root target path = .ok (x,q) ∧
      ∀ v, q.point v = (target.compose world.inverse).point (p.point v) := by
  unfold placeAt at hit ⊢
  split at hit <;> try contradiction
  rename_i valid
  split at hit <;> try contradiction
  rename_i known
  simp only [valid,known,ite_true]
  apply descend_rebase a frames _ _ hit
  intro v
  rw [Rigid3.compose_point,Rigid3.inverse_point]

theorem MeetsContact.rebase {a : Assembly I S D} {root : I} {c : MountContact S}
    {frames : I → S → I → Option Joint3} {world : Rigid3}
    (ok : a.MeetsContact root c frames world) (target : Rigid3) :
    a.MeetsContact root c frames target := by
  obtain ⟨nonneg,x,p,y,q,l,r,bound⟩ := ok
  obtain ⟨p',left,hp⟩ := a.placeAt_rebase root l target
  obtain ⟨q',right,hq⟩ := a.placeAt_rebase root r target
  exact ⟨nonneg,x,p',y,q',left,right,by rw [hp,hq,Rigid3.distance]; exact bound⟩

/-- Check one pair in root space. A separation reports squared distance. -/
def contactIssue (frames : I → S → I → Option Joint3) :=
  compareContact c (a.placeAt frames root {} c.left) (a.placeAt frames root {} c.right)

theorem contactIssue_iff (frames : I → S → I → Option Joint3) (world : Rigid3) :
    a.contactIssue root c frames = none ↔ a.MeetsContact root c frames world := by
  have same : a.MeetsContact root c frames world ↔ a.MeetsContact root c frames {} :=
    ⟨fun h => h.rebase {},fun h => h.rebase world⟩
  rw [same]
  unfold MeetsContact contactIssue compareContact
  cases a.placeAt frames root {} c.left <;>
    cases a.placeAt frames root {} c.right <;> simp <;> grind

variable [Hashable S]

/-- Prepare both paths once and scan the samples in list order. A negative
limit takes priority over a left error, then a right error, then separation.
An empty list has no failing sample. -/
def firstContactIssue (frames : T → I → S → I → Option Joint3) (samples : List T) :
    Option (T × ContactIssue I S) :=
  let plan := a.preparePlacements root [c.left,c.right]
  samples.findSome? fun t =>
    match plan.run (frames t) {} with
    | [l,r] => (compareContact c l r).map (t,·)
    | _ => none

theorem firstContactIssue_eq (frames : T → I → S → I → Option Joint3) (samples : List T) :
    a.firstContactIssue root c frames samples =
      samples.findSome? fun t => (a.contactIssue root c (frames t)).map (t,·) := by
  simp [firstContactIssue,preparePlacements_run,contactIssue]

theorem firstContactIssue_iff (frames : T → I → S → I → Option Joint3) (samples : List T) :
    a.firstContactIssue root c frames samples = none ↔
      ∀ t ∈ samples, ∀ world, a.MeetsContact root c (frames t) world := by
  simp only [firstContactIssue_eq,List.findSome?_eq_none_iff,Option.map_eq_none_iff,
    ← contactIssue_iff]
  exact ⟨fun h t ht _ => h t ht,fun h t ht => h t ht {}⟩

theorem firstContactIssue_first {frames : T → I → S → I → Option Joint3} {samples : List T}
    {t : T} {issue : ContactIssue I S}
    (hit : a.firstContactIssue root c frames samples = some (t,issue)) :
    ∃ before after, samples = before ++ t :: after ∧
      a.contactIssue root c (frames t) = some issue ∧
      ∀ u ∈ before, ∀ world, a.MeetsContact root c (frames u) world := by
  rw [firstContactIssue_eq] at hit
  obtain ⟨before,u,after,order,bad,passed⟩ := List.findSome?_eq_some_iff.mp hit
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at bad
  obtain ⟨_,err,rfl,rfl⟩ := bad
  refine ⟨before,after,order,err,fun v hv world => ?_⟩
  exact (a.contactIssue_iff root c _ world).mp (Option.map_eq_none_iff.mp (passed v hv))

end Assembly

/-- A joint whose socket and pivot translate at fixed orientations.
Omitted end positions keep the corresponding point stationary. -/
structure JointSlide where
  start : Joint3
  socketEnd : Vector3 := start.socket.position
  pivotEnd : Vector3 := start.pivot.position
  deriving DecidableEq, Repr

/-- Sample both translations at the same fraction. No clamping is applied. -/
def JointSlide.sample (s : JointSlide) (t : Rat) : Joint3 :=
  ⟨{s.start.socket with position := s.start.socket.position.lerp s.socketEnd t},
   {s.start.pivot with position := s.start.pivot.position.lerp s.pivotEnd t}⟩

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S]
  (a : Assembly I S D) (root : I) (c : MountContact S)
  (slides : I → S → I → Option JointSlide)

/-- Sample every joint at a shared fraction of a segment. -/
def slideFrames (t : Rat) (parent : I) (slot : S) (child : I) :=
  (slides parent slot child).map (·.sample t)

private def Blends (t : Rat) (p q r : Rigid3) : Prop :=
  ∀ u v, r.point (u.lerp v t) = (p.point u).lerp (q.point v) t

private theorem blends_slide (t : Rat) (p : Rigid3) (z : Vector3) :
    Blends t {p with position := p.position.lerp z 0}
      {p with position := p.position.lerp z 1} {p with position := p.position.lerp z t} := by
  intro u v
  simp only [Rigid3.point,Rotation3.rotate_lerp,Vector3.lerp_add]
  rw [Vector3.lerp_zero,Vector3.lerp_one]

private theorem Blends.attach {t : Rat} {p q r : Rigid3} (h : Blends t p q r)
    (j : JointSlide) :
    Blends t (p.attach (j.sample 0).socket (j.sample 0).pivot)
      (q.attach (j.sample 1).socket (j.sample 1).pivot)
      (r.attach (j.sample t).socket (j.sample t).pivot) := by
  intro u v
  have pivot := blends_slide t j.start.pivot j.pivotEnd
    ((j.sample 0).pivot.inverse.point u) ((j.sample 1).pivot.inverse.point v)
  change (j.sample t).pivot.point _ =
    ((j.sample 0).pivot.point _).lerp ((j.sample 1).pivot.point _) t at pivot
  rw [Rigid3.point_inverse,Rigid3.point_inverse] at pivot
  rw [← pivot,Rigid3.attach_point]
  have socket : Blends t (j.sample 0).socket (j.sample 1).socket (j.sample t).socket :=
    blends_slide t j.start.socket j.socketEnd
  rw [socket,h]
  simp only [Rigid3.attach,Rigid3.compose_point]

private theorem descend_slide {id : I} {p q r : Rigid3} {t : Rat} (h : Blends t p q r)
    {path : List S} {x y : Asset I D} {u v : Rigid3}
    (first : a.descend (slideFrames slides 0) id p path = .ok (x,u))
    (last : a.descend (slideFrames slides 1) id q path = .ok (y,v)) :
    ∃ w, a.descend (slideFrames slides t) id r path = .ok (x,w) ∧ Blends t u v w := by
  induction path generalizing id p q r with
  | nil =>
    rw [descend] at first last ⊢
    split at first <;> try contradiction
    rename_i part found
    rw [found] at last
    cases first
    cases last
    exact ⟨r,rfl,h⟩
  | cons slot rest ih =>
    rw [descend] at first last ⊢
    split at first <;> try contradiction
    rename_i child link
    rw [link] at last
    cases joint : slides id slot child with
    | none => simp [slideFrames,joint] at first
    | some j =>
      simp only [slideFrames,joint,Option.map_some] at first last ⊢
      exact ih (h.attach j) first last

private theorem point_slide {path : List S} {x y : Asset I D} {u v world : Rigid3}
    (first : a.placeAt (slideFrames slides 0) root world path = .ok (x,u))
    (last : a.placeAt (slideFrames slides 1) root world path = .ok (y,v))
    (t : Rat) (point : Vector3) :
    ∃ w, a.placeAt (slideFrames slides t) root world path = .ok (x,w) ∧
      w.point point = (u.point point).lerp (v.point point) t := by
  unfold placeAt at first last ⊢
  split at first <;> try contradiction
  rename_i valid
  split at first <;> try contradiction
  rename_i known
  simp only [valid,known,ite_true] at last ⊢
  have h : Blends t world world world := by
    intro a b
    rw [Rigid3.point,Rotation3.rotate_lerp,Rigid3.point,Rigid3.point,
      Vector3.lerp_add,Vector3.lerp_self]
  obtain ⟨w,ok,mix⟩ := a.descend_slide slides h first last
  exact ⟨w,ok,by simpa only [Vector3.lerp_self] using mix point point⟩

/-- For linear joint translations with fixed local rotations, testing the
two endpoints is equivalent to contact at every rational fraction and root pose. -/
theorem slideContact_iff [Hashable S] :
    a.firstContactIssue root c (slideFrames slides) [0,1] = none ↔
      ∀ t : Rat, 0 ≤ t → t ≤ 1 → ∀ world, a.MeetsContact root c (slideFrames slides t) world := by
  rw [firstContactIssue_iff]
  constructor
  · intro ends t lo hi world
    obtain ⟨limit,x,p,y,q,l,r,d⟩ := ends 0 (by simp) world
    obtain ⟨_,x',p',y',q',l',r',d'⟩ := ends 1 (by simp) world
    obtain ⟨u,left,hu⟩ := a.point_slide root slides l l' t c.leftPoint
    obtain ⟨v,right,hv⟩ := a.point_slide root slides r r' t c.rightPoint
    refine ⟨limit,x,u,y,v,left,right,?_⟩
    rw [hu,hv,← Vector3.lerp_sub]
    exact Vector3.lerp_normSq_le _ _ lo hi d d'
  · intro all t mem
    simp at mem
    rcases mem with rfl | rfl <;> exact all _ (by decide) (by decide)

/-- A minimizing fraction of a slide and the squared distance at that fraction. -/
structure ClosestApproach where
  fraction : Rat
  gapSq : Rat
  deriving DecidableEq, Repr

/-- Relative position of the two points in root space. This measurement
uses the paths and local points independently of the contact limit. -/
def mountOffset (frames : I → S → I → Option Joint3) : Except (ContactIssue I S) Vector3 :=
  match a.placeAt frames root {} c.left, a.placeAt frames root {} c.right with
  | .error e, _ => .error (.left e)
  | _, .error e => .error (.right e)
  | .ok (_,p), .ok (_,q) => .ok (p.point c.leftPoint - q.point c.rightPoint)

private theorem mountOffset_ok {frames : I → S → I → Option Joint3} {d : Vector3}
    (ok : a.mountOffset root c frames = .ok d) :
    ∃ x p y q, a.placeAt frames root {} c.left = .ok (x,p) ∧
      a.placeAt frames root {} c.right = .ok (y,q) ∧
      d = p.point c.leftPoint - q.point c.rightPoint := by
  unfold mountOffset at ok
  split at ok <;> grind

theorem mountOffset_contact {frames : I → S → I → Option Joint3} {d : Vector3}
    (ok : a.mountOffset root c frames = .ok d) (world : Rigid3) :
    a.MeetsContact root c frames world ↔ 0 ≤ c.maxGap ∧ d.normSq ≤ c.maxGap*c.maxGap := by
  obtain ⟨x,p,y,q,l,r,rfl⟩ := a.mountOffset_ok root c ok
  rw [← contactIssue_iff,contactIssue,l,r,compareContact]
  simp <;> grind

private theorem offset_slide {d e : Vector3}
    (first : a.mountOffset root c (slideFrames slides 0) = .ok d)
    (last : a.mountOffset root c (slideFrames slides 1) = .ok e) (t : Rat) :
    a.mountOffset root c (slideFrames slides t) = .ok (d.lerp e t) := by
  obtain ⟨x,p,y,q,l,r,rfl⟩ := a.mountOffset_ok root c first
  obtain ⟨x',p',y',q',l',r',rfl⟩ := a.mountOffset_ok root c last
  obtain ⟨u,left,hu⟩ := a.point_slide root slides l l' t c.leftPoint
  obtain ⟨v,right,hv⟩ := a.point_slide root slides r r' t c.rightPoint
  simp only [mountOffset,left,right,hu,hv,Vector3.lerp_sub]

/-- Measure the smallest gap during a linear slide, irrespective of the
contact limit. Report a placement failure before computing any distance.
A constant relative offset gives fraction zero. -/
def closestSlide : Except (ContactIssue I S) ClosestApproach :=
  match a.mountOffset root c (slideFrames slides 0) with
  | .error e => .error e
  | .ok d =>
    match a.mountOffset root c (slideFrames slides 1) with
    | .error err => .error err
    | .ok e =>
      let u := d.closestFraction e
      .ok ⟨u,(d.lerp e u).normSq⟩

/-- The reported minimum is attained and bounds every gap on the segment. -/
theorem closestSlide_spec {m : ClosestApproach} (ok : a.closestSlide root c slides = .ok m) :
    0 ≤ m.fraction ∧ m.fraction ≤ 1 ∧
    ∀ t : Rat, 0 ≤ t → t ≤ 1 → ∃ d,
      a.mountOffset root c (slideFrames slides t) = .ok d ∧
      m.gapSq ≤ d.normSq ∧ (t = m.fraction → m.gapSq = d.normSq) := by
  unfold closestSlide at ok
  split at ok <;> try contradiction
  rename_i d first
  split at ok <;> try contradiction
  rename_i e last
  cases ok
  obtain ⟨lo,hi,best⟩ := d.closestFraction_spec e
  exact ⟨lo,hi,fun t l h => ⟨_,a.offset_slide root c slides first last t,
    best t l h,fun eq => by rw [eq]⟩⟩

/-- Compare the measured gap with the limit to decide whether contact
occurs at least once, including a single instant of tangency. -/
theorem closestSlide_contact_iff {m : ClosestApproach}
    (ok : a.closestSlide root c slides = .ok m) (world : Rigid3) :
    (∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ a.MeetsContact root c (slideFrames slides t) world) ↔
      0 ≤ c.maxGap ∧ m.gapSq ≤ c.maxGap*c.maxGap := by
  obtain ⟨lo,hi,best⟩ := a.closestSlide_spec root c slides ok
  constructor
  · rintro ⟨t,l,h,hit⟩
    obtain ⟨d,found,le,_⟩ := best t l h
    obtain ⟨limit,bound⟩ := (a.mountOffset_contact root c found world).mp hit
    exact ⟨limit,Rat.le_trans le bound⟩
  · rintro ⟨limit,bound⟩
    obtain ⟨d,found,_,eq⟩ := best m.fraction lo hi
    exact ⟨_,lo,hi,(a.mountOffset_contact root c found world).mpr
      ⟨limit,by rw [← eq rfl]; exact bound⟩⟩

/-- Elapsed fraction of a slide lasting `ticks` intervals. Tick zero is
the only sample for a zero-duration slide. Later ticks clamp to the end. -/
def slideFraction (ticks n : Nat) : Rat :=
  ((min ticks n : Nat) : Rat) / (max 1 ticks : Nat)

private theorem slideFraction_mono (ticks : Nat) {i j : Nat} (le : i ≤ j) :
    slideFraction ticks i ≤ slideFraction ticks j := by
  unfold slideFraction
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))

private theorem fraction_bounds (ticks n : Nat) :
    0 ≤ slideFraction ticks n ∧ slideFraction ticks n ≤ 1 := by
  have pos : 0 < ((max 1 ticks : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  unfold slideFraction
  constructor
  · rw [← Rat.not_lt,Rat.div_lt_iff pos,Rat.zero_mul,Rat.not_lt]
    exact Rat.natCast_nonneg
  · rw [← Rat.not_lt,Rat.lt_div_iff pos,Rat.one_mul,Rat.not_lt]
    exact Rat.natCast_le_natCast.mpr (by omega)

-- A miss before the minimum sorts below contact, a miss after it above.
private def contactPhase (d e : Vector3) (accept : Rat → Bool) (u t : Rat) : Nat :=
  if accept (d.lerp e t).normSq then 1 else if t < u then 0 else 2

private theorem phase_mono (d e : Vector3) (accept : Rat → Bool)
    (closed : ∀ {x y : Rat}, x ≤ y → accept y → accept x) (ticks : Nat)
    {i j : Nat} (le : i ≤ j) :
    contactPhase d e accept (d.closestFraction e) (slideFraction ticks i) ≤
      contactPhase d e accept (d.closestFraction e) (slideFraction ticks j) := by
  have order := slideFraction_mono ticks le
  obtain ⟨_,_,best⟩ := d.closestFraction_spec e
  have near (n : Nat) := best _ (fraction_bounds ticks n).1 (fraction_bounds ticks n).2
  unfold contactPhase
  split
  · rename_i hit
    split
    · decide
    rename_i miss
    split
    · rename_i before
      exact False.elim (miss (closed (d.lerp_normSq_between e order (Rat.le_of_lt before)
        Rat.le_refl (near i)) hit))
    · decide
  split
  · omega
  rename_i after
  split
  · rename_i hit
    exact False.elim (by
      have := closed (d.lerp_normSq_between e (Rat.not_lt.mp after) order (near j) Rat.le_refl) hit
      contradiction)
  split
  · grind
  · decide

/-- Inclusive range of slide ticks passing a downward-closed test on squared
distance. Only the two paths and points of the mount rule are used. -/
def slideDistanceTicks (ticks : Nat) (accept : Rat → Bool)
    (_closed : ∀ {x y : Rat}, x ≤ y → accept y → accept x) :
    Except (ContactIssue I S) (Option (Nat × Nat)) :=
  match a.mountOffset root c (slideFrames slides 0) with
  | .error err => .error err
  | .ok d =>
    match a.mountOffset root c (slideFrames slides 1) with
    | .error err => .error err
    | .ok e =>
      let phase := contactPhase d e accept (d.closestFraction e)
      .ok (Threshold.equalRange? (fun n => phase (slideFraction ticks n)) ticks 1)

theorem slideDistanceTicks_spec (ticks : Nat) (accept : Rat → Bool)
    (closed : ∀ {x y : Rat}, x ≤ y → accept y → accept x)
    {result : Option (Nat × Nat)}
    (ok : a.slideDistanceTicks root c slides ticks accept closed = .ok result) :
    let hit := fun n => ∃ d,
      a.mountOffset root c (slideFrames slides (slideFraction ticks n)) = .ok d ∧ accept d.normSq
    match result with
    | none => ∀ n, n ≤ ticks → ¬hit n
    | some (lo,hi) => lo ≤ hi ∧ ∀ n, lo ≤ n ∧ n ≤ hi ↔ n ≤ ticks ∧ hit n := by
  unfold slideDistanceTicks at ok
  split at ok <;> try contradiction
  rename_i d first
  split at ok <;> try contradiction
  rename_i e last
  cases ok
  let phase := fun n => contactPhase d e accept (d.closestFraction e) (slideFraction ticks n)
  have eq (n : Nat) : accept (d.lerp e (slideFraction ticks n)).normSq ↔ phase n = 1 := by
    simp only [phase,contactPhase]
    split <;> grind
  have spec := Threshold.equalRange_spec phase (phase_mono d e accept closed ticks) ticks 1
  have reduce (z : Vector3) : (∃ v, z = v ∧ accept v.normSq) ↔ accept z.normSq := by
    exact ⟨fun ⟨_,h,p⟩ => h.symm ▸ p,fun p => ⟨z,rfl,p⟩⟩
  simp only [a.offset_slide root c slides first last,Except.ok.injEq,reduce,eq]
  split <;> rename_i h _ <;> simp only [phase] at spec <;> rw [h] at spec <;> exact spec

/-- Inclusive first and last contact ticks on a linear slide, found by two
binary searches. A valid slide with no matching tick returns `.ok none`.
A negative limit takes priority over placement errors. -/
def slideContactTicks (ticks : Nat) : Except (ContactIssue I S) (Option (Nat × Nat)) :=
  if c.maxGap < 0 then .error (.negativeLimit c.maxGap) else
    a.slideDistanceTicks root c slides ticks (fun d => d ≤ c.maxGap*c.maxGap)
      (fun le hit => by simp at hit ⊢; exact Rat.le_trans le hit)

/-- Every tick in the returned interval meets the contact rule. No other
tick through the deadline does, for any root pose. -/
theorem slideContactTicks_spec (ticks : Nat) {result : Option (Nat × Nat)}
    (ok : a.slideContactTicks root c slides ticks = .ok result) (world : Rigid3) :
    let hit := fun n => a.MeetsContact root c (slideFrames slides (slideFraction ticks n)) world
    match result with
    | none => ∀ n, n ≤ ticks → ¬hit n
    | some (lo,hi) => lo ≤ hi ∧ ∀ n, lo ≤ n ∧ n ≤ hi ↔ n ≤ ticks ∧ hit n := by
  unfold slideContactTicks at ok
  split at ok <;> try contradiction
  rename_i valid
  have spec := a.slideDistanceTicks_spec root c slides ticks (fun d => d ≤ c.maxGap*c.maxGap)
    (fun le hit => by simp at hit ⊢; exact Rat.le_trans le hit) ok
  have eq (n : Nat) :
      a.MeetsContact root c (slideFrames slides (slideFraction ticks n)) world ↔
        ∃ d, a.mountOffset root c (slideFrames slides (slideFraction ticks n)) = .ok d ∧
          decide (d.normSq ≤ c.maxGap*c.maxGap) := by
    rw [← contactIssue_iff]
    unfold contactIssue compareContact mountOffset
    cases a.placeAt (slideFrames slides (slideFraction ticks n)) root {} c.left <;>
      cases a.placeAt (slideFrames slides (slideFraction ticks n)) root {} c.right <;>
      simp [valid]
  simp only [eq]
  cases result with
  | none => exact spec
  | some pair => cases pair; exact spec

private def contactThrough (d e : Vector3) (limit u : Rat) (ticks n : Nat) : Option Rat :=
  let t := min u (slideFraction ticks n)
  if (d.lerp e t).normSq ≤ limit then some t else none

/-- First tick by which contact has occurred, even if it ended between ticks.
The returned fraction witnesses contact in that tick and need not be the
entry time. Initial contact belongs to tick zero. Later ticks include their
right endpoint only. A zero-duration slide tests only its starting pose. -/
def firstSlideContact (ticks : Nat) : Except (ContactIssue I S) (Option (Nat × Rat)) :=
  if c.maxGap < 0 then .error (.negativeLimit c.maxGap) else
  match a.mountOffset root c (slideFrames slides 0) with
  | .error err => .error err
  | .ok d =>
    match a.mountOffset root c (slideFrames slides 1) with
    | .error err => .error err
    | .ok e =>
      .ok (Threshold.findWith? (contactThrough d e (c.maxGap*c.maxGap)
        (d.closestFraction e) ticks) ticks)

/-- The reported fraction witnesses contact by the earliest possible tick.
A successful search returning `none` rules out contact throughout the slide. -/
theorem firstSlideContact_spec (ticks : Nat) {result : Option (Nat × Rat)}
    (ok : a.firstSlideContact root c slides ticks = .ok result) (world : Rigid3) :
    let hit := fun n t => 0 ≤ t ∧ t ≤ slideFraction ticks n ∧
      a.MeetsContact root c (slideFrames slides t) world
    match result with
    | none => ∀ n, n ≤ ticks → ¬ ∃ t, hit n t
    | some (n,t) => hit n t ∧ n ≤ ticks ∧ ∀ k, (∃ u, hit k u) → n ≤ k := by
  unfold firstSlideContact at ok
  split at ok <;> try contradiction
  rename_i valid
  split at ok <;> try contradiction
  rename_i d first
  split at ok <;> try contradiction
  rename_i e last
  cases ok
  let hit := fun n t => 0 ≤ t ∧ t ≤ slideFraction ticks n ∧
    a.MeetsContact root c (slideFrames slides t) world
  let run := contactThrough d e (c.maxGap*c.maxGap) (d.closestFraction e) ticks
  have correct (n : Nat) : match run n with
      | none => ∀ u, ¬ hit n u
      | some u => hit n u := by
    obtain ⟨lo,hi,best⟩ := d.closestPrefix_spec e
      (fraction_bounds ticks n).1 (fraction_bounds ticks n).2
    have eq (u : Rat) := a.mountOffset_contact root c
      (a.offset_slide root c slides first last u) world
    by_cases bound : (d.lerp e (min (d.closestFraction e) (slideFraction ticks n))).normSq ≤
        c.maxGap*c.maxGap
    · simp only [run,contactThrough,hit,eq,ite_eq_left bound]
      exact ⟨lo,hi,Rat.not_lt.mp valid,bound⟩
    · simp only [run,contactThrough,hit,eq,ite_eq_right bound]
      rintro u ⟨l,h,_,le⟩
      exact bound (Rat.le_trans (best u l h) le)
  have mono : ∀ {i j t}, hit i t → i ≤ j → hit j t := by
    rintro i j t ⟨l,h,yes⟩ le
    exact ⟨l,Rat.le_trans h (slideFraction_mono ticks le),yes⟩
  have spec := Threshold.findWith_valid run ticks hit (fun n => by
    have h := correct n
    cases hn : run n <;> rw [hn] at h <;> exact h) mono
  split <;> rename_i h _ <;> unfold run at spec <;> rw [h] at spec <;> exact spec

/-- No contact at the preceding boundary can be counted in this tick. -/
theorem firstSlideContact_boundary (ticks : Nat) {n : Nat} {t : Rat}
    (ok : a.firstSlideContact root c slides ticks = .ok (some (n,t))) :
    (n = 0 ∧ t = 0) ∨
      (0 < n ∧ slideFraction ticks (n-1) < t ∧ t ≤ slideFraction ticks n) := by
  obtain ⟨⟨lo,hi,yes⟩,_,earliest⟩ := a.firstSlideContact_spec root c slides ticks ok {}
  by_cases zero : n = 0
  · subst n
    simp [slideFraction,Rat.div_def] at hi
    exact .inl ⟨rfl,Rat.le_antisymm hi lo⟩
  · refine .inr ⟨by omega,Rat.not_le.mp (fun le => ?_),hi⟩
    have := earliest (n-1) ⟨t,lo,le,yes⟩
    omega

end Assembly
end Gamelib
