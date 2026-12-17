import Gamelib.Presentation.Assembly.Validation

/-! Enumerate nonempty attachment paths in a valid assembly. -/

namespace Gamelib.Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)

private def branches (root : I) : List (S × I) :=
  match parts.findPart root with
  | none => []
  | some p => p.children.map fun m => (m.slot,m.child)

private theorem branch_of_child {root next : I} {slot : S}
    (hit : parts.child root slot = some next) :
    (slot,next) ∈ parts.branches root := by
  unfold child at hit
  cases h : parts.findPart root with
  | none => simp [h] at hit
  | some p =>
    cases k : p.children.find? (fun m => m.slot == slot) with
    | none => simp [h,k] at hit
    | some m =>
      have eq : m.slot = slot := by simpa using List.find?_some k
      simp [h,k] at hit
      rw [branches,h]
      exact List.mem_map.mpr ⟨m,List.mem_of_find?_eq_some k,by simp [eq,hit]⟩

private def walkPaths (root : I) : Nat → List (List S)
  | 0 => []
  | n+1 => (parts.branches root).flatMap fun (slot,next) =>
    [slot] :: (walkPaths next n).map (slot :: ·)

private theorem walkPaths_complete {root : I} {path : List S} {asset : Asset I D}
    (hit : parts.resolve root path = some asset) (nonempty : path ≠ []) (n : Nat)
    (bound : path.length ≤ n) : path ∈ parts.walkPaths root n := by
  induction n generalizing root path with
  | zero => simp_all
  | succ n ih =>
    cases path with
    | nil => contradiction
    | cons slot tail =>
      cases h : parts.child root slot with
      | none => simp [resolve,List.foldlM_cons,h] at hit
      | some next =>
        have rest : parts.resolve next tail = some asset := by
          simpa [resolve,List.foldlM_cons,h] using hit
        rw [walkPaths]
        refine List.mem_flatMap.mpr ⟨(slot,next),parts.branch_of_child h,?_⟩
        by_cases empty : tail = []
        · simp [empty]
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨tail,ih rest empty (by simpa using bound),rfl⟩)

/-- Enumerate placements below a root in slot order. Skip invalid assemblies
before expanding shared subtrees. The root itself is excluded. -/
def attachmentPaths (root : I) : List (MountPath I S) :=
  if parts.issues = [] then
    (parts.walkPaths root parts.length).map fun path => ⟨root,path⟩
  else []

/-- Validate once for a nonempty list of roots. Preserve order and duplicate
roots. An invalid assembly gives an empty path list for each root. -/
def attachmentPathsFor (roots : List I) : List (I × List (MountPath I S)) :=
  if roots.isEmpty then []
  else if parts.issues = [] then
    let depth := parts.length
    roots.map fun i => (i, (parts.walkPaths i depth).map fun path => ⟨i,path⟩)
  else roots.map fun i => (i, [])

theorem attachmentPathsFor_eq (roots : List I) :
    parts.attachmentPathsFor roots = roots.map fun i => (i, parts.attachmentPaths i) := by
  cases roots with
  | nil => rfl
  | cons i rest =>
    by_cases h : parts.issues = [] <;> simp [attachmentPathsFor,attachmentPaths,h]

theorem attachmentPaths_complete {root : I} {path : List S} {asset : Asset I D}
    (valid : parts.issues = []) (hit : parts.resolve root path = some asset)
    (nonempty : path ≠ []) (bound : path.length ≤ parts.length) :
    ⟨root,path⟩ ∈ parts.attachmentPaths root := by
  rw [attachmentPaths,ite_eq_left valid]
  exact List.mem_map.mpr ⟨path,parts.walkPaths_complete hit nonempty _ bound,rfl⟩

omit [DecidableEq S] in
private theorem walkPaths_bound {root : I} {path : List S} {n : Nat}
    (mem : path ∈ parts.walkPaths root n) : path ≠ [] ∧ path.length ≤ n := by
  induction n generalizing root path with
  | zero => simp [walkPaths] at mem
  | succ n ih =>
    rw [walkPaths] at mem
    obtain ⟨⟨slot,next⟩,_,h⟩ := List.mem_flatMap.mp mem
    rcases List.mem_cons.mp h with rfl | more
    · simp
    · obtain ⟨tail,sub,rfl⟩ := List.mem_map.mp more
      simpa using (ih sub).2

theorem attachmentPaths_bound {root : I} {p : MountPath I S}
    (mem : p ∈ parts.attachmentPaths root) :
    parts.issues = [] ∧ p.root = root ∧ p.path ≠ [] ∧ p.path.length ≤ parts.length := by
  unfold attachmentPaths at mem
  split at mem
  · obtain ⟨path,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨by assumption,rfl,parts.walkPaths_bound h⟩
  · contradiction

private theorem branches_unique (valid : parts.issues = []) (root : I) :
    (parts.branches root).Pairwise (fun a b => a.1 ≠ b.1) := by
  rw [branches]
  cases h : parts.findPart root with
  | none => simp
  | some p =>
    have mem : p ∈ parts := List.mem_of_find?_eq_some h
    have unique := parts.slots_nodup valid p mem
    exact List.pairwise_map.mpr (List.pairwise_map.mp unique)

private theorem walkPaths_nodup (valid : parts.issues = []) (root : I) (n : Nat) :
    (parts.walkPaths root n).Nodup := by
  induction n generalizing root with
  | zero => simp [walkPaths]
  | succ n ih =>
    rw [walkPaths,List.Nodup,List.pairwise_flatMap]
    constructor
    · rintro ⟨slot,next⟩ _
      apply List.nodup_cons.mpr
      constructor
      · intro mem
        obtain ⟨path,h,eq⟩ := List.mem_map.mp mem
        exact (parts.walkPaths_bound h).1 (List.cons.inj eq).2
      · exact List.pairwise_map.mpr ((ih next).imp fun ne eq => ne (List.cons.inj eq).2)
    · apply (parts.branches_unique valid root).imp
      rintro ⟨a,i⟩ ⟨b,j⟩ ne x hx y hy
      simp only [List.mem_cons,List.mem_map] at hx hy
      rcases hx with rfl | ⟨_,_,rfl⟩ <;> rcases hy with rfl | ⟨_,_,rfl⟩ <;>
        intro eq <;> exact ne (List.cons.inj eq).1

/-- Distinct placements have distinct paths even when they reach the same asset. -/
theorem attachmentPaths_nodup (root : I) : (parts.attachmentPaths root).Nodup := by
  unfold attachmentPaths
  split
  · rename_i valid
    apply List.pairwise_map.mpr
    exact (parts.walkPaths_nodup valid root parts.length).imp fun ne eq =>
      ne (congrArg MountPath.path eq)
  · exact List.nodup_nil

end Gamelib.Assembly

namespace Gamelib.Assembly
variable {I K D T : Type} [DecidableEq I] [DecidableEq K] (parts : Assembly I K D)
  (paths : List (MountPath I K)) (identify : Asset I D → T)

/-- Count each distinct path once. Empty slots contribute nothing.
Two paths to the same asset still represent two placements. -/
def mountedItems : List T :=
  paths.eraseDups.filterMap fun path => (parts.resolve path.root path.path).map identify

theorem mem_mountedItems (k : T) :
    k ∈ parts.mountedItems paths identify ↔
      ∃ p ∈ paths, ∃ asset, parts.resolve p.root p.path = some asset ∧ identify asset = k := by
  simp [mountedItems,List.mem_filterMap]

theorem count_mountedItems [DecidableEq T] (k : T) :
    (parts.mountedItems paths identify).count k =
      (paths.eraseDups.filter fun p =>
        (parts.resolve p.root p.path).any fun asset => identify asset == k).length := by
  unfold mountedItems
  induction paths.eraseDups with
  | nil => simp
  | cons p rest ih =>
    cases h : parts.resolve p.root p.path with
    | none => simp [h,ih]
    | some asset => by_cases eq : identify asset = k <;> simp [h,eq,ih]

end Gamelib.Assembly
