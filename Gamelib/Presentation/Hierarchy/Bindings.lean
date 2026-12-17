import Gamelib.Presentation.Assembly.Validation
import Gamelib.Presentation.Hierarchy.Paths
import Gamelib.Presentation.Selection.Model

/-! Build and resolve instances from supplied paths and source assets. -/

namespace Gamelib.AssetPlan

/-- Each path identifies one instance. Its payload retains the source asset. -/
abbrev Hierarchy (I S D : Type) := Assembly (List S) S (Asset I D)

variable {I S D : Type} [DecidableEq S]

omit [DecidableEq S] in
private theorem depth_bound {paths : List (List S)} (h : ClosedPaths paths)
    {p : List S} (mem : p ∈ paths) : p.length < paths.length := by
  have sub : List.range (p.length+1) ⊆ paths.map List.length := by
    intro i m
    have le := Nat.le_of_lt_succ (List.mem_range.mp m)
    refine List.mem_map.mpr ⟨p.take i,?_,List.length_take_of_le le⟩
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · simpa using mem
    · exact h.2 p mem i lt
  have len := List.nodup_range.length_le_of_subset sub
  simp only [List.length_range,List.length_map] at len
  omega

private def link (p q : List S) : Option (Mount S (List S)) := do
  let s ← q[p.length]?
  if p ++ [s] = q then some ⟨s,q⟩ else none

private def children (paths : List (List S)) (p : List S) := paths.filterMap (link p)

private theorem link_iff (p q : List S) (m : Mount S (List S)) :
    link p q = some m ↔ q = p ++ [m.slot] ∧ m.child = q := by
  constructor
  · unfold link
    cases q[p.length]? with
    | none => simp
    | some s =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      · rintro h
        cases h
        simp_all
      · simp
  · obtain ⟨s,c⟩ := m
    dsimp only
    rintro ⟨rfl,rfl⟩
    simp [link]

private theorem mem_children (paths : List (List S)) (p : List S) (m : Mount S (List S)) :
    m ∈ children paths p ↔ m.child ∈ paths ∧ m.child = p ++ [m.slot] := by
  simp only [children,List.mem_filterMap,link_iff]
  grind

private theorem children_unique {paths : List (List S)} (h : paths.Nodup) (p : List S) :
    ((children paths p).map Mount.slot).Nodup := by
  induction paths with
  | nil => simp [children]
  | cons q qs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp h
    unfold children
    rw [List.filterMap_cons]
    cases hit : link p q with
    | none => exact ih unique
    | some m =>
      refine List.nodup_cons.mpr ⟨?_,ih unique⟩
      rintro mem
      obtain ⟨n,hn,eq⟩ := List.mem_map.mp mem
      obtain ⟨inside,same⟩ := (mem_children qs p n).mp hn
      rw [same,eq,← ((link_iff ..).mp hit).1] at inside
      exact fresh inside

private def node (paths : List (List S)) (b : List S × Asset I D) :
    Part (List S) S (Asset I D) :=
  ⟨⟨b.1,b.2.intent,b.2⟩,children paths b.1⟩

/-- Build instances from path bindings without checking the catalog or the paths. -/
def Hierarchy.ofBindings (paths : List (List S)) (bs : List (List S × Asset I D)) :
    Hierarchy I S D :=
  bs.map (node paths)

/-- Read each instance path and source asset in the order stored in the hierarchy. -/
def Hierarchy.bindings (parts : Hierarchy I S D) :=
  parts.map fun p => (p.asset.id,p.asset.content)

theorem Hierarchy.bindings_ofBindings (paths : List (List S)) (bs : List (List S × Asset I D)) :
    (Hierarchy.ofBindings paths bs).bindings = bs := by
  unfold Hierarchy.bindings Hierarchy.ofBindings
  rw [List.map_map]
  exact List.map_id bs

theorem Hierarchy.ids_ofBindings (paths : List (List S)) (bs : List (List S × Asset I D)) :
    (Hierarchy.ofBindings paths bs).map (·.asset.id) = bs.map Prod.fst := by
  rw [Hierarchy.ofBindings,List.map_map]
  rfl

/-- Each generated link extends its parent path by the mounted slot. -/
theorem Hierarchy.links_ofBindings (paths : List (List S)) (bs : List (List S × Asset I D)) :
    ∀ p ∈ Hierarchy.ofBindings paths bs, ∀ m ∈ p.children, m.child = p.asset.id ++ [m.slot] := by
  rw [Hierarchy.ofBindings,List.forall_mem_map]
  intro b _ m hm
  exact ((mem_children paths b.1 m).mp hm).2

theorem Hierarchy.issues_ofBindings {paths : List (List S)} (closed : ClosedPaths paths)
    (unique : paths.Nodup) {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths) :
    Assembly.issues (Hierarchy.ofBindings paths bs) = [] := by
  unfold Hierarchy.ofBindings
  have ids : (bs.map (node paths)).map (·.asset.id) = paths := by
    exact (Hierarchy.ids_ofBindings paths bs).trans keys
  apply Assembly.issues_eq_nil_of_rank _ (fun p => paths.length - p.length)
  · rw [ids]; exact unique
  · simp only [List.forall_mem_map]
    exact fun b _ => children_unique unique b.1
  · rw [ids]
    simp only [List.forall_mem_map]
    exact fun b _ m hm => ((mem_children paths b.1 m).mp hm).1
  · intro p _
    have len := congrArg List.length ids
    simp only [List.length_map] at len ⊢
    omega
  · simp only [List.forall_mem_map]
    intro b _ m hm
    obtain ⟨mem,eq⟩ := (mem_children paths b.1 m).mp hm
    have lt := depth_bound closed mem
    change paths.length - m.child.length < paths.length - b.1.length
    rw [eq,List.length_append,List.length_singleton] at lt ⊢
    omega

private theorem find_node {paths : List (List S)} (unique : paths.Nodup)
    {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {b : List S × Asset I D} (mem : b ∈ bs) :
    Assembly.findPart (bs.map (node paths)) b.1 = some (node paths b) := by
  have ids : ((bs.map (node paths)).map (·.asset.id)).Nodup := by
    simpa [node,Function.comp_def,keys] using unique
  exact find_unique (fun x : Part (List S) S (Asset I D) => x.asset.id)
    ids (List.mem_map_of_mem mem)

private theorem step {paths : List (List S)} (unique : paths.Nodup)
    {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {p : List S} {s : S} (parent : p ∈ paths) (child : p ++ [s] ∈ paths) :
    Assembly.child (bs.map (node paths)) p s = some (p ++ [s]) := by
  rw [← keys] at parent
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp parent
  have mounted : (⟨s,b.1 ++ [s]⟩ : Mount S (List S)) ∈ children paths b.1 :=
    (mem_children ..).mpr ⟨child,rfl⟩
  have hit := find_unique Mount.slot (children_unique unique b.1) mounted
  unfold Assembly.child
  rw [find_node unique keys mem]
  simp [node,hit]

private theorem resolve_node {paths : List (List S)} (closed : ClosedPaths paths)
    (unique : paths.Nodup) {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {b : List S × Asset I D} (mem : b ∈ bs) :
    Assembly.resolve (bs.map (node paths)) [] b.1 = some (node paths b).asset := by
  have inside (i : Nat) (le : i ≤ b.1.length) : b.1.take i ∈ paths := by
    have h : b.1 ∈ paths := by rw [← keys]; exact List.mem_map_of_mem mem
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · simpa using h
    · exact closed.2 b.1 h i lt
  have walk (i : Nat) (le : i ≤ b.1.length) :
      (b.1.take i).foldlM (Assembly.child (bs.map (node paths))) [] = some (b.1.take i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt : i < b.1.length := le
      have next := inside (i+1) le
      rw [List.take_succ_eq_append_getElem lt] at next ⊢
      rw [List.foldlM_append,ih (Nat.le_of_lt lt)]
      simp [step unique keys (inside i (Nat.le_of_lt lt)) next]
  have reached := walk b.1.length (Nat.le_refl _)
  rw [List.take_length] at reached
  simp [Assembly.resolve,reached,find_node unique keys mem]

/-- Look up the original catalog entry at an instance path. -/
def Hierarchy.source (parts : Hierarchy I S D) (path : List S) : Option (Asset I D) :=
  (Assembly.resolve parts [] path).map Asset.content

namespace Hierarchy
variable {R : Type} (parts : Hierarchy I S D)

/-- Resolve each requested path once. The first list contains unresolved paths.
The second contains resolved bindings. Both preserve request order and duplicates. -/
def resolveSources (paths : List (List S)) : List (List S) × List (List S × Asset I D) :=
  paths.foldr (fun path acc =>
    match parts.source path with
    | none => (path :: acc.1,acc.2)
    | some a => (acc.1,(path,a) :: acc.2)) ([],[])

theorem resolveSources_eq (paths : List (List S)) :
    parts.resolveSources paths =
      (paths.filter (fun p => (parts.source p).isNone),
       paths.filterMap (fun p => (parts.source p).map (p,·))) := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    unfold resolveSources at *
    cases h : parts.source p <;> simp [ih,h]

/-- A complete result lists exactly the requested keys with their resolved sources. -/
theorem resolveSources_eq_iff (paths : List (List S)) (bs : List (List S × Asset I D)) :
    parts.resolveSources paths = ([],bs) ↔
      bs.map Prod.fst = paths ∧ ∀ b ∈ bs, parts.source b.1 = some b.2 := by
  induction paths generalizing bs with
  | nil => cases bs <;> simp [resolveSources]
  | cons p ps ih =>
    cases h : parts.source p with
    | none =>
      cases bs with
      | nil => simp [resolveSources,h]
      | cons b bs =>
        simp [resolveSources,h]
        grind
    | some a =>
      cases bs with
      | nil => simp [resolveSources,h]
      | cons b bs =>
        specialize ih bs
        simp only [resolveSources,List.foldr_cons,h,List.cons.injEq,
          List.map_cons,List.forall_mem_cons,Prod.ext_iff] at ih ⊢
        grind

/-- Read the catalog ID of an instance, even when a group uses a non-root anchor. -/
def sourceId (instanceId : List S) : Option I :=
  (Assembly.findPart parts instanceId).map fun p => p.asset.content.id

theorem sourceId_of_resolve {root path : List S} {a : Asset (List S) (Asset I D)}
    (hit : Assembly.resolve parts root path = some a) :
    parts.sourceId a.id = some a.content.id := by
  have eq := Assembly.resolve_append parts hit []
  rw [List.append_nil,hit] at eq
  unfold sourceId
  unfold Assembly.resolve at eq
  cases h : Assembly.findPart parts a.id with
  | none => simp [h] at eq
  | some p =>
    simp [h] at eq
    simp [eq]

end Hierarchy

private theorem lookup_binding {paths : List (List S)} {bs : List (List S × Asset I D)}
    {p : List S} {part : Part (List S) S (Asset I D)}
    (hit : Assembly.findPart (Hierarchy.ofBindings paths bs) p = some part) :
    ∃ b ∈ bs, b.1 = p ∧ node paths b = part := by
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  have same := List.find?_some hit
  exact ⟨b,m,eq_of_beq same,rfl⟩

private theorem walk_binding {paths : List (List S)} {bs : List (List S × Asset I D)}
    {root tail target : List S}
    (walk : tail.foldlM (Assembly.child (Hierarchy.ofBindings paths bs)) root = some target) :
    root ++ tail = target := by
  induction tail generalizing root with
  | nil => simpa using walk
  | cons s rest ih =>
    simp only [List.foldlM_cons,Option.bind_eq_bind,Assembly.child,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at walk
    obtain ⟨next,⟨part,found,m,hit,rfl⟩,more⟩ := walk
    obtain ⟨b,_,rfl,rfl⟩ := lookup_binding found
    have child := ((mem_children paths b.1 m).mp (List.mem_of_find?_eq_some hit)).2
    have same := List.find?_some hit
    have slot : m.slot = s := eq_of_beq same
    rw [← ih more,child,slot,List.append_assoc]
    rfl

theorem Hierarchy.binding_of_resolve {paths : List (List S)} {bs : List (List S × Asset I D)}
    {root tail : List S} {a : Asset (List S) (Asset I D)}
    (hit : Assembly.resolve (Hierarchy.ofBindings paths bs) root tail = some a) :
    ∃ b ∈ bs, root ++ tail = b.1 ∧ a = ⟨b.1,b.2.intent,b.2⟩ := by
  simp only [Assembly.resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at hit
  obtain ⟨target,walk,part,found,rfl⟩ := hit
  obtain ⟨b,m,rfl,rfl⟩ := lookup_binding found
  exact ⟨b,m,walk_binding walk,rfl⟩

/-- Check that a path exists and all its direct child slots are permitted. -/
def Hierarchy.fitsMount (paths : List (List S)) (p : List S) (allowed : Option (List S)) :=
  paths.contains p && match allowed with
    | none => true
    | some slots => (children paths p).all fun m => slots.contains m.slot

theorem Hierarchy.fitsMount_of_lookup {paths : List (List S)}
    {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {root tail : List S} {part : Part (List S) S (Asset I D)} {slots : Option (List S)}
    (found : (tail.foldlM (Hierarchy.ofBindings paths bs).child root).bind
      (Hierarchy.ofBindings paths bs).findPart = some part)
    (allowed : ∀ xs, slots = some xs → ∀ m ∈ part.children, m.slot ∈ xs) :
    Hierarchy.fitsMount paths (root ++ tail) slots := by
  obtain ⟨target,walk,hit⟩ := Option.bind_eq_some_iff.mp found
  rw [walk_binding walk]
  obtain ⟨b,m,rfl,rfl⟩ := lookup_binding hit
  have mem : b.1 ∈ paths := by rw [← keys]; exact List.mem_map_of_mem m
  unfold Hierarchy.fitsMount
  simp only [List.contains_iff_mem,mem,Bool.and_eq_true,true_and]
  cases h : slots with
  | none => rfl
  | some slots => exact List.all_eq_true.mpr fun c mc =>
      List.contains_iff_mem.mpr (allowed slots h c mc)

/-- In a closed layout, a binding resolves from any ancestor on its path. -/
theorem Hierarchy.resolve_binding {paths : List (List S)} (closed : ClosedPaths paths)
    (unique : paths.Nodup) {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {b : List S × Asset I D} (mem : b ∈ bs) {root tail : List S} (eq : root ++ tail = b.1) :
    Assembly.resolve (Hierarchy.ofBindings paths bs) root tail =
      some ⟨b.1,b.2.intent,b.2⟩ := by
  have target : b.1 ∈ paths := by rw [← keys]; exact List.mem_map_of_mem mem
  have parent : root ∈ paths := by
    rw [← eq] at target
    cases tail with
    | nil => simpa using target
    | cons s rest =>
      have h := closed.2 _ target root.length (by simp)
      simpa using h
  rw [← keys] at parent
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp parent
  have found : Assembly.resolve (Hierarchy.ofBindings paths bs) [] a.1 =
      some (node paths a).asset := resolve_node closed unique keys ha
  have full := Assembly.resolve_append _ found tail
  rw [eq] at full
  exact full.symm.trans (resolve_node closed unique keys mem)

/-- A unique closed layout preserves the source at every supplied binding. -/
theorem Hierarchy.source_of_binding {paths : List (List S)} (closed : ClosedPaths paths)
    (unique : paths.Nodup) {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    {b : List S × Asset I D} (mem : b ∈ bs) :
    (Hierarchy.ofBindings paths bs).source b.1 = some b.2 := by
  rw [Hierarchy.ofBindings,Hierarchy.source,resolve_node closed unique keys mem]
  rfl

/-- Lookup in a closed layout with unique paths recovers exactly the supplied bindings. -/
theorem Hierarchy.source_ofBindings_iff {paths : List (List S)} (closed : ClosedPaths paths)
    (unique : paths.Nodup) {bs : List (List S × Asset I D)} (keys : bs.map Prod.fst = paths)
    (path : List S) (asset : Asset I D) :
    (Hierarchy.ofBindings paths bs).source path = some asset ↔ (path,asset) ∈ bs := by
  constructor
  · intro hit
    obtain ⟨a,resolved,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨⟨p,src⟩,mem,eq,rfl⟩ := Hierarchy.binding_of_resolve resolved
    change path = p at eq
    subst p
    exact mem
  · exact fun mem => Hierarchy.source_of_binding closed unique keys (b := (path,asset)) mem

end Gamelib.AssetPlan
