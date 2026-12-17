import Gamelib.Presentation.Assembly.Basic
import Gamelib.Core.Grouping.Memo

/-! Fold paths and reuse a catalog index for repeated lookups. -/

namespace Gamelib

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (a : Assembly I S D)

/-- Follow a single placement from the root through every slot, including
both endpoints. Like resolve, this uses the first match at each step. -/
def lineage (root : I) : List S → Option (List (Asset I D))
  | [] => (a.findPart root).map fun p => [p.asset]
  | slot :: rest => do
    let p ← a.findPart root
    let m ← p.children.find? fun m => m.slot == slot
    (lineage m.child rest).map (p.asset :: ·)

private theorem resolve_cons (root : I) (slot : S) (rest : List S) :
    a.resolve root (slot :: rest) = (a.child root slot).bind fun id => a.resolve id rest := by
  simp [resolve,List.foldlM_cons,Option.bind_assoc]

theorem lineage_isSome (root : I) (path : List S) :
    (a.lineage root path).isSome = (a.resolve root path).isSome := by
  induction path generalizing root with
  | nil => cases part : a.findPart root <;> simp [lineage,resolve,part]
  | cons slot rest ih =>
    rw [lineage,resolve_cons]
    cases part : a.findPart root with
    | none => simp [child,part]
    | some p =>
      cases link : p.children.find? (fun m => m.slot == slot) <;>
        simp [child,part,link,ih]

theorem lineage_spec {root : I} {path : List S} {chain : List (Asset I D)}
    (found : a.lineage root path = some chain) :
    chain.length = path.length + 1 ∧
    ∀ i, i ≤ path.length → chain[i]? = a.resolve root (path.take i) := by
  induction path generalizing root chain with
  | nil =>
    obtain ⟨p,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    simp [resolve,hit]
  | cons slot rest ih =>
    rw [lineage] at found
    obtain ⟨p,hit,next⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨m,link,tail⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨xs,run,eq⟩ := Option.map_eq_some_iff.mp tail
    cases eq
    obtain ⟨len,atIndex⟩ := ih run
    refine ⟨by simp [len],?_⟩
    rintro (_|i) le
    · simp [resolve,hit]
    · simp only [List.take_succ_cons,List.getElem?_cons_succ,resolve_cons]
      simpa [child,hit,link] using atIndex i (by simpa using le)

/-- A catalog lookup that pairs each part with its own slot table. -/
structure Index (I S D : Type) where
  private mk ::
  private lookup : I → Option (Part I S D × (S → Option (Mount S I)))

/-- Look up parts and slots in list order without building hash tables. -/
def linearIndex : Index I S D :=
  ⟨fun id => (a.findPart id).map fun p =>
    (p, fun slot => p.children.find? fun m => m.slot == slot)⟩

def Index.foldPath {B : Type} (idx : Index I S D) (step : B → Asset I D → B)
    (init : B) (root : I) : List S → Except (PathFailure I S) (B × Part I S D)
  | [] =>
    match idx.lookup root with
    | none => .error (.missingPart root)
    | some (p,_) => .ok (step init p.asset,p)
  | slot :: rest =>
    match idx.lookup root with
    | none => .error (.missingPart root)
    | some (p,child) =>
      match child slot with
      | none => .error (.missingSlot root slot)
      | some m => Index.foldPath idx step (step init p.asset) m.child rest

/-- Process the root and each successive placement in slot order.
Return the accumulator and terminal part, or the first missing part or slot.
The path bounds the walk. Validate the whole catalog separately with issues. -/
def foldPath {B : Type} (step : B → Asset I D → B) (init : B) (root : I) (path : List S) :=
  a.linearIndex.foldPath step init root path

private theorem foldPath_nil {B : Type} (step : B → Asset I D → B) (init : B) (root : I) :
    a.foldPath step init root [] =
      match a.findPart root with
      | none => .error (.missingPart root)
      | some p => .ok (step init p.asset,p) := by
  rw [foldPath,Index.foldPath]
  simp only [linearIndex]
  cases a.findPart root <;> rfl

private theorem foldPath_cons {B : Type} (step : B → Asset I D → B) (init : B)
    (root : I) (slot : S) (rest : List S) :
    a.foldPath step init root (slot :: rest) =
      match a.findPart root with
      | none => .error (.missingPart root)
      | some p =>
        match p.children.find? (fun m => m.slot == slot) with
        | none => .error (.missingSlot root slot)
        | some m => a.foldPath step (step init p.asset) m.child rest := by
  rw [foldPath,Index.foldPath]
  simp only [linearIndex]
  cases a.findPart root <;> rfl

theorem foldPath_value {B : Type} (step : B → Asset I D → B) (init : B)
    (root : I) (path : List S) :
    (a.foldPath step init root path).toOption.map Prod.fst =
      (a.lineage root path).map (fun chain => chain.foldl step init) := by
  induction path generalizing init root with
  | nil => rw [foldPath_nil,lineage]; cases a.findPart root <;> rfl
  | cons slot rest ih =>
    rw [foldPath_cons,lineage]
    cases a.findPart root with
    | none => rfl
    | some p =>
      simp only [bind,Option.bind]
      cases p.children.find? (fun m => m.slot == slot) with
      | none => rfl
      | some m => simp [ih,Function.comp_def]

theorem foldPath_part {B : Type} (step : B → Asset I D → B) (init : B)
    (root : I) (path : List S) :
    (a.foldPath step init root path).toOption.map Prod.snd =
      (path.foldlM a.child root).bind a.findPart := by
  induction path generalizing init root with
  | nil => rw [foldPath_nil]; simp; cases a.findPart root <;> rfl
  | cons slot rest ih =>
    rw [foldPath_cons,List.foldlM_cons]
    cases part : a.findPart root with
    | none => simp [child,part,Except.toOption]
    | some p =>
      simp only [child,part,bind,Option.bind]
      cases p.children.find? (fun m => m.slot == slot) with
      | none => rfl
      | some m => exact ih _ _

theorem foldPath_resolve {B : Type} (step : B → Asset I D → B) (init : B)
    (root : I) (path : List S) :
    (a.foldPath step init root path).toOption.map (fun result => result.2.asset) =
      a.resolve root path := by
  rw [← Function.comp_def (f := Part.asset) (g := Prod.snd),← Option.map_map,foldPath_part]
  unfold resolve
  cases path.foldlM a.child root with
  | none => rfl
  | some id => simp only [bind,Option.bind]; cases a.findPart id <;> rfl

/-- Changing the measurement cannot change which path error is reported. -/
theorem foldPath_error_iff {B C : Type} (step : B → Asset I D → B) (init : B)
    (other : C → Asset I D → C) (seed : C) (root : I) (path : List S)
    (failure : PathFailure I S) :
    a.foldPath step init root path = .error failure ↔
      a.foldPath other seed root path = .error failure := by
  induction path generalizing root init seed with
  | nil => rw [foldPath_nil,foldPath_nil]; cases a.findPart root <;> simp
  | cons slot rest ih =>
    rw [foldPath_cons,foldPath_cons]
    cases a.findPart root with
    | none => simp
    | some p =>
      simp only
      cases p.children.find? (fun m => m.slot == slot) with
      | none => simp
      | some m => exact ih _ _ _

namespace Internal

def firstTable {K V W : Type} [DecidableEq K] [Hashable K]
    (key : V → K) (value : V → W) (rows : List V) : Std.HashMap K W :=
  firstByKey key value rows

theorem firstTable_eq {K V W : Type} [DecidableEq K] [Hashable K]
    (key : V → K) (value : V → W) (rows : List V) (k : K) :
    (firstTable key value rows)[k]? = (rows.find? (fun row => key row == k)).map value :=
  firstByKey_eq key value rows k

end Internal

open Internal

/-- Build a slot table on the first occurrence of each part ID.
Later copies cannot add slots. Repeated slots use the first child. -/
def index [Hashable I] [Hashable S] : Index I S D :=
  let entry := fun p : Part I S D =>
    let slots := firstTable Mount.slot id p.children
    (p, fun slot => slots[slot]?)
  let table := Grouping.Internal.buildFirst (fun p => p.asset.id) entry a
  ⟨fun i => table[i]?⟩

theorem index_eq_linearIndex [Hashable I] [Hashable S] : a.index = a.linearIndex := by
  unfold index linearIndex
  simp only [Grouping.Internal.buildFirst_eq,firstTable,firstByKey_eq,Option.map_id,findPart,id_eq]

def Index.findPart (idx : Index I S D) (i : I) :=
  (idx.lookup i).map Prod.fst

def Index.child (idx : Index I S D) (i : I) (slot : S) : Option I := do
  let (_,slots) ← idx.lookup i
  let m ← slots slot
  return m.child

def Index.resolve (idx : Index I S D) (root : I) (path : List S) :=
  (idx.foldPath (fun _ _ => ()) () root path).toOption.map (fun result => result.2.asset)

section
variable [Hashable I] [Hashable S]

@[simp] theorem index_findPart (i : I) : a.index.findPart i = a.findPart i := by
  rw [index_eq_linearIndex]
  simp [Index.findPart,linearIndex,Function.comp_def]

@[simp] theorem index_child (i : I) (slot : S) : a.index.child i slot = a.child i slot := by
  rw [index_eq_linearIndex]
  simp only [Index.child,linearIndex,child]
  cases a.findPart i <;> rfl

@[simp] theorem index_foldPath {B : Type} (step : B → Asset I D → B) (init : B)
    (root : I) (path : List S) :
    a.index.foldPath step init root path = a.foldPath step init root path := by
  rw [index_eq_linearIndex]
  rfl

@[simp] theorem index_resolve (root : I) (path : List S) :
    a.index.resolve root path = a.resolve root path := by
  rw [Index.resolve,index_foldPath,foldPath_resolve]

end

/-- Return the assets from the root through the final slot, or the first
missing part or slot. An empty path still requires the root. -/
def Index.inspectChain (idx : Index I S D) (root : I) (path : List S) :=
  (idx.foldPath (fun rev item => item :: rev) [] root path).map fun pair => pair.1.reverse

private theorem linearIndex_inspectChain (root : I) (path : List S) :
    (a.linearIndex.inspectChain root path).toOption = a.lineage root path := by
  have eq := congrArg (Option.map List.reverse)
    (a.foldPath_value (fun rev item => item :: rev) [] root path)
  unfold Index.inspectChain
  unfold foldPath at eq
  cases h : a.linearIndex.foldPath (fun rev item => item :: rev) [] root path <;>
    simpa [h,Except.toOption,Except.map,Function.comp_def] using eq

/-- Follow a path in list order and identify the first broken link. -/
def inspectChain (root : I) (path : List S) :=
  a.linearIndex.inspectChain root path

@[simp] theorem index_inspectChain [Hashable I] [Hashable S] (root : I) (path : List S) :
    a.index.inspectChain root path = a.inspectChain root path := by
  rw [index_eq_linearIndex,inspectChain]

@[simp] theorem inspectChain_toOption (root : I) (path : List S) :
    (a.inspectChain root path).toOption = a.lineage root path :=
  a.linearIndex_inspectChain root path

theorem inspectChain_error_iff {B : Type} (step : B → Asset I D → B) (init : B)
    (root : I) (path : List S) (failure : PathFailure I S) :
    a.inspectChain root path = .error failure ↔ a.foldPath step init root path = .error failure := by
  rw [a.foldPath_error_iff step init (fun rev item => item :: rev) []]
  unfold inspectChain Index.inspectChain foldPath
  cases a.linearIndex.foldPath (fun rev item => item :: rev) [] root path <;> simp [Except.map]

def Index.lineage (idx : Index I S D) (root : I) (path : List S) :=
  (idx.inspectChain root path).toOption

@[simp] theorem index_lineage [Hashable I] [Hashable S] (root : I) (path : List S) :
    a.index.lineage root path = a.lineage root path := by
  rw [index_eq_linearIndex]
  exact a.linearIndex_inspectChain root path

private def pathAssets (root : I) (path : List S) :=
  (a.linearIndex.inspectChain root path).toOption

@[csimp] private theorem lineage_fast : @lineage = @pathAssets := by
  funext I S D eqI eqS a root path
  exact (a.linearIndex_inspectChain root path).symm

variable (edit : I → D → D)

/-- Apply a payload edit on lookup while retaining both hash tables. -/
def Index.mapContent (idx : Index I S D) (f : I → D → D) : Index I S D :=
  ⟨fun i => (idx.lookup i).map fun (p,slots) =>
    ({p with asset := {p.asset with content := f p.asset.id p.asset.content}},slots)⟩

@[simp] theorem index_mapContent [Hashable I] [Hashable S] :
    a.index.mapContent edit = (a.mapContent edit).index := by
  rw [index_eq_linearIndex,index_eq_linearIndex]
  simp only [linearIndex,Index.mapContent,findPart_mapContent,Option.map_map,Function.comp_def]

end Assembly

end Gamelib
