import Gamelib.Presentation.Assembly.Basic

/-! Check duplicate IDs, occupied slots, missing children and cycles. -/

namespace Gamelib
namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (a : Assembly I S D)

namespace Internal

/-- Visit shared subassemblies once. Only ancestors of the current node form a cycle. -/
def visit (path : List I) (id : I) : Nat → List I → Except (List I) (List I)
  | 0, _ => .error (path.reverse ++ [id])
  | fuel+1, seen => do
    if seen.contains id then return seen
    if path.contains id then
      let cycle := path.takeWhile (· != id)
      throw (id :: cycle.reverse ++ [id])
    let some p := a.findPart id | return seen
    let done ← p.children.foldlM (fun acc m => visit (id::path) m.child fuel acc) seen
    return id :: done

end Internal

def issues : List (AssetIssue I S) :=
  let ids := a.map (·.asset.id)
  let duplicates := (ids.eraseDups.filter (fun i => ids.count i > 1)).map AssetIssue.duplicate
  let links := a.flatMap fun p =>
    let slots := p.children.map Mount.slot
    let used := (slots.eraseDups.filter fun s => slots.count s > 1).map
      (AssetIssue.occupied p.asset.id)
    used ++ p.children.filterMap fun m =>
      if ids.contains m.child then none else some (.missing p.asset.id m.slot m.child)
  match ids.foldlM (fun seen i => Internal.visit a [] i (ids.length+1) seen) [] with
  | .ok _ => duplicates ++ links
  | .error path => duplicates ++ links ++ [.cycle path]

variable (edit : I → D → D)

omit [DecidableEq S] in
private theorem visit_mapContent (fuel : Nat) (path : List I) (id : I) (seen : List I) :
    Internal.visit (a.mapContent edit) path id fuel seen = Internal.visit a path id fuel seen := by
  induction fuel generalizing path id seen with
  | zero => rfl
  | succ n ih =>
    rw [Internal.visit,Internal.visit,findPart_mapContent]
    have same : (fun acc (m : Mount S I) =>
        Internal.visit (a.mapContent edit) (id::path) m.child n acc) =
        (fun acc m => Internal.visit a (id::path) m.child n acc) := by
      funext acc m
      exact ih _ _ _
    cases a.findPart id <;> simp [same]

theorem issues_mapContent : (a.mapContent edit).issues = a.issues := by
  unfold issues
  simp only [visit_mapContent]
  simp only [mapContent,List.map_map,Function.comp_def,List.flatMap_map]

end Assembly
end Gamelib

namespace Gamelib.Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)

theorem ids_nodup (clean : parts.issues = []) : (parts.map (·.asset.id)).Nodup := by
  have empty : ((parts.map (·.asset.id)).eraseDups.filter
      (fun i => (parts.map (·.asset.id)).count i > 1)) = [] := by
    unfold issues at clean
    dsimp only at clean
    split at clean <;> simp only [List.append_eq_nil_iff,List.map_eq_nil_iff] at clean
    · exact clean.1
    · simp at clean
  rw [List.nodup_iff_count_of_mem]
  intro id mem
  have h := List.filter_eq_nil_iff.mp empty id (List.mem_eraseDups.mpr mem)
  have pos := List.count_pos_iff.mpr mem
  simp at h
  omega

/-- Each part of a valid assembly uses a slot at most once. -/
theorem slots_nodup (valid : parts.issues = []) (p : Part I S D) (mem : p ∈ parts) :
    (p.children.map Mount.slot).Nodup := by
  unfold issues at valid
  dsimp only at valid
  split at valid
  · simp only [List.append_eq_nil_iff,List.flatMap_eq_nil_iff,List.map_eq_nil_iff,
      List.filter_eq_nil_iff,List.mem_eraseDups] at valid
    rw [List.nodup_iff_count_of_mem]
    intro slot hs
    have bound := (valid.2 p mem).1 slot hs
    have pos := List.count_pos_iff.mpr hs
    simp at bound
    omega
  · simp at valid

omit [DecidableEq S] in
theorem findPart_of_mem (unique : (parts.map (·.asset.id)).Nodup)
    (p : Part I S D) (mem : p ∈ parts) : parts.findPart p.asset.id = some p := by
  induction parts with
  | nil => contradiction
  | cons q qs ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [findPart]
    · have ne : q.asset.id ≠ p.asset.id := fun eq =>
        unique.1 (eq.symm ▸ List.mem_map_of_mem (f := fun r => r.asset.id) tail)
      simpa [findPart,ne] using ih unique.2 tail

private theorem fold_ok {A B E : Type} (f : B → A → Except E B) (xs : List A)
    (step : ∀ x ∈ xs, ∀ b, ∃ c, f b x = .ok c) (start : B) :
    ∃ result, xs.foldlM f start = .ok result := by
  induction xs generalizing start with
  | nil => exact ⟨start,rfl⟩
  | cons x xs ih =>
    obtain ⟨c,hit⟩ := step x (by simp) start
    rw [List.foldlM_cons,hit]
    exact ih (fun y m => step y (List.mem_cons_of_mem _ m)) c

omit [DecidableEq S] in
private theorem visit_rank (rank : I → Nat)
    (down : ∀ p ∈ parts, ∀ m ∈ p.children, rank m.child < rank p.asset.id)
    (fuel : Nat) (path : List I) (id : I) (seen : List I)
    (lt : rank id < fuel) (anc : ∀ x ∈ path, rank id < rank x) :
    ∃ result, Internal.visit parts path id fuel seen = .ok result := by
  induction fuel generalizing path id seen with
  | zero => omega
  | succ fuel ih =>
    have fresh : id ∉ path := fun m => (Nat.lt_irrefl _) (anc id m)
    rw [Internal.visit]
    cases h : seen.contains id with
    | true => exact ⟨seen,rfl⟩
    | false =>
      have absent : path.contains id = false := by simp [fresh]
      rw [absent]
      cases hit : parts.findPart id with
      | none => exact ⟨seen,rfl⟩
      | some p =>
        have mem := List.mem_of_find?_eq_some hit
        have matched := List.find?_some hit
        have same : p.asset.id = id := beq_iff_eq.mp matched
        have step (m : Mount S I) (hm : m ∈ p.children) (b : List I) :
            ∃ c, Internal.visit parts (id :: path) m.child fuel b = .ok c := by
          have below := down p mem m hm
          rw [same] at below
          apply ih _ _ _ (by omega)
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact below
          · exact Nat.lt_trans below (anc _ hx)
        obtain ⟨result,ok⟩ := fold_ok
          (fun b m => Internal.visit parts (id :: path) m.child fuel b) p.children step seen
        refine ⟨id :: result,?_⟩
        simp [ok]
        rfl

/-- A decreasing rank rules out cycles. The rank bound ensures that the
structural check has enough fuel for every path. -/
theorem issues_eq_nil_of_rank (rank : I → Nat)
    (unique : (parts.map (·.asset.id)).Nodup)
    (slots : ∀ p ∈ parts, (p.children.map Mount.slot).Nodup)
    (present : ∀ p ∈ parts, ∀ m ∈ p.children, m.child ∈ parts.map (·.asset.id))
    (bounded : ∀ p ∈ parts, rank p.asset.id ≤ parts.length)
    (down : ∀ p ∈ parts, ∀ m ∈ p.children, rank m.child < rank p.asset.id) :
    parts.issues = [] := by
  let ids := parts.map (·.asset.id)
  have step (i : I) (hi : i ∈ ids) (seen : List I) :
      ∃ result, Internal.visit parts [] i (ids.length+1) seen = .ok result := by
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hi
    exact parts.visit_rank rank down _ _ _ _ (by simpa [ids] using Nat.lt_succ_of_le (bounded p m)) (by simp)
  obtain ⟨result,ok⟩ := fold_ok (fun b i => Internal.visit parts [] i (ids.length+1) b) ids step []
  unfold issues
  dsimp only
  rw [ok]
  simp only [List.append_eq_nil_iff,List.map_eq_nil_iff,List.filter_eq_nil_iff,
    List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff,List.mem_eraseDups]
  constructor
  · intro i mem
    simp [unique.count_of_mem mem]
  · intro p mem
    constructor
    · intro s hs
      simp [(slots p mem).count_of_mem hs]
    · intro m hm
      simp [present p mem m hm]

end Gamelib.Assembly
