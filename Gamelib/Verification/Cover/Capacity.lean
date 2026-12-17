import Gamelib.Verification.Cover.Basic

namespace Gamelib.Cover
variable {C I : Type} [DecidableEq C]

variable (allowed : I → List (List C))

/-- A necessary capacity check. Different items can still compete for the same cells. -/
inductive CapacityIssue (I : Type) where
  | stranded (item : I)
  | tooSmall (minimum available : Nat)
  | uncovered (maximum required : Nat)
  deriving Repr, DecidableEq

/-- Nonempty footprints that fit on this board, in declaration order. -/
def choicesOn (board : List C) (i : I) :=
  (allowed i).filter fun p => !p.isEmpty && (removeCells? board p).isSome

private def bounds (board : List C) (spare : C → Bool) :
    List I → Except (CapacityIssue I) (Nat × Nat × List C)
  | [] => .ok (0,0,[])
  | i :: rest =>
    let choices := choicesOn allowed board i
    match choices with
    | [] => .error (.stranded i)
    | p :: ps => do
      let (lo,hi,candidates) ← bounds board spare rest
      let sizes := (p :: ps).map List.length
      let hits := (p :: ps).map fun cells => (cells.filter (fun c => !spare c)).length
      return (sizes.min (by simp [sizes]) + lo,hits.max (by simp [hits]) + hi,
        (p :: ps).flatten ++ candidates)

private def inspect (tight : Bool) (board : List C) (items : List I) (spare : C → Bool) :
    Option (CapacityIssue I) :=
  match bounds allowed board spare items with
  | .error issue => some issue
  | .ok (lo,hi,candidates) =>
    let required := (board.filter fun c => !spare c).length
    let usable := if tight then board.filter candidates.contains else board
    let maximum := if tight then min hi (usable.filter fun c => !spare c).length else hi
    if usable.length < lo then some (.tooSmall lo usable.length)
    else if maximum < required then some (.uncovered maximum required)
    else none

/-- Compare individual footprint sizes and coverage with the whole board. -/
def capacityIssue (board : List C) (items : List I) (spare : C → Bool := fun _ => true) :=
  inspect allowed false board items spare

/-- Restrict space and coverage to cells reachable by at least one valid footprint. -/
def reachableIssue (board : List C) (items : List I) (spare : C → Bool := fun _ => true) :=
  inspect allowed true board items spare

private theorem within_bounds (board : List C) (spare : C → Bool)
    (items : List I) (ps : List (List C)) (valid : legal allowed items ps)
    (fits : ∀ cells ∈ ps, (removeCells? board cells).isSome) :
    ∃ lo hi candidates, bounds allowed board spare items = .ok (lo,hi,candidates) ∧ lo ≤ ps.flatten.length ∧
      (ps.flatten.filter (fun c => !spare c)).length ≤ hi ∧ ps.flatten ⊆ candidates := by
  induction items generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨0,0,[],rfl,Nat.le_refl _,Nat.le_refl _,List.Subset.refl _⟩
    | cons => contradiction
  | cons i rest ih =>
    cases ps with
    | nil => contradiction
    | cons cells tail =>
      obtain ⟨ne,mem,next⟩ := valid
      obtain ⟨lo,hi,candidates,eq,lower,upper,sub⟩ := ih tail next (fun c m => fits c (by simp [m]))
      have hit : cells ∈ (allowed i).filter (fun p => !p.isEmpty && (removeCells? board p).isSome) :=
        List.mem_filter.mpr ⟨mem,by simp [ne,fits cells (by simp)]⟩
      rw [bounds,choicesOn]
      generalize h : List.filter _ _ = choices
      rw [h] at hit
      cases choices with
      | nil => contradiction
      | cons p ps =>
        let req := fun cells : List C => (cells.filter (fun c => !spare c)).length
        have low := List.min_le_of_mem (List.mem_map_of_mem (f := List.length) hit)
        have high := List.le_max_of_mem (List.mem_map_of_mem (f := req) hit)
        rw [eq]
        refine ⟨_,_,_,rfl,?_,?_,?_⟩
        · rw [List.flatten_cons,List.length_append]
          exact Nat.add_le_add low lower
        · rw [List.flatten_cons,List.filter_append,List.length_append]
          exact Nat.add_le_add high upper
        · intro c mem
          rcases List.mem_append.mp mem with here | later
          · exact List.mem_append_left _ (List.mem_flatten.mpr ⟨cells,hit,here⟩)
          · exact List.mem_append_right _ (sub later)

theorem removable (board : List C) (ps : List (List C)) (free : List C)
    (perm : board.Perm (ps.flatten ++ free)) :
    ∀ cells ∈ ps, (removeCells? board cells).isSome := by
  intro cells mem
  obtain ⟨before,after,rfl⟩ := List.append_of_mem mem
  rw [List.flatten_append,List.flatten_cons,← List.append_assoc] at perm
  have rearrange : board.Perm (cells ++ (before.flatten ++ after.flatten ++ free)) := by
    apply perm.trans
    simp only [List.append_assoc]
    rw [← List.append_assoc,← List.append_assoc cells]
    exact List.Perm.append_right _ List.perm_append_comm
  obtain ⟨_,ok,_⟩ := (removeCells_iff _ _ _).mpr rearrange
  exact Option.isSome_iff_exists.mpr ⟨_,ok⟩

private theorem capacity_ok (tight : Bool) (board : List C) (items : List I) (ps : List (List C))
    (spare : C → Bool) (free : List C) (valid : legal allowed items ps)
    (perm : board.Perm (ps.flatten ++ free)) (unused : free.all spare) :
    inspect allowed tight board items spare = none := by
  have fits := removable board ps free perm
  obtain ⟨lo,hi,candidates,eq,lower,upper,sub⟩ := within_bounds allowed board spare items ps valid fits
  have len := perm.length_eq
  rw [List.length_append] at len
  have required := (perm.filter (fun c => !spare c)).length_eq
  have empty : free.filter (fun c => !spare c) = [] :=
    List.filter_eq_nil_iff.mpr fun c m => by simp [List.all_eq_true.mp unused c m]
  rw [List.filter_append,empty,List.append_nil] at required
  have used : ps.flatten.filter candidates.contains = ps.flatten :=
    List.filter_eq_self.mpr fun c mem => List.contains_iff_mem.mpr (sub mem)
  have reachable := perm.filter candidates.contains
  rw [List.filter_append,used] at reachable
  have size := reachable.length_eq
  rw [List.length_append] at size
  have hits := (reachable.filter (fun c => !spare c)).length_eq
  rw [List.filter_append,List.length_append] at hits
  cases tight <;> simp only [inspect,eq,Bool.false_eq_true,↓reduceIte] <;>
    (repeat' split) <;> first | rfl | omega

theorem reachableIssue_none (board : List C) (items : List I) (ps : List (List C))
    (spare : C → Bool) (free : List C) (valid : legal allowed items ps)
    (perm : board.Perm (ps.flatten ++ free)) (unused : free.all spare) :
    reachableIssue allowed board items spare = none :=
  capacity_ok allowed true board items ps spare free valid perm unused

variable (spare : C → Bool)

theorem capacityIssue_sound (board : List C) (items : List I)
    (blocked : (capacityIssue allowed board items spare).isSome) :
    ∀ r, ¬ Fits allowed spare board items r := by
  rintro r ⟨_,valid,perm,yes⟩
  have ok := capacity_ok allowed false board items r.footprints spare r.free valid perm yes
  simp [capacityIssue,ok] at blocked

theorem reachableIssue_sound (board : List C) (items : List I)
    (blocked : (reachableIssue allowed board items spare).isSome) :
    ∀ r, ¬ Fits allowed spare board items r := by
  rintro r ⟨_,valid,perm,yes⟩
  have ok := capacity_ok allowed true board items r.footprints spare r.free valid perm yes
  simp [reachableIssue,ok] at blocked

/-- Board cells used by at least one individually valid footprint, in board order. -/
def candidateCells (board : List C) (items : List I) : List C :=
  let cells := items.flatMap fun i =>
    ((allowed i).filter fun p => (removeCells? board p).isSome).flatten
  board.filter cells.contains

theorem mem_candidateCells_iff (board : List C) (items : List I) (c : C) :
    c ∈ candidateCells allowed board items ↔
      ∃ i ∈ items, ∃ p ∈ allowed i, c ∈ p ∧ ∃ rest, board.Perm (p ++ rest) := by
  simp only [candidateCells,List.mem_filter,List.contains_iff_mem,List.mem_flatMap,
    List.mem_flatten,Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,i,hi,p,⟨hp,rest,h⟩,hc⟩
    exact ⟨i,hi,p,hp,hc,rest,(removeCells_iff _ _ _).mp ⟨rest,h,.refl _⟩⟩
  · rintro ⟨i,hi,p,hp,hc,rest,h⟩
    obtain ⟨left,hit,_⟩ := (removeCells_iff _ _ _).mpr h
    exact ⟨h.mem_iff.mpr (List.mem_append_left _ hc),i,hi,p,⟨hp,left,hit⟩,hc⟩

end Gamelib.Cover
