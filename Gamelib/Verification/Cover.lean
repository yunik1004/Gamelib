import Gamelib.Physics.Sweep

namespace Gamelib.Cover
variable {C I : Type} [DecidableEq C]

/-- Each footprint lists occupied cells in the caller's coordinate space. -/
def exactFit (board : List C) (placements : List (List C)) : Bool :=
  decide (board.Nodup ∧ board.Perm placements.flatten)

theorem exactFit_iff (board : List C) (ps : List (List C)) :
    exactFit board ps = true ↔ board.Nodup ∧ ps.flatten.Nodup ∧
      ∀ c, c ∈ board ↔ c ∈ ps.flatten := by
  simp only [exactFit,decide_eq_true_eq]
  constructor
  · rintro ⟨nd,h⟩
    exact ⟨nd,h.nodup nd,fun _ => h.mem_iff⟩
  · rintro ⟨nd,nd',h⟩
    exact ⟨nd,(List.perm_ext_iff_of_nodup nd nd').mpr h⟩

private def remove (board : List C) : List C → Option (List C)
  | [] => some board
  | c::cs => if c ∈ board then remove (board.erase c) cs else none

private theorem remove_iff (board cells rest : List C) :
    (∃ left, remove board cells = some left ∧ left.Perm rest) ↔ board.Perm (cells ++ rest) := by
  induction cells generalizing board with
  | nil => simp [remove]
  | cons c cs ih =>
    simp only [remove,List.cons_append]
    split
    · rename_i h
      rw [ih,← List.perm_cons c]
      exact ⟨(List.perm_cons_erase h).trans, (List.perm_cons_erase h).symm.trans⟩
    · rename_i h
      exact iff_of_false (by simp) (fun hp => h (hp.mem_iff.mpr (by simp)))

variable (allowed : I → List (List C))

private def search (board : List C) : List I → List (List (List C))
  | [] => if board.isEmpty then [[]] else []
  | i::is => (allowed i).eraseDups.flatMap fun cells =>
    if cells.isEmpty then [] else
    match remove board cells with
    | none => []
    | some left => (search left is).map (cells :: ·)

/-- Results follow item order. Every item occupies a nonempty allowed footprint. -/
def solve (board : List C) (items : List I) :=
  if board.Nodup then search allowed board items else []

def legal : List I → List (List C) → Prop
  | [],[] => True
  | i::is,p::ps => p ≠ [] ∧ p ∈ allowed i ∧ legal is ps
  | _,_ => False

private theorem search_iff (board : List C) (items : List I) (ps : List (List C)) :
    ps ∈ search allowed board items ↔ legal allowed items ps ∧ board.Perm ps.flatten := by
  induction items generalizing board ps with
  | nil => cases ps <;> cases board <;> simp [search,legal]
  | cons i is ih =>
    rw [search,List.mem_flatMap]
    constructor
    · rintro ⟨p,hp,h⟩
      split at h
      · simp at h
      · rename_i ne
        split at h
        · simp at h
        · rename_i left eq
          obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp h
          obtain ⟨valid,perm⟩ := (ih left tail).mp ht
          exact ⟨⟨by simpa using ne,by simpa using hp,valid⟩,
            (remove_iff board p tail.flatten).mp ⟨left,eq,perm⟩⟩
    · cases ps with
      | nil => simp [legal]
      | cons p tail =>
        rintro ⟨⟨ne,hp,valid⟩,perm⟩
        obtain ⟨left,eq,h⟩ := (remove_iff board p tail.flatten).mpr perm
        refine ⟨p,by simpa using hp,?_⟩
        simp [ne,eq,ih,valid,h]

theorem solve_iff (board : List C) (items : List I) (ps : List (List C)) :
    ps ∈ solve allowed board items ↔ legal allowed items ps ∧ exactFit board ps = true := by
  by_cases h : board.Nodup <;> simp [solve,h,search_iff,exactFit]

open Motion in
/-- Translate a shape at each supplied pivot after a quarter-turn rotation. -/
def placements (board pivots : List Point) (turns : List Rotation) (shape : List Point) :=
  let before := fun (a b : Point) => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  let candidates := pivots.flatMap fun p => turns.map fun r =>
    (shape.map (Frame.world ⟨p,r⟩)).mergeSort before
  (candidates.filter fun cells =>
    !cells.isEmpty && cells.Nodup && cells.all board.contains).eraseDups

end Gamelib.Cover
