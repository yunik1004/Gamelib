import Gamelib.Core.Foundation.Lists

/-! Track observations and the distinct secrets still consistent with them. -/

namespace Gamelib.Disclosure

variable {S T P H : Type} [BEq P] [DecidableEq H]
variable (observe : T → S → P) (secret : S → H) (cases : List S)

/-- Observations in the order in which the player receives them. -/
def observations (steps : List T) (s : S) := steps.map fun t => observe t s

/-- Compare observations until the first mismatch. -/
def sameHistory (steps : List T) (s actual : S) :=
  steps.all fun t => observe t s == observe t actual

theorem sameHistory_eq (steps : List T) (s actual : S) :
    sameHistory observe steps s actual =
      (observations observe steps s == observations observe steps actual) := by
  induction steps with
  | nil => rfl
  | cons t ts ih =>
    simp only [sameHistory,observations,List.all_cons,List.map_cons,List.cons_beq_cons] at ih ⊢
    rw [ih]

/-- Distinct secret values compatible with the observed history of one scenario. -/
def possible (steps : List T) (actual : S) : List H :=
  ((cases.filter (fun s => sameHistory observe steps s actual)).map secret).eraseDups

variable [LawfulBEq P]

theorem mem_possible_iff (steps : List T) (actual : S) (h : H) :
    h ∈ possible observe secret cases steps actual ↔
      ∃ s ∈ cases, (∀ t ∈ steps, observe t s = observe t actual) ∧ secret s = h := by
  simp only [possible,sameHistory_eq,observations,List.mem_eraseDups,List.mem_map,List.mem_filter,
    beq_iff_eq,List.map_inj_left,and_assoc]

theorem possible_subset {early late : List T} (sub : early ⊆ late) (actual : S) :
    possible observe secret cases late actual ⊆ possible observe secret cases early actual := by
  intro h mem
  obtain ⟨s,inside,agree,eq⟩ := (mem_possible_iff _ _ _ _ _ _).mp mem
  exact (mem_possible_iff _ _ _ _ _ _).mpr ⟨s,inside,fun t m => agree t (sub m),eq⟩

end Gamelib.Disclosure
