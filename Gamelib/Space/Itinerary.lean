import Gamelib.Space.Route

/-! Check each branch once and compose routes at shared endpoints. -/

namespace Gamelib.Network
variable {N : Type}

/-- Each path lists destinations through the exit. An empty path stays put. -/
structure Stage (N : Type) where
  exitNode : N
  alternatives : List (List N)
  deriving Repr, DecidableEq

/-- Pick one listed path per stage in order. -/
inductive Selection : List (Stage N) → List N → Prop where
  | nil : Selection [] []
  | cons {stage : Stage N} {rest : List (Stage N)} {path tail : List N}
      (member : path ∈ stage.alternatives) (later : Selection rest tail) :
      Selection (stage :: rest) (path ++ tail)

variable [DecidableEq N] (g : Network N)

/-- Require at least one path per stage and replay each to the declared exit.
Include all state that affects later moves in the node type. -/
def itinerary? (entry : N) : List (Stage N) → Option N
  | [] => some entry
  | stage :: rest =>
    if !stage.alternatives.isEmpty &&
        stage.alternatives.all (fun path => g.follow entry path == some stage.exitNode)
    then itinerary? stage.exitNode rest else none

/-- A successful check supplies at least one route and certifies every selection. -/
theorem itinerary?_spec {stages : List (Stage N)} {entry finish : N}
    (ok : g.itinerary? entry stages = some finish) :
    (∃ path, Selection stages path) ∧
      ∀ path, Selection stages path → g.follow entry path = some finish := by
  induction stages generalizing entry with
  | nil => exact ⟨⟨[],.nil⟩,fun _ h => by cases h; exact ok⟩
  | cons stage rest ih =>
    rw [itinerary?] at ok
    split at ok
    · rename_i valid
      simp at valid
      obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ valid.1
      obtain ⟨⟨tail,ht⟩,all⟩ := ih ok
      refine ⟨⟨_,.cons hp ht⟩,?_⟩
      intro path selected
      cases selected with
      | cons member later =>
        rw [follow_append, valid.2 _ member]
        exact all _ later
    · contradiction

end Gamelib.Network
