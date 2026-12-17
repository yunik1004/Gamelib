import Gamelib.Interaction.Binding
import Gamelib.Verification.Reachability.Cover
import Gamelib.Interaction.Interface

/-! Replay and shortest paths for any set of representative pointer inputs. -/

namespace Gamelib.Panel

variable {I S K A E : Type} (p : Panel I S K A)

/-- A click representative must preserve both the hit widget and the binding
when focus restoration depends on which widget sent the action. -/
def HitCover (controls : List K) (inputs : List (Input Unit K Point2)) : Prop :=
  (∀ i ∈ inputs, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
  ∀ i : Input Unit K Point2, i.control ∈ controls → p.viewport.contains i.value →
    ∃ j ∈ inputs, ∀ s, p.hit s j.value = p.hit s i.value ∧
      p.binding.resolve s j = p.binding.resolve s i

variable (game : System S A E) (controls : List K)

/-- A set of in-bounds inputs that reproduces every viewport input on every screen. -/
def PointerCover (inputs : List (Input Unit K Point2)) : Prop :=
  (∀ i ∈ inputs, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
  ∀ i : Input Unit K Point2, i.control ∈ controls → p.viewport.contains i.value →
    ∃ j ∈ inputs, ∀ s, p.binding.resolve s j = p.binding.resolve s i

theorem HitCover.pointerCover {p : Panel I S K A} {controls : List K}
    {inputs : List (Input Unit K Point2)} (cover : p.HitCover controls inputs) :
    p.PointerCover controls inputs := by
  refine ⟨cover.1,?_⟩
  intro i key inside
  obtain ⟨j,mem,same⟩ := cover.2 i key inside
  exact ⟨j,mem,fun s => (same s).2⟩

section
variable {p controls}

theorem PointerCover.inputCover {inputs : List (Input Unit K Point2)}
    (cover : p.PointerCover controls inputs) :
    (p.binding.controller game id).InputCover
      (fun i => i.control ∈ controls ∧ p.viewport.contains i.value) inputs := by
  refine ⟨cover.1,?_⟩
  rintro i ⟨key,inside⟩
  obtain ⟨j,mem,same⟩ := cover.2 i key inside
  exact ⟨j,mem,fun s => by simp [Binding.controller,same]⟩

theorem PointerCover.replay {inputs : List (Input Unit K Point2)}
    (cover : p.PointerCover controls inputs) (path : List (Input Unit K Point2))
    (allowed : ∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) :
    ∃ other, (∀ j ∈ other, j ∈ inputs) ∧ other.length = path.length ∧
      ∀ s, (p.binding.controller game id).runFrom s other =
        (p.binding.controller game id).runFrom s path :=
  (cover.inputCover game).replay path allowed

end

variable [DecidableEq S] [Hashable S] [DecidableEq K]

section
variable {p controls}

/-- Search representative inputs for a state predicate while preserving shortest
paths and exclusions over every coordinate in the viewport. -/
theorem PointerCover.route_sound {inputs : List (Input Unit K Point2)}
    (cover : p.PointerCover controls inputs) (limit : Nat) (goal : S → Bool) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧ goal out.state)
      limit ((p.binding.controller game id).findRoute inputs limit goal) :=
  (cover.inputCover game).route_sound limit goal

end

end Gamelib.Panel
