import Gamelib.Verification.Migration.Basic
import Gamelib.Verification.Reachability.Search

/-! Search the old game for a reachable state that fails a migration check. -/

namespace Gamelib
namespace Migration
variable {S A E T B F : Type} (m : Migration S A E T B F)
  (old : System S A E) (updated : System T B F)
  [DecidableEq T] [DecidableEq F]
variable [BEq S] [Hashable S] [DecidableEq A]

/-- Minimize the number of old inputs needed to reach a failing save. The action
tested at that save is separate from the path and does not consume the depth limit. -/
def findFailure (actions : List A) (limit : Nat) : RouteResult A :=
  old.findRoute actions limit fun s => (m.diagnose old updated actions s).isSome

theorem findFailure_sound [LawfulBEq S] {actions : List A} {limit : Nat} {result : RouteResult A}
    (hit : m.findFailure old updated actions limit = result) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, old.replay path = some out ∧ ¬ m.Valid old updated actions out.state)
      limit result := by
  have cert := old.findRoute_sound (actions := actions) (limit := limit)
    (goal := fun s => (m.diagnose old updated actions s).isSome) hit
  apply RouteResult.Spec.transfer cert
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,m.diagnose_iff]

theorem compatible_of_unreachable [LawfulBEq S] {actions : List A} {limit : Nat}
    (hit : m.findFailure old updated actions limit = .unreachable)
    (covers : ∀ s, old.Reachable s → ∀ a out, old.step s a = some out → a ∈ actions) :
    m.Compatible old updated := by
  intro s reach
  have pass := old.findRoute_unreachable
    (goal := fun s => (m.diagnose old updated actions s).isSome) hit covers reach
  have valid : m.Valid old updated actions s := by simpa [m.diagnose_iff] using pass
  obtain ⟨t,load,keep,agree⟩ := valid
  exact ⟨t,load,keep,fun a out step => agree a (covers s reach a out step) out step⟩

end Migration
end Gamelib
