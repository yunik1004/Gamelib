import Gamelib.Core.Foundation.Checks
import Gamelib.Space.Network
import Std.Data.HashSet

namespace Gamelib

/-- A finite transition graph. Dead ends stutter for temporal evaluation. -/
structure Model (S : Type) where
  states : List S
  next : S → List S

namespace Model
variable {S : Type} (m : Model S)

def deadlocks (terminal : S → Bool) :=
  m.states.filter fun s => !terminal s && (m.next s).isEmpty

theorem deadlocks_iff (terminal : S → Bool) :
    m.deadlocks terminal = [] ↔ ∀ s ∈ m.states, terminal s = false → m.next s ≠ [] := by
  simp [deadlocks,List.filter_eq_nil_iff]

def successors (s : S) := match m.next s with
  | [] => [s]
  | xs => xs

variable [DecidableEq S]

def valid := decide m.states.Nodup && m.states.all fun s => (m.next s).all m.states.contains

theorem valid_iff : m.valid = true ↔ m.states.Nodup ∧
    ∀ s ∈ m.states, ∀ t ∈ m.next s, t ∈ m.states := by simp [valid]

/-- An inductive certificate for all finite prefixes, including prefixes of infinite runs. -/
theorem invariant (ok : m.valid) {s t : S} (start : s ∈ m.states) (path : PathTo m.next s t)
    (rule : Check S) (checked : m.states.all rule.test) : rule.test t := by
  exact List.all_eq_true.mp checked t
    (path.stays (· ∈ m.states) start (m.valid_iff.mp ok).2)

variable [Hashable S]

private def distinct (seen : Std.HashSet S) : List S → Bool
  | [] => true
  | s::rest => if seen.contains s then false else distinct (seen.insert s) rest

private theorem distinct_iff (seen : Std.HashSet S) (states : List S) :
    distinct seen states ↔ states.Nodup ∧ ∀ s ∈ states, s ∉ seen := by
  induction states generalizing seen with
  | nil => simp [distinct]
  | cons s rest ih =>
    simp [distinct,ih,Std.HashSet.mem_insert]
    grind

/-- Validate large state spaces with hashed membership. -/
def indexedValid :=
  let index := Std.HashSet.ofList m.states
  distinct ∅ m.states && m.states.all fun s => (m.next s).all index.contains

theorem indexedValid_eq : m.indexedValid = m.valid := by
  apply Bool.eq_iff_iff.mpr
  simp [indexedValid,valid,distinct_iff,Std.HashSet.contains_ofList]

end Model
end Gamelib
