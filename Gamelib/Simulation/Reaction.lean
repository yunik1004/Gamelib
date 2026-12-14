import Gamelib.Simulation.Workflow

namespace Gamelib

/-- Subscribers select effects from a common snapshot and run them in declaration order. -/
structure Reaction (S E K : Type) where
  label : String
  select : S → E → Option (List K × Effect S E)

inductive DispatchError (E K : Type) where
  | conflict (event : E) (key : K) (first second : String)
  | rejected (event : E) (label : String)
  | exhausted (pending : E)
  deriving DecidableEq, Repr

namespace Reaction
variable {S E K : Type} [DecidableEq K] (rules : List (Reaction S E K))

def deliver (s : S) (e : E) : Except (DispatchError E K) (Change S E) := do
  let mut owners : List (K × String) := []
  let mut state := s
  let mut out := #[]
  for rule in rules do
    if let some (keys,apply) := rule.select s e then
      for k in keys.eraseDups do
        if let some (_,first) := owners.find? (·.1 == k) then
          throw (.conflict e k first rule.label)
        owners := (k,rule.label) :: owners
      let some c := apply state | throw (.rejected e rule.label)
      state := c.state
      out := out ++ c.signals.toArray
  return ⟨state,out.toList⟩

/-- Process emitted events in FIFO order. A failed cascade returns no partial state. -/
def dispatch (initial : Change S E) (limit : Nat) :
    Except (DispatchError E K) (Change S E) := do
  if initial.signals.isEmpty then return initial
  let mut state := initial.state
  let mut events := initial.signals.toArray
  for i in [:limit] do
    let some e := events[i]? | break
    let c ← deliver rules state e
    state := c.state
    events := events ++ c.signals.toArray
  if let some e := events[limit]? then throw (.exhausted e)
  return ⟨state,events.toList⟩

theorem silent (s : S) (limit : Nat) :
    dispatch rules ⟨s,[]⟩ limit = .ok ⟨s,[]⟩ := by
  unfold dispatch
  simp
  rfl

end Reaction

def System.react {S A E K : Type} [DecidableEq K] (m : System S A E)
    (rules : List (Reaction S E K)) (limit : Nat) : System S A E :=
  ⟨m.initial, fun s a => do
    let c ← m.step s a
    (Reaction.dispatch rules c limit).toOption⟩

end Gamelib
