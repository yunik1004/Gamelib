import Gamelib.Simulation.Dynamics
namespace Gamelib

/-- Discard all changes and events when any operation fails. -/
abbrev Effect (State Event : Type) := State → Option (Change State Event)

namespace Effect
variable {S E : Type}
def update (f : S → S) : Effect S E := fun s => some ⟨f s,[]⟩
def require (test : S → Bool) : Effect S E :=
  fun s => if test s then some ⟨s,[]⟩ else none
def emit (e : E) : Effect S E := fun s => some ⟨s,[e]⟩
def applyChange (f : S → Change S E) : Effect S E := fun s => some (f s)

def batch : List (Effect S E) → Effect S E
  | [] => fun s => some ⟨s,[]⟩
  | op :: rest => fun s => do
    let c ← op s
    let tail ← batch rest c.state
    return ⟨tail.state,c.signals ++ tail.signals⟩

theorem rollback (op : Effect S E) (rest : List (Effect S E)) (s : S) (c : Change S E)
    (first : op s = some c) (failed : batch rest c.state = none) :
    batch (op :: rest) s = none := by simp [batch,first,failed]
end Effect

structure Route (State Action Event : Type) where
  label : String
  select : State → Action → Option (Effect State Event)

/-- Select a route by its input state and action, then run its effects atomically. -/
def Route.batch {S A E : Type} (label : String) (accepts : S → A → Bool)
    (effects : S → A → List (Effect S E)) : Route S A E :=
  ⟨label, fun s a => if accepts s a then some (Effect.batch (effects s a)) else none⟩

abbrev Workflow (S A E : Type) := List (Route S A E)
namespace Workflow
variable {S A E : Type} (flow : Workflow S A E)

def applicable (s : S) (a : A) :=
  flow.filterMap fun r => (r.select s a).map fun _ => r.label

/-- A failed guard on a selected route prevents fallback to another route. -/
def dispatch (s : S) (a : A) : Option (String × Option (Change S E)) := do
  let (label,op) ← flow.findSome? fun r => (r.select s a).map fun op => (r.label,op)
  return (label,op s)

def step (s : S) (a : A) := (dispatch flow s a).bind Prod.snd
def system (initial : S) : System S A E := ⟨initial,step flow⟩
end Workflow
end Gamelib
