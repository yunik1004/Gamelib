import Gamelib.Verification.Reachability

namespace Gamelib

/-- Stateless behavior trees. A leaf can complete, fail, or request an action this tick. -/
inductive Status (A : Type) where
  | success | failure | running (action : A)
  deriving Repr, DecidableEq

abbrev Behavior (S A : Type) := S → Status A

namespace Behavior
variable {S A : Type}

def condition (test : S → Bool) : Behavior S A :=
  fun s => if test s then .success else .failure

def sequence (children : List (Behavior S A)) : Behavior S A :=
  fun s => (children.findSome? fun child => match child s with
    | .success => none
    | result => some result).getD .success

def selector (children : List (Behavior S A)) : Behavior S A :=
  fun s => (children.findSome? fun child => match child s with
    | .failure => none
    | result => some result).getD .failure

/-- Ties keep the first enabled action. -/
def utility (actions : List A) (score : S → A → Option Int) : Behavior S A :=
  fun s => Id.run do
    let mut best : Option (A × Int) := none
    for a in actions do
      if let some v := score s a then
        if best.all (fun b => b.2 < v) then best := some (a,v)
    return best.elim .failure (fun b => .running b.1)

def shadowed (children : List (Behavior S A)) (states : List S) :=
  children.zipIdx.filterMap fun (child,i) =>
    let eligible := fun (b : Behavior S A) s => match b s with
      | .failure => false
      | _ => true
    let enabled := states.filter (eligible child)
    if !enabled.isEmpty && enabled.all (fun s => (children.take i).any (eligible · s))
    then some i else none

end Behavior

namespace System
variable {S A E : Type} (m : System S A E)

/-- Goal-oriented planning for unit-cost actions. The search follows actual preconditions. -/
def plan [BEq S] [Hashable S] (choices : List A) (goal : S) (limit : Nat) :=
  m.routeTo choices limit (· == goal)

def invalidActions (policy : Behavior S A) (states : List S) :=
  states.filterMap fun s => match policy s with
    | .running a => if (m.step s a).isNone then some (s,a) else none
    | _ => none

end System
end Gamelib
