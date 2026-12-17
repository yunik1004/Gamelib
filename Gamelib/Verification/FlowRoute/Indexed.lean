import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.Grouping.Memo
import Gamelib.Simulation.Dynamics.Basic
import Gamelib.Space.Network
import Gamelib.Space.Transitions
import Gamelib.Verification.Flow
import Gamelib.Verification.FlowRoute.Search
import Gamelib.Verification.Reachability.Search

/-! Reuse a transition table across input replays and route searches. -/

namespace Gamelib.Transitions

/-- Look up a binding or list a state's distinct actions in declaration order.
Build both lookups from the same rows with `Transitions.index`. -/
structure Index (S A : Type) where
  private mk ::
  step : S → A → Option S
  actionsAt : S → List A

variable {S A : Type}

namespace Index
variable (i : Index S A)

/-- Stop at the first unbound input. -/
def follow (start : S) (actions : List A) : Option S :=
  actions.foldlM i.step start

/-- List one destination per enabled action. Different actions may share a destination. -/
def effective : Network S :=
  ⟨fun s => (i.actionsAt s).filterMap (i.step s)⟩

/-- Run the indexed table from the given state without emitting signals. -/
def system (start : S) : System S A Unit :=
  ⟨start, fun s a => (i.step s a).map fun t => ⟨t,[]⟩⟩

/-- Search accepted input sequences in table order through the inclusive input limit. -/
def findRoute [DecidableEq S] [Hashable S] [DecidableEq A]
    (start : S) (limit : Nat) (goal : S → Bool) : RouteResult A :=
  (i.system start).findRouteBy i.actionsAt limit goal

end Index

variable [DecidableEq S] [DecidableEq A] [Hashable S] [Hashable A] (edges : Transitions S A)

-- A single outgoing row already gives a distinct action list.
private def menu : List A → List A
  | [] => []
  | [a] => [a]
  | actions => distinctFirst actions

private theorem menu_eq (actions : List A) : menu actions = actions.eraseDups := by
  match actions with
  | [] => rfl
  | [a] => rfl
  | _ :: _ :: _ => exact distinctFirst_eq _

/-- Build once for repeated queries. The first row for each state and action wins.
Enumerating actions preserves first occurrence order even when hashes collide. -/
def index : Index S A :=
  let targets := firstByKey (fun e => (e.source,e.action)) Edge.target edges
  let menus := (groupValuesByKey Edge.source Edge.action edges).map fun _ => menu
  ⟨fun s a => targets[(s,a)]?, fun s => menus.getD s []⟩

@[simp] theorem index_step (s : S) (a : A) :
    edges.index.step s a = edges.step s a := by
  simp only [index,firstByKey_eq,step]
  rfl

@[simp] theorem index_actionsAt (s : S) :
    edges.index.actionsAt s = edges.actionsAt s := by
  unfold index actionsAt
  rw [← groupValuesByKey_lookup Edge.source Edge.action edges s]
  simp only [Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_map]
  cases (groupValuesByKey Edge.source Edge.action edges)[s]? <;> simp [menu_eq]

@[simp] theorem index_follow (start : S) (actions : List A) :
    edges.index.follow start actions = edges.follow start actions := by
  rw [Index.follow,follow,show edges.index.step = edges.step from funext fun s => funext (edges.index_step s)]

@[simp] theorem index_effective : edges.index.effective = edges.effective := by
  simp only [Index.effective,effective,index_actionsAt,
    show edges.index.step = edges.step from funext fun s => funext (edges.index_step s)]

@[simp] theorem index_system (start : S) :
    edges.index.system start = edges.system start := by
  simp only [Index.system,system,index_step]

/-- Indexing preserves the exact input sequence, including ties, and all failure results. -/
@[simp] theorem index_findRoute (start : S) (limit : Nat) (goal : S → Bool) :
    edges.index.findRoute start limit goal = edges.findRoute start limit goal := by
  simp only [Index.findRoute,findRoute,index_system,
    show edges.index.actionsAt = edges.actionsAt from funext edges.index_actionsAt]

end Gamelib.Transitions
