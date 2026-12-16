import VersoManual
import Gamelib.AI.Planning
import Gamelib.AI.Routine
import Gamelib.Logic.Decision
import Gamelib.Simulation.Bulletin
import Gamelib.Simulation.Claims
import Gamelib.Time.Agenda
import Gamelib.Time.AgendaPlan
import Gamelib.Verification.CostRoute
import Gamelib.Verification.Flow
import Gamelib.Verification.FlowRepair
import Gamelib.Verification.FlowRoute
import Gamelib.Verification.LoopRoute
import Gamelib.Verification.Orbit
import Gamelib.Verification.Reachability
import Gamelib.Verification.Recovery
import Gamelib.Verification.StateSet
import Gamelib.Verification.Tradeoffs

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Planning routes and AI behavior" =>
%%%
tag := "planning"
%%%

# Find a reachable goal
%%%
tag := "planning-find-a-reachable-goal"
%%%

Import `Gamelib.AI.Planning`.

```lean
namespace PlanningExamples.FindAReachableGoal
open Gamelib

def meter : Gamelib.System Nat Nat Unit :=
  ⟨0, fun s a => if s + a ≤ 6 then some ⟨s+a,[]⟩ else none⟩

#guard meter.routeTo [1,2] 3 (· ≥ 5) == some [1,2,2]
#guard meter.findRoute [1,2] 3 (· ≥ 5) == .found [1,2,2]
#guard meter.findRoute [1,2] 2 (· ≥ 5) == .cutoff
#guard meter.findRoute [2] 3 (· == 5) == .unreachable
#guard !(meter.explore [1,2] 2).complete
#guard (meter.explore [1,2] 3).complete
end PlanningExamples.FindAReachableGoal
```

Use `plan` for an exact state or `routeTo` for a predicate. Breadth-first search minimizes action count and breaks ties in input order. Include all relevant history in the state. Equal states must hash equally. Use `counterexample` for checks that distinguish event histories. The order of `Reachability.violations` depends on hash table traversal.

A complete search has no unseen successors under the supplied actions. An incomplete search still includes all states within the depth limit. A missing plan then rules out only routes within that limit.

Use `findRoute` when you need a checked result. It records distances during the search and checks them against the transitions. `System.findRoute_sound` gives these guarantees for the supplied actions. The shared predicate `RouteResult.Spec` also applies to transition searches and grid routes. Use `RouteResult.Spec.transfer` to express the same guarantees for an equivalent path condition.

:::table +header
*
  * Result
  * Guarantee
*
  * `.found path`
  * The path replays successfully, reaches a goal within the limit and uses the fewest actions.
*
  * `.cutoff`
  * No path up to and including the limit reaches a goal. Longer paths remain undecided.
*
  * `.unreachable`
  * No finite path reaches a goal.
*
  * `.invalidCertificate`
  * The checks failed. The search gives no verdict.
:::

In the meter example, using only increments of two makes 5 unreachable. Adding increments of one changes the answer. To exclude a state for the entire system, prove that the list covers every enabled action at every reachable state.

Import `Gamelib.Verification.Reachability`.

```lean
namespace PlanningExamples.FindAReachableGoal2
open Gamelib

def counter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s inc => some ⟨if inc then min 2 (s+1) else 0,[]⟩⟩

#guard counter.findRoute [false,true] 2 (· == 3) == .unreachable

example (s : Nat) (hr : counter.Reachable s) : s ≠ 3 := by
  have result : counter.findRoute [false,true] 2 (· == 3) = .unreachable := by native_decide
  have safe := counter.findRoute_unreachable result
    (fun _ _ a _ _ => by cases a <;> simp) hr
  simpa using safe
end PlanningExamples.FindAReachableGoal2
```

Here `native_decide` trusts Lean's compiled evaluation for the concrete search result. `findRoute_unreachable` combines that result with the coverage proof. The general theorem uses no native evaluation.

Stateless `Behavior` trees restart at the root each tick. A sequence stops on failure or a running action. A selector stops on success or a running action. Utility scores skip disabled choices and favor the first maximum. Check `shadowed` and `invalidActions` over the states you want to cover.

# Choose actions at each state
%%%
tag := "planning-choose-actions-at-each-state"
%%%

Use `findRouteBy` when the available actions depend on the current state. Here each action names the next room. Only the current room's exits need to be checked.

Import `Gamelib.Verification.Reachability`.

```lean
namespace PlanningExamples.ChooseActionsAtEachState
open Gamelib

def rooms : Gamelib.System Nat Nat Empty :=
  ⟨0, fun _ destination => some ⟨destination,[]⟩⟩

def exits : Nat → List Nat
  | 0 => [1,2]
  | 1 => [0]
  | 2 => [3]
  | _ => []

#guard rooms.findRouteBy exits 2 (· == 3) == .found [2,3]
#guard rooms.findRouteBy exits 1 (· == 3) == .cutoff
#guard rooms.findRouteBy exits 3 (· == 4) == .unreachable

def trapped (room : Nat) : Option String :=
  if (exits room).isEmpty then some "no exit" else none

#guard rooms.findStateIssueBy trapped exits 2 == .found [2,3] 3 "no exit"
#guard rooms.findStateIssueBy trapped exits 1 == .cutoff
#guard rooms.findStateIssue trapped [1,2,3] 1 == .found [3] 3 "no exit"
end PlanningExamples.ChooseActionsAtEachState
```

`System.findRouteBy_sound` gives the same shortest path and exclusion guarantees as `findRoute`, relative to the choices available at each step. A transition must also succeed in `System.step`. `System.ReachesBy` records both conditions. An empty list closes that branch. The initial state can still satisfy the goal with an empty path.

{name Gamelib.System.findStateIssueBy}`System.findStateIssueBy` returns the shortest path, the room it reaches and the diagnostic. Room three has no exit. Reaching it takes two moves through the doors. The fixed input list in {name Gamelib.System.findStateIssue}`System.findStateIssue` permits a direct jump because this example's step function accepts any destination.

{name Gamelib.RouteReport.route}`RouteReport.route` keeps the path and search status. {name Gamelib.System.findStateIssueBy_route}`System.findStateIssueBy_route` proves that this result agrees with the corresponding route search. {name Gamelib.System.findStateIssueBy_found}`System.findStateIssueBy_found` verifies the endpoint and the check's value there. A failed certificate gives no verdict.

Use this search to reduce branching only when the choice function covers every transition you want to consider. For example, {ref "modeling-search-every-valid-camera-origin"}[camera routing] proves that every legal step lies inside its local search region.

# List reachable states
%%%
tag := "planning-list-reachable-states"
%%%

Use `System.checkedStates` to compute a set of states for another check. A menu with three pages reaches its last page after two presses. Further presses leave the state unchanged.

Import `Gamelib.Verification.StateSet`.

```lean
namespace PlanningExamples.ListReachableStates
open Gamelib

def pages : Gamelib.System Nat Unit Unit :=
  ⟨0,fun s _ => some ⟨min 2 (s+1),[]⟩⟩

#guard (pages.checkedStates [()] 1).map (fun xs => xs.mergeSort) == .throughLimit [0,1]
#guard (pages.checkedStates [()] 2).map (fun xs => xs.mergeSort) == .exact [0,1,2]
#guard pages.checkedStates [] 0 == .exact [0]
end PlanningExamples.ListReachableStates
```

The input limit counts successful steps from the initial state. `.throughLimit` includes every state reachable in at most that many steps. `.exact` covers paths of any finite length over the supplied actions. The state list has no specified order. `StateReport.map` preserves the range when transforming the result.

The checker verifies a transition from the preceding depth for each state after the initial one. It checks successor depths to rule out missing states. This avoids replaying every path from the start. `checkedStates_sound` proves both directions of the membership test. A failed check returns `.invalidCertificate`. Use `System.explore` if you need the stored paths themselves.

## Count the fewest inputs to each state
%%%
tag := "planning-count-the-fewest-inputs-to-each-state"
%%%

A shortcut opens the last page directly. The last page takes one input even though two forward presses also reach it.

Import `Gamelib.Verification.StateSet`.

```lean
namespace PlanningExamples.CountTheFewestInputsToEachState
open Gamelib

def menu : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s shortcut => some ⟨if shortcut then 2 else min 2 (s+1),[]⟩⟩

#guard (menu.checkedDepths [false,true] 1).map (fun rows => rows.mergeSort (fun a b => a.1 ≤ b.1)) ==
  .exact [(0,0),(1,1),(2,1)]
#guard (menu.checkedDepths [false] 1).map (fun rows => rows.mergeSort (fun a b => a.1 ≤ b.1)) ==
  .throughLimit [(0,0),(1,1)]

def distances := Std.HashMap.ofList [(0,0),(1,1),(2,2)]
#guard menu.checkDepths [false] none distances
#guard !menu.checkDepths [false,true] none distances
#guard menu.depthIssues [false,true] none distances == [.successor 0 0 true 2 (some 2)]
end PlanningExamples.CountTheFewestInputsToEachState
```

Use `checkDepths` to verify a supplied table. Pass `none` for an exhaustive table or `some n` for exactly the states reachable within `n` inputs. A missing successor, an unreachable state or a wrong depth fails the check. The table maps the initial state to zero.

The shortcut takes state 0 at depth 0 to state 2 in one step. The table still lists depth 2 for that state. `depthIssues` reports the input and both states so you can reproduce the discrepancy.

:::table +header
*
  * Issue
  * What to check
*
  * `.initial state actual`
  * The initial row is missing or its recorded depth differs from zero.
*
  * `.outside state depth`
  * The row exceeds the requested limit.
*
  * `.unsupported state depth`
  * No listed action from a row one level earlier reaches this noninitial state.
*
  * `.successor source depth action target actual`
  * The target row is missing (`none`) or its depth exceeds `depth + 1`.
:::

The initial issue comes first if present. Other issues follow hash map order, with actions in input order for each source. An incorrect row can cause several issues. A bounded check skips outgoing transitions from the last level.

`depthIssues_nil_iff` and `checkDepths_iff` prove that the issue list is empty exactly when the table satisfies `System.DepthSpec`. For generated tables, `checkedDepths_sound` establishes the same specification. Each row has a path of the recorded length. `DepthSpec.minimal` proves that no shorter path over the listed actions reaches that state, even for a bounded report.

# Find a repeatable input sequence
%%%
tag := "planning-find-a-repeatable-input-sequence"
%%%

A menu can open once and switch between two tabs indefinitely. The opening action may emit a sound. Only the repeated part must stay silent.

Import `Gamelib.Verification.LoopRoute`.

```lean
namespace PlanningExamples.FindARepeatableInputSequence
open Gamelib

inductive Key where
  | enter | next | back
  deriving DecidableEq

def menu : System Nat Key Unit where
  initial := 0
  step s a := match s,a with
    | 0,.enter => some ⟨1,[()]⟩
    | 1,.next => some ⟨2,[]⟩
    | 2,.back => some ⟨1,[]⟩
    | _,_ => none

def silent (_ : Nat) (_ : Key) (out : Change Nat Unit) := out.signals.isEmpty
def keys : List Key := [.enter,.next,.back]

#guard menu.findLoop silent keys 2 == .cutoff
#guard menu.findLoop silent keys 3 == .found [.enter] [.next,.back]
#guard menu.findLoop silent [.enter,.next] 3 == .unreachable
#guard menu.longestRun silent [.enter,.next] 2 == .longest [.enter] [.next]
#guard menu.longestRun silent keys 1 == .cutoff
private def checkResult1 : Bool :=
  match menu.longestRun silent keys 2 with
    | .unbounded _ _ => true
    | _ => false
#guard checkResult1
end PlanningExamples.FindARepeatableInputSequence
```

`System.findLoop` minimizes the combined input count of the setup and one nonempty loop. The predicate sees the source state, input and resulting change of each loop step. Setup inputs can use any accepted transition from the supplied list. The search tracks both the current state and the state where repetition started, so the number of state pairs can grow quadratically.

`System.findLoop_sound` proves that a found loop returns to the exact state after setup. `System.Loops.repeatable` extends this to any finite number of repetitions. A cutoff rules out a witness within the combined length limit. An unreachable result rules out every such finite witness for the listed inputs. A system with infinitely many states may run forever without repeating a state. An invalid certificate gives no guarantee.

Use `System.longestRun` to measure how many qualifying inputs can occur in a row after any setup. With Back disabled, only Next can follow Enter silently. With Back enabled, the player can alternate tabs indefinitely.

- `.longest setup run` gives a replay attaining the maximum. An empty run means that no qualifying step is reachable.
- `.unbounded setup loop` gives a repeatable witness. A loop inside the discovered states is enough, even when another branch continues beyond the depth limit. The loop need not be the shortest. `System.Loops.arbitrarilyLong` proves that the same setup permits runs of any requested minimum length.
- `.cutoff` means the search did not finish discovering states and returned no loop witness. The limit bounds discovery depth only. A qualifying run may be longer than this limit. Neither cutoff nor an invalid certificate gives a bound.

`System.longestRun_sound` checks the replay and proves the maximum across every reachable setup using the supplied inputs. For a finite maximum, the checker verifies that the state table covers every transition and that the remaining count decreases on every qualifying step.

## Detect a loop before state discovery finishes
%%%
tag := "planning-detect-a-loop-before-state-discovery-finishes"
%%%

A counter can increase forever. At one, the player can reset it to zero. Discovery at depth one sees both zero and one. The return to zero proves that the player can repeat the two inputs, even though incrementing again would reach an unexplored state.

Import `Gamelib.Verification.LoopRoute`.

```lean
namespace PlanningExamples.DetectALoopBeforeStateDiscoveryFinishes
open Gamelib

inductive Key where
  | increment | reset
  deriving DecidableEq

def counter : System Nat Key Unit where
  initial := 0
  step n key := match key with
    | .increment => some ⟨n+1,[]⟩
    | .reset => if n == 1 then some ⟨0,[]⟩ else none

def keys : List Key := [.increment,.reset]
def anyStep (_ : Nat) (_ : Key) (_ : Change Nat Unit) := true

#guard counter.longestRun anyStep keys 0 == .cutoff
private def checkResult1 : Bool :=
  match counter.longestRun anyStep keys 1 with
    | .unbounded _ loop => loop.length == 2
    | _ => false
#guard checkResult1
#guard counter.longestRun anyStep [.increment] 5 == .cutoff
#guard counter.findRunOver anyStep [.increment] 3 3 == .cutoff
#guard counter.findRunOver anyStep [.increment] 3 4 ==
  .found [.increment,.increment,.increment,.increment]
end PlanningExamples.DetectALoopBeforeStateDiscoveryFinishes
```

With only Increment, arbitrarily long runs are possible but no state repeats. The search needs either a repeatable witness or a closed state table to give a definitive answer.

## Check a limit on consecutive inputs
%%%
tag := "planning-check-a-limit-on-consecutive-inputs"
%%%

Use `System.findRunOver` when the design sets an inclusive cap. The counter example permits three consecutive increments. The fourth violates the rule even though the game never repeats a state. The search tracks the current count alongside the game state. An accepted step that fails the predicate resets the count to zero. A rejected step ends that path.

The last argument limits the entire replay, including setup. `findRunOver_found` proves that a shortest witness ends with the violating input. Its last `cap + 1` steps qualify and no shorter replay violates the rule. `findRunOver_unreachable` proves the cap for all reachable setups using the supplied actions. `findRunOver_cutoff` proves it only through the specified replay length. An invalid certificate gives no guarantee.

See the example in {ref "planning-detect-a-loop-before-state-discovery-finishes"}[Detect a loop before state discovery finishes].

# Find the cheapest action sequence
%%%
tag := "planning-find-the-cheapest-action-sequence"
%%%

A shuttle can skip stops. A direct trip to stop 3 takes one action and costs 20. Visiting each stop costs 2 per leg. The system emits the fare on each accepted move.

Import `Gamelib.Verification.CostRoute`.

```lean
namespace PlanningExamples.FindTheCheapestActionSequence
open Gamelib

def shuttle : Gamelib.System Nat Nat Nat where
  initial := 0
  step s a :=
    if a ≤ s || a > 3 then none
    else some ⟨a,[if a == s+1 then 2 else 20]⟩

def fare (_ _ : Nat) (c : Change Nat Nat) := c.signals.sum
def search := shuttle.cheapest fare [3,2,1] (· == 3)

#guard shuttle.findRoute [3,2,1] 1 (· == 3) == .found [3]
#guard search 2 == .cutoff 4
#guard search 3 == .found 6 [1,2,3]
#guard shuttle.pricedFrom fare 0 0 [1,2,3] == some (3,6)
end PlanningExamples.FindTheCheapestActionSequence
```

`System.cheapest` takes a cost function, a list of actions, a goal predicate and an expansion limit. The function receives the source state, action and resulting change. Costs are natural numbers, including zero. Include any history that affects future prices in the state.

Dijkstra search expands the lowest known cost first. Equal costs follow discovery order. A cheaper path replaces an earlier one. An equal price keeps the earlier path. The limit counts expanded non-goal states. Checking the initial state or accepting a queued goal costs no expansion.

- `.found cost path` gives a replay with minimum total cost among all finite paths using the supplied actions. The number of actions can vary among optimal paths.
- `.cutoff lowerBound` proves every goal path costs at least that much. It leaves reachability open.
- `.unreachable` excludes every goal path using those actions.
- `.invalidCertificate` means the independent check failed. It gives no guarantee.

`System.checkCost` replays a proposed solution and checks a distance table against the allowed transitions. `System.cheapest_sound` proves the result guarantees. Use `System.findRoute` when each action counts as one step and the limit should bound path length.

## Price actions available at each state
%%%
tag := "planning-price-actions-available-at-each-state"
%%%

Each station offers different departures. The direct trip costs 9. Changing trains costs 4 and takes two turns. A one-turn deadline forces the direct trip.

Import `Gamelib.Verification.CostRoute`.

```lean
namespace PlanningExamples.PriceActionsAvailableAtEachState
open Gamelib

def train : Gamelib.System Nat Nat Empty :=
  ⟨0,fun _ stop => some ⟨stop,[]⟩⟩

def departures : Nat → List Nat
  | 0 => [1,3]
  | 1 => [3]
  | _ => []

def fare (s stop : Nat) (_ : Change Nat Empty) :=
  if s == 0 && stop == 3 then 9 else 2

def trip (turns : Nat) :=
  train.cheapestWithinBy fare (fun _ _ _ => 1) turns departures (· == 3) 4

#guard train.cheapestBy fare departures (· == 3) 2 == .found 4 [1,3]
#guard trip 2 == .found 4 [1,3]
#guard trip 1 == .found 9 [3]
#guard trip 0 == .unreachable
#guard train.pricedFromBy fare departures 0 0 [1,2,3] == none
end PlanningExamples.PriceActionsAvailableAtEachState
```

`cheapestBy` takes a function from the current state to a list of actions. `pricedFromBy` checks membership before applying each transition. `checkCostBy` checks both the replay and the lower bounds against the same choices.

`cheapestWithinBy` also takes a second cost function and an inclusive budget. The choice function receives the original state. To vary the choices with usage, call `cheapestBy` on `System.capped` and inspect the state and usage pair.

`cheapestBy_sound` and `cheapestWithinBy_sound` use `CostRoute.Spec`. Each guarantee applies to paths that satisfy the local action lists and the transition rules. The budgeted version also requires total usage within the cap. The expansion limit still bounds search work, so a cutoff leaves feasibility open.

## Minimize energy under a deadline
%%%
tag := "planning-minimize-energy-under-a-deadline"
%%%

Two services reach a hub. The local service costs one energy unit and takes eight ticks. The express costs five and takes four ticks. From the hub, a transfer costs two more units and takes three ticks.

Import `Gamelib.Verification.CostRoute`.

```lean
namespace PlanningExamples.MinimizeEnergyUnderADeadline
open Gamelib

inductive Ride where
  | slow | express | transfer
  deriving Repr, DecidableEq

def network : Gamelib.System Nat Ride Unit where
  initial := 0
  step stop ride := match stop,ride with
    | 0,.slow | 0,.express => some ⟨1,[]⟩
    | 1,.transfer => some ⟨2,[]⟩
    | _,_ => none

def energy (_ : Nat) (ride : Ride) (_ : Change Nat Unit) :=
  match ride with | .slow => 1 | .express => 5 | .transfer => 2

def ticks (_ : Nat) (ride : Ride) (_ : Change Nat Unit) :=
  match ride with | .slow => 8 | .express => 4 | .transfer => 3

def route (deadline : Nat) :=
  network.cheapestWithin energy ticks deadline [.slow,.express,.transfer] (· == 2) 5

#guard route 11 == .found 3 [.slow,.transfer]
#guard route 10 == .found 7 [.express,.transfer]
#guard route 6 == .unreachable
end PlanningExamples.MinimizeEnergyUnderADeadline
```

`System.cheapestWithin` minimizes the first measure and caps the second. Both accept natural numbers, including zero. The deadline is inclusive. The final argument limits how many pairs of world state and usage the search expands. At the hub, four ticks and eight ticks spent represent different states.

To cap the number of inputs, pass `fun _ _ _ => 1` as the second measure. `System.priced_one_iff` identifies the charge for a successful path with its length. `System.within_steps_iff` reduces the budget condition to an inclusive length bound.

`System.cheapestWithin_sound` states the guarantees in terms of the original replays. A cutoff bounds the cost of feasible paths from below. An unreachable result rules out every path meeting the deadline with the supplied actions. An invalid certificate gives no guarantee.

Use `network.capped ticks deadline` directly to track elapsed time with other searches. `System.capped_run_iff` proves that a replay succeeds exactly when the original replay succeeds within the cap. It preserves the final world state and the ordered signals. For resources that refill, model the balance in the world state.

## Compare time and energy across deadlines
%%%
tag := "planning-compare-time-and-energy-across-deadlines"
%%%

Use `System.tradeoffs` when you need the best alternatives for several budgets. Each plan records its price, usage and action list. The example uses energy as price and travel time as usage.

Import `Gamelib.Verification.Tradeoffs`.

```lean
namespace PlanningExamples.CompareTimeAndEnergyAcrossDeadlines
open Gamelib

inductive Trip where
  | walk | ride | wait
  deriving DecidableEq, Repr

def network : Gamelib.System Bool Trip Unit where
  initial := false
  step _ trip := some ⟨trip != .wait,[]⟩

def energy (_ : Bool) (a : Trip) (_ : Change Bool Unit) :=
  match a with | .walk => 2 | .ride => 5 | .wait => 0

def ticks (_ : Bool) (a : Trip) (_ : Change Bool Unit) :=
  match a with | .walk => 9 | .ride => 3 | .wait => 1

private def checkResult1 : Bool :=
  match network.tradeoffs energy ticks [.wait,.walk,.ride] id 1 with
    | .complete plans =>
      plans.length == 2 &&
      Tradeoff.bestWithin plans 9 == some ⟨2,9,[.walk]⟩ &&
      Tradeoff.bestWithin plans 4 == some ⟨5,3,[.ride]⟩ &&
      (Tradeoff.bestWithin plans 2).isNone
    | _ => false
#guard checkResult1
end PlanningExamples.CompareTimeAndEnergyAcrossDeadlines
```

Waiting returns to the same state, spends time and saves no energy. The search drops it. At each state, a label records a price, a usage and a path. A new label survives only if no existing label costs at most as much on both measures. If waiting changes later options, include the clock in the state.

At a given state, equal price and usage keep the first arrival. The search orders surviving labels by usage. As usage increases, price must decrease. To check a new arrival, the search looks up the highest usage that still fits. If its price is low enough, that label covers the new arrival. Otherwise the search inserts the arrival and removes any labels it dominates.

The verifier builds separate budget indexes from the proposed labels and finished plans. It checks coverage of the initial state, transitions and goal paths. It also replays every returned plan. The number of paths to replay and the number of available actions per state still affect total runtime.

`tradeoffs_sound` proves that every returned plan replays, no two returned plans dominate each other, and every feasible path has a returned alternative at least as good on both measures. The final {ref "economy-minimize-two-costs"}[two-cost filter] keeps one representative per equal pair. `FrontierSpec.bestWithin` proves that the cheapest plan within an inclusive budget is optimal among all feasible paths.

`FrontierSpec.pair_iff` characterizes the cost pairs in a complete result. A pair appears exactly when some replay achieves it and no replay improves one measure without worsening the other.

A completed route can also rule out an entire branch. If both costs of the unfinished route already meet or exceed those of a completed route, no extension can improve either cost. The search checks this before counting an expansion. This can finish a search even when waiting creates infinitely many clock states.

Import `Gamelib.Verification.Tradeoffs`.

```lean
namespace PlanningExamples.CompareTimeAndEnergyAcrossDeadlines2
open Gamelib

def timer : Gamelib.System Nat Bool Unit :=
  ⟨0,fun t finish => some ⟨if finish then 1 else t+2,[]⟩⟩

def unitCost (_ : Nat) (_ : Bool) (_ : Change Nat Unit) := 1
def fare (t : Nat) (finish : Bool) (_ : Change Nat Unit) :=
  if finish && t == 0 then 2 else 0

#guard timer.tradeoffs unitCost unitCost [false,true] (· == 1) 1 ==
  .complete [⟨1,1,[true]⟩]
#guard timer.tradeoffs unitCost fare [false,true] (· == 1) 2 ==
  .complete [⟨1,2,[true]⟩,⟨2,0,[false,true]⟩]
end PlanningExamples.CompareTimeAndEnergyAcrossDeadlines2
```

In the second search, waiting once makes the trip free. Waiting twice cannot reduce the fare further. Both immediate departure and a single wait remain in the result.

The limit counts expansions of non-goal labels, including labels replaced later. A complete empty list rules out every goal path. A cutoff leaves the frontier unknown. An invalid certificate gives no guarantee. The number of incomparable labels can be large. Use `cheapestWithin` when you only need one deadline and want a lower bound on cutoff.

## Reuse local choices across budgets
%%%
tag := "planning-reuse-local-choices-across-budgets"
%%%

A route through room 1 saves energy, but takes two turns. The direct route to room 3 takes one turn. Room 2 has no exit, so any route through it fails even though the transition function accepts every destination.

Import `Gamelib.Verification.Tradeoffs`.

```lean
namespace PlanningExamples.ReuseLocalChoicesAcrossBudgets
open Gamelib

def rooms : Gamelib.System Nat Nat Empty :=
  ⟨0,fun _ destination => some ⟨destination,[]⟩⟩

def exits : Nat → List Nat
  | 0 => [1,2,3]
  | 1 => [3]
  | _ => []

def energy (s next : Nat) (_ : Change Nat Empty) :=
  if s == 0 && next == 3 then 9 else 2

def routes := rooms.tradeoffsBy energy (fun _ _ _ => 1) exits (· == 3) 3

private def checkResult1 : Bool :=
  match routes with
    | .complete plans =>
      plans.length == 2 &&
      Tradeoff.bestWithin plans 1 == some ⟨9,1,[3]⟩ &&
      Tradeoff.bestWithin plans 2 == some ⟨4,2,[1,3]⟩ &&
      (Tradeoff.bestWithin plans 0).isNone
    | _ => false
#guard checkResult1
end PlanningExamples.ReuseLocalChoicesAcrossBudgets
```

`tradeoffsBy_sound` proves coverage for every successful replay that uses an allowed action at each state. `FrontierBySpec.pair_iff` identifies the attainable cost pairs on the frontier. `FrontierBySpec.bestWithin` proves optimality at any inclusive budget, including budgets chosen after the search. Store the result once and query it with `Tradeoff.bestWithin`.

The expansion limit counts only labels the search expands. A cheaper arrival that also uses no more time can replace a queued label before its turn. Skipping that old entry costs no expansion. A cutoff leaves the set of alternatives unknown.

## Query many budgets
%%%
tag := "planning-query-many-budgets"
%%%

Build a `Tradeoff.index` once when a menu or a balance test asks about the same plans at many budgets. The index returns the cheapest affordable plan, including the original action list.

Import `Gamelib.Verification.Tradeoffs`.

```lean
namespace PlanningExamples.QueryManyBudgets
open Gamelib

def plans : List (Tradeoff Nat) :=
  [⟨9,1,[3]⟩,⟨4,2,[1,3]⟩,⟨2,5,[1,2,3]⟩]
def costs := Tradeoff.index plans

#guard costs.minimum == some 1
#guard costs.lookup 0 == none
#guard costs.lookup 2 == some ⟨4,2,[1,3]⟩
#guard costs.lookup 5 == some ⟨2,5,[1,2,3]⟩
end PlanningExamples.QueryManyBudgets
```

`Tradeoff.lookup_index` proves agreement with `Tradeoff.bestWithin` for every list and budget. If several affordable choices have the same lowest price, the earliest in the input wins. An empty index has no minimum and returns `none` for every budget.

For other types, use `BudgetIndex.build price usage choices` with two natural-number measures. `BudgetIndex.minimum_iff` characterizes feasibility. `BudgetIndex.lookup_any_le` proves that the selected price meets a second cap exactly when some input meets both caps. Building the index takes O(n log n) time and stores O(n) entries. Each lookup follows one branch at each level of a balanced tree in O(log n) time. For a single query, `Tradeoff.bestWithin` takes one linear scan after filtering.

If the list already gives the priority order, use `BudgetIndex.inOrder usage choices`. For example, with costs `[7,2,5,1]` and a budget of 6, it selects 2. `lookup_inOrder` proves agreement with the first affordable item in the list.

# Resume or interrupt a running behavior
%%%
tag := "planning-resume-or-interrupt-a-running-behavior"
%%%

A station accepts work while open. An AI tick starts work, then an external action closes the station. A sequence that resumes the work skips the opening check on the next tick. Search for a state where the next AI action would be rejected.

Import `Gamelib.AI.Routine`.

```lean
namespace PlanningExamples.ResumeOrInterruptARunningBehavior
open Gamelib

inductive Action where
  | work | close
  deriving DecidableEq, Repr

def station : Gamelib.System Bool Action Unit where
  initial := true
  step isOpen a := match a with
    | .close => some ⟨false,[]⟩
    | .work => if isOpen then some ⟨true,[]⟩ else none

def ready : Routine Bool Action Unit := Routine.leaf (Behavior.condition id)

def job : Routine Bool Action Nat where
  initial := 0
  tick n _ := if n < 2 then (.running .work,n+1) else (.success,0)

def resumeJob := ready.sequence .resume job
def checkAgain := ready.sequence .reactive job
def inputs : List (Routine.Input Action) := [.tick,.external .close]

#guard (resumeJob.system station).findRoute inputs 2 (resumeJob.rejected station) ==
  .found [.tick,.external .close]
#guard (checkAgain.system station).findRoute inputs 5 (checkAgain.rejected station) ==
  .unreachable
end PlanningExamples.ResumeOrInterruptARunningBehavior
```

`Routine.step` resets memory on success or failure. A running leaf requests one action and supplies its next memory. A sequence advances on success. A selector advances on failure. Both try the next child in the same tick. Nest binary nodes to choose a mode at each decision.

- In `.resume` mode a running right child continues directly.
- In `.reactive` mode the left child starts again. If it still lets the right child run, the right child keeps its progress. Otherwise the right child loses that progress. A higher-priority action can interrupt a selector this way.

Use `trace` for a supplied list of observations. It returns the statuses and final memory. Use `system` to apply actions and search the combined world and memory states. An external action leaves the memory unchanged. A terminal tick leaves the world unchanged and emits no signals. The path to `rejected` stops just before the rejected tick.

`run_world` proves that every accepted input trace has a replay in the original system with the same final world state and signals. The search above covers AI ticks and external closures. Include every external input of interest and check for `.cutoff` when the search limit may leave states unexplored.

## Detect a routine that keeps running
%%%
tag := "planning-detect-a-routine-that-keeps-running"
%%%

An attendant visits stations 1, 2 and 3, then returns to station 1. Its memory records the station. The world accepts every action and stays unchanged.

Import `Gamelib.AI.Routine`.

```lean
namespace PlanningExamples.DetectARoutineThatKeepsRunning
open Gamelib

def world : Gamelib.System Unit Nat Unit :=
  ⟨(),fun _ _ => some ⟨(),[]⟩⟩

def patrol : Routine Unit Nat Nat where
  initial := 0
  tick station _ :=
    (.running station,if station == 3 then 1 else station+1)

#guard patrol.inspect world 3 == .cutoff ((),3)
#guard patrol.inspect world 4 == .cycle 1 4 ((),1)

def shift : Routine Unit Nat Nat where
  initial := 0
  tick station _ :=
    if station == 3 then (.success,0) else (.running station,station+1)

#guard shift.inspect world 4 == .stopped 3 ((),3) .success
end PlanningExamples.DetectARoutineThatKeepsRunning
```

`Routine.inspect` runs from the initial world and memory without external inputs. Include any clock, random seed or pending event that affects the next decision in the state. Signals are outputs. If they affect later choices, model their effects in the world transition.

- `.stopped i state reason` records the state before attempt `i`, counting from zero. The reason is success, failure or a rejected action.
- `.cycle i j state` means the first repeat occurred after `j` accepted actions. The period is `j - i`. A repeat at the limit still counts. `Routine.cycle_running` proves every future tick requests an accepted action. A patrol may require this behavior. A finite job may forbid it.
- `.cutoff state` leaves the next decision unknown. A limit of zero always returns the initial state this way.

For other deterministic systems, use `Orbit.scan next start limit`. Return `.ok state` to continue or `.error reason` to stop. The scan stores the first index of each visited state. `Orbit.scan_spec` proves that all states before the first repeat are distinct. `Orbit.periodic` and `Orbit.forever` show that the cycle repeats indefinitely.

## Query a distant tick
%%%
tag := "planning-query-a-distant-tick"
%%%

A moving platform visits stops 0 and 1 once, then cycles through stops 2, 3 and 4. Cache the first five transitions to query any later tick.

Import `Gamelib.Verification.Orbit`.

```lean
namespace PlanningExamples.QueryADistantTick
open Gamelib

def platform (stop : Nat) : Except Unit Nat :=
  .ok (if stop == 4 then 2 else stop+1)

def route := Orbit.prepare platform 0 5
#guard route.result == .cycle 2 5 2
private def checkResult1 : Bool :=
  match route.get? (10^30) with
    | some (.ok 4) => true
    | _ => false
#guard checkResult1
#guard ((Orbit.prepare platform 0 4).get? 5).isNone
end PlanningExamples.QueryADistantTick
```

`Orbit.prepare` records each state before an accepted transition. The table's `result` holds the final observation. `get?` uses the period to index the array and never calls the transition function again. `Orbit.get?_spec` proves agreement with direct execution for tables produced by `prepare`.

Tick zero is the initial state. A stop at index `i` leaves the state at tick `i` available as `some (.ok state)`. From tick `i+1` onward the answer is `some (.error reason)`. A cutoff leaves only ticks strictly beyond the limit unknown (`none`). Use `Routine.timeline` for the same queries on an autonomous AI. Its states pair the world with the routine's memory.

# Revise a timetable without moving past appointments
%%%
tag := "planning-revise-a-timetable-without-moving-past-appointments"
%%%

Use `Agenda.revise` to schedule shared appointments in priority order.
An entry reserves every resource in its visit for the same half-open
window. Use distinct resource keys for people, rooms and equipment.

A shift occupies the guide until tick 10. A new duty takes the next tick.
The guide needs two ticks to reach the meeting site, so the earliest
meeting starts at tick 13.

Import `Gamelib.Time.Agenda`.

```lean
namespace PlanningExamples.ReviseATimetableWithoutMovingPastAppointments
open Gamelib Agenda

inductive Resource where
  | guide | guest | room
  deriving DecidableEq

def day : Agenda Resource Nat where
  fromTick := 10
  travel r a b := if r == .room || a == b then some 0 else some 2

def previous : List (Entry String Resource Nat) :=
  [("shift",⟨⟨8,10,by decide⟩,0,[.guide]⟩)]

def duty : Request String Resource Nat :=
  ⟨"duty",[⟨⟨10,11,by decide⟩,0,[.guide]⟩]⟩

def meeting : Request String Resource Nat :=
  ⟨"meeting",[13,10,12].map fun t =>
    ⟨⟨t,t+1,by omega⟩,1,[.guide,.guest,.room]⟩⟩

private def checkResult1 : Bool :=
  match day.revise previous [duty,meeting.prefer (Visit.shift 10)] with
    | none => false
    | some out =>
      out.state.map (fun (id,v) => (id,v.slot.start)) ==
        [("shift",8),("duty",10),("meeting",13)] &&
      out.signals.map Decision.skipped ==
        [[],[.conflict "shift" .guide,.conflict "duty" .guide]]
#guard checkResult1
end PlanningExamples.ReviseATimetableWithoutMovingPastAppointments
```

`fromTick` is the first editable tick. Entries starting earlier stay fixed,
including visits still in progress. To freeze visits starting now, use
`now + 1`. Submit every future appointment you want to keep. Omitted
future entries disappear. Conflicting fixed entries make `revise` return
`none`. Use `system` directly only with consistent fixed entries.

The planner processes requests in list order. For each choice it checks
the cutoff, then accepted entries in order. A repeated ID or an unavailable
shared resource blocks the choice. `travel resource fromPlace toPlace`
returns the required gap in ticks, or `none` for an impossible trip.
Use minimum travel times including transfers because the planner checks
every pair of visits sharing a resource. A place label alone does not
reserve a room. Include the room in the resource list to reserve it.

Each decision records one reason per skipped choice, in preference order.
`chosen = none` means no choice fit. `Request.prefer` sorts by increasing
cost with input order breaking ties. `Visit.shift` measures the absolute
change in start time. `prefer_minimum` proves that the selected choice
minimizes cost given the entries already accepted. Earlier decisions stay
fixed even if moving one would let more requests fit.

`revise_spec` proves that successful revisions preserve the frozen entries
and satisfy all pairwise constraints. `revise_iff` guarantees a decision for
each request in order when the frozen history is valid.

## Optimize appointments across the whole timetable
%%%
tag := "planning-optimize-appointments-across-the-whole-timetable"
%%%

Use `Agenda.optimize` when an earlier choice may move to make room for a
later request. A tutor can meet at tick 3 or 4. A rehearsal needs the same
room at tick 3. Taking the tutor's first choice would cancel the rehearsal.

Import `Gamelib.Time.AgendaPlan`.

```lean
namespace PlanningExamples.OptimizeAppointmentsAcrossTheWholeTimetable
open Gamelib Agenda

def day : Agenda String Unit := {}
def room (t : Nat) : Visit String Unit := ⟨⟨t,t+1,by omega⟩,(),["studio"]⟩
def tutor : Request String String Unit := ⟨"tutor",[room 3,room 4]⟩
def rehearsal : Request String String Unit := ⟨"rehearsal",[room 3]⟩
def policy : Policy String String Unit where
  cancel id := if id == "rehearsal" then none else some 5
  cost _ v := Visit.shift 3 v

private def checkResult1 : Bool :=
  match day.optimize [] policy [tutor,rehearsal] with
    | some (picks,1) =>
      (day.timetable [] picks).map (fun (id,v) => (id,v.slot.start)) ==
        [("tutor",4),("rehearsal",3)]
    | _ => false
#guard checkResult1

def recording : Request String String Unit := ⟨"recording",[room 3]⟩
def mandatory : Policy String String Unit := {cancel := fun _ => none}
#guard (day.isolate [] mandatory [tutor,rehearsal,recording]).map
  (List.map Request.id) == some ["rehearsal","recording"]
end PlanningExamples.OptimizeAppointmentsAcrossTheWholeTimetable
```

Moving the tutor costs one. Cancelling the tutor costs five. Returning
`none` from `cancel` makes the rehearsal mandatory. For a maximum number
of visits, pass `{}` as the policy. This charges one per cancellation and
zero per visit (`most_visits`).

The result pairs one pick per request with the minimum total cost.
A pick keeps its request ID even when its visit is `none`. Equal totals
favor the first combination in request and choice order, with cancellation
last. `timetable` preserves the frozen history and appends selected visits
in request order. `optimize_spec` compares the result with every feasible
combination. The search prunes incompatible choices and uses cost lower
bounds, but the number of combinations can still grow exponentially.

If optimization returns `none`, call `isolate` with the same arguments.
An empty conflict means the frozen history itself is invalid. Otherwise
every proper sublist of the reported conflict has a solution
(`isolate_minimal`). Another conflict may involve fewer requests.
When the timetable is feasible, `isolate` returns `none`.

## Split independent appointments before optimization
%%%
tag := "planning-split-independent-appointments-before-optimization"
%%%

Use `Agenda.optimizeGroups` when conflicts cluster around separate rooms,
people or time periods. The planner links two requests if any pair of
available choices conflicts. It follows indirect links too. A guide who
can work in either of two rooms can connect both rooms' schedules.

Import `Gamelib.Time.AgendaPlan`.

```lean
namespace PlanningExamples.SplitIndependentAppointmentsBeforeOptimization
open Gamelib Agenda

def day : Agenda Nat Unit := {}
def booking (id room : Nat) : Request Nat Nat Unit :=
  ⟨id,[⟨⟨2,3,by decide⟩,(),[room]⟩]⟩

def meetings := [booking 1 10,booking 2 20,booking 3 10,booking 4 20]

private def checkResult1 : Bool :=
  match day.optimizeGroups [] {} meetings with
    | some (xs,2) =>
      xs.map Prod.fst == [1,2,3,4] &&
      (day.timetable [] xs).map Prod.fst == [1,2]
    | _ => false
#guard checkResult1
end PlanningExamples.SplitIndependentAppointmentsBeforeOptimization
```

Each group uses the same frozen history. The planner restores request
order and checks the combined picks against every pairwise rule.
`Agenda.optimizeGroups_cost` proves that both planners agree on feasibility
and minimum total cost. `Agenda.optimizeGroups_spec` certifies the returned
picks. Group discovery adds work when most requests are connected, and
search can still be exponential within a group.

For other assignment problems, `Assignment.minimizeComponents` takes a
pairwise compatibility test, a cost per candidate and a list of rows.
It checks both directions when grouping and applies the rule in original
row order when selecting. Use `Assignment.minimizeWithin` for constraints
that span groups, such as a shared quota.

## Notify players about visible timetable changes
%%%
tag := "planning-notify-players-about-visible-timetable-changes"
%%%

A meeting can move, change location or disappear from a player's calendar.
Use `Bulletin` to compare the fields the player can see. This calendar
shows only the start time and place for visits involving the player.
Participant changes alone stay silent.

Import `Gamelib.Simulation.Bulletin`, `Gamelib.Time.Agenda`, `Gamelib.Logic.Decision`.

```lean
namespace PlanningExamples.NotifyPlayersAboutVisibleTimetableChanges
open Gamelib

abbrev Timetable := List (Agenda.Entry String String String)
abbrev PublicVisit := Nat × String

def calendar : Bulletin Timetable String PublicVisit where
  keys := ["lesson","rehearsal"]
  read entries id := do
    let v ← entries.lookup id
    guard (v.resources.contains "player")
    return (v.slot.start,v.place)

def old : Timetable :=
  [("lesson",⟨⟨2,3,by decide⟩,"studio",["player","tutor"]⟩),
   ("rehearsal",⟨⟨4,5,by decide⟩,"hall",["band"]⟩)]
def revised : Timetable :=
  [("lesson",⟨⟨6,7,by decide⟩,"hall",["player","tutor"]⟩)]

def labels : Decision (Bulletin.Notice String PublicVisit) String :=
  [onValue "hidden" (fun n => n.after.isNone) "Removed from calendar",
   onValue "visible" (fun n => n.before.isNone) "Added to calendar",
   onValue "time" (fun n => n.before.map Prod.fst != n.after.map Prod.fst) "Time changed",
   onValue "place" (fun _ => true) "Location changed"]

def notices := calendar.diff old revised
#guard notices == [⟨"lesson",some (2,"studio"),some (6,"hall")⟩]
#guard notices.filterMap (Decision.run labels) == ["Time changed"]
end PlanningExamples.NotifyPlayersAboutVisibleTimetableChanges
```

The lesson changed both time and place. The first matching decision row
selects one label. The rehearsal was never visible, so removing it produces
no notice. A removal means the player lost visibility. The event alone
cannot tell whether anyone cancelled the meeting.

Use stable IDs in `keys` to set the display order. Only the first occurrence
of each key counts. `Bulletin.diff_congr` proves that identical public views
before and after produce identical ordered notices. The projection controls
which facts become public. Keep private fields out of its return value.

`calendar.system game` emits notices after each accepted action and preserves
the source game's endpoint and rejected inputs. Its state still contains
the full timetable. Give the UI the public view and notices only.
`Bulletin.apply_run` proves that folding the notices with `Bulletin.applyNotice`
reconstructs the final view. The fold checks the old value and rejects
no-op updates. It cannot detect a lost sequence that returns to the same value.

# Check warning changes against each input
%%%
tag := "planning-warning-batches"
%%%

A dispatch game shows a yellow warning when the balance goes negative and a red warning when debt exceeds half the current limit. At settlement the company closes only when debt exceeds the full limit. A change in operating costs can move the warning even if the player spends nothing.

Import `Gamelib.Simulation.Bulletin`.

```lean
namespace PlanningExamples.WarningBatches
open Gamelib

structure Company where
  balance : Int
  dailyCost : Nat
  closed : Bool := false

inductive Action where
  | post (amount : Int)
  | resize (cost : Nat)
  | settle

inductive Warning where
  | yellow | red
  deriving DecidableEq

def debt (s : Company) := (-s.balance).toNat

def game : Gamelib.System Company Action String where
  initial := ⟨0,5,false⟩
  step s a := if s.closed then none else
    match a with
    | .post n => some ⟨{s with balance := s.balance + n},["posted"]⟩
    | .resize cost => some ⟨{s with dailyCost := cost},["resized"]⟩
    | .settle => some ⟨{s with closed := decide (debt s > 2 * s.dailyCost)},["settled"]⟩

def display : Bulletin Company Unit Warning where
  keys := [()]
  read s _ := if debt s == 0 then none
    else if debt s > s.dailyCost then some .red else some .yellow

def path : List Action := [.post (-5),.settle,.resize 4,.post 5]
def batches : List (List (Bulletin.Notice Unit Warning)) :=
  [[⟨(),none,some .yellow⟩],[],[⟨(),some .yellow,some .red⟩],[⟨(),some .red,none⟩]]

#guard ((display.withNotices game).replay path).any fun out =>
  out.signals.filterMap Sum.getLeft? == ["posted","settled","resized","posted"] &&
  out.signals.filterMap Sum.getRight? == batches
#guard display.auditBatches game game.initial path batches == .matched
#guard display.auditBatches game game.initial path [[],[],[],[]] ==
  .mismatch ⟨0,some [⟨(),none,some .yellow⟩],some []⟩
#guard (game.replay [.post (-10),.settle]).any fun c => !c.state.closed
#guard (game.replay [.post (-11),.settle]).any fun c => c.state.closed
#guard display.auditBatches game game.initial [.post (-11),.settle,.post 1] [] ==
  .rejected
end PlanningExamples.WarningBatches
```

{name Gamelib.Bulletin.withNotices}`Bulletin.withNotices` appends one batch after each accepted input's game signals. Send only the right channel to the display. The left channel can contain private events. {name Gamelib.Bulletin.withNotices_game}`Bulletin.withNotices_game` recovers the game run, including any rejection. {name Gamelib.Bulletin.withNotices_spec}`Bulletin.withNotices_spec` proves that replaying the batches reconstructs the final public view.

Use {name Gamelib.Bulletin.auditBatches}`Bulletin.auditBatches` to catch mistakes that leave the final display unchanged. The example starts and ends without a warning, yet four silent batches miss both colors. {name Gamelib.Bulletin.auditBatches_spec}`Bulletin.auditBatches_spec` identifies the first unequal batch at a zero-based input index. A missing batch differs from an empty one. If the game rejects any input, the audit reports rejection before comparing batches.

# Find the maximum reachable value
%%%
tag := "planning-find-the-maximum-reachable-value"
%%%

A meter starts at zero and holds up to five charges. An input either adds two charges or empties the meter. Two inputs reach four. Three reach five, and further inputs cannot exceed it.

Import `Gamelib.Verification.Reachability`.

```lean
namespace PlanningExamples.FindTheMaximumReachableValue
open Gamelib

def meter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s add => some ⟨if add then min 5 (s+2) else 0,[]⟩⟩

#guard meter.peak [false,true] 2 id == .throughLimit 4 [true,true]
#guard meter.peak [false,true] 3 id == .exact 5 [true,true,true]
#guard meter.peak [false] 3 id == .exact 0 []

example (s : Nat) (reachable : meter.Reachable s) : s ≤ 5 := by
  have result : meter.peak [false,true] 3 id = .exact 5 [true,true,true] := by native_decide
  exact meter.peak_le result (fun _ _ a _ _ => by cases a <;> simp) reachable
end PlanningExamples.FindTheMaximumReachableValue
```

Supply actions, an inclusive input limit and a state measurement with a total order. The search includes the initial state. `System.peak_sound` proves that the returned path reaches the reported value with the fewest actions. If several shortest paths reach the maximum, any one can appear.

An `.exact` result bounds all finite replays over the supplied actions. A `.throughLimit` result bounds replays up to the input limit. Treat `.invalidCertificate` as inconclusive. Use `System.peak_le` with an action coverage proof to extend an exact maximum to all reachable states. The example uses `native_decide` for the concrete computation.

# Find rooms without a way back
%%%
tag := "planning-find-rooms-without-a-way-back"
%%%

The player can enter the cave from camp. Two rows assign different destinations to the same exit action. The first sends the player back into the cave.

Import `Gamelib.Verification.Flow`.

```lean
namespace PlanningExamples.CaveExit
open Gamelib

def rooms := ["camp", "cave", "tower"]
def doors : Transitions String String :=
  [⟨"camp", "enter", "cave"⟩, ⟨"cave", "exit", "cave"⟩, ⟨"cave", "exit", "camp"⟩]

def report := doors.audit rooms "camp" ["camp"]
#guard report.collisions == [("cave", "exit")]
#guard report.stranded == ["cave"]
#guard report.unreachable == ["tower"]
#guard doors.follow "camp" ["enter", "exit"] == some "cave"
#guard (doors.follow "camp" ["exit", "enter"]).isNone

def fixed : Transitions String String :=
  [⟨"camp", "enter", "cave"⟩, ⟨"cave", "exit", "camp"⟩]
#guard (fixed.audit rooms "camp" ["camp"]).stranded == []

example (room : String) (path : PathTo fixed.effective.neighbors "camp" room) :
    PathTo fixed.effective.neighbors room "camp" := by
  have safe := (fixed.stranded_eq_nil_iff rooms "camp" ["camp"]).mp (by decide)
  simpa using safe room path

example (inputs : List String) (room : String) (h : fixed.follow "camp" inputs = some room) :
    ∃ more, fixed.follow "camp" (inputs ++ more) = some "camp" := by
  have extend := (fixed.stranded_eq_nil_iff_follow rooms "camp" ["camp"]).mp (by decide)
  simpa using extend inputs room h
end PlanningExamples.CaveExit
```

{name Gamelib.Transitions.audit}`Transitions.audit` follows the first matching row for each state and action. {name Gamelib.Transitions.follow}`Transitions.follow` replays the inputs in order. The first trace ends in the cave. The second starts with an exit from camp, where no exit row applies, so the whole trace fails.

{name Gamelib.Transitions.mem_collisions}`Transitions.mem_collisions` counts repeated state and action pairs even when the destinations agree. {name Gamelib.Transitions.mem_undeclared}`Transitions.mem_undeclared` includes references from rows that never win.

The tower cannot trap the player because no route reaches it. Removing the first exit row restores the route to camp.

{name Gamelib.Transitions.stranded_eq_nil_iff}`Transitions.stranded_eq_nil_iff` converts the empty report field into a proof for every reachable room. The player can choose a route back. The theorem allows the player to stay away indefinitely if other actions permit it.

{name Gamelib.Transitions.mem_unreachable}`Transitions.mem_unreachable` covers declared rooms. {name Gamelib.Transitions.mem_stranded}`Transitions.mem_stranded` also covers rooms that appear only in the transition table, the starting room or the goals. A goal has a zero-step route to itself. With no goals, every reachable room is stranded.

Use {name Gamelib.Transitions.stranded_eq_nil_iff_follow}`Transitions.stranded_eq_nil_iff_follow` for recorded inputs. Every accepted trace in the repaired table admits a continuation to camp. A trace that ends at camp needs no further inputs.

## Check every button against a transition table
%%%
tag := "planning-table-buttons"
%%%

Opening the shop should replace the shop button with a back button. One layout leaves the shop button active. Another hides the back button. Both faults need one successful input to reach the shop and a second attempt to expose the mismatch.

Import `Gamelib.Verification.FlowRoute`.

```lean
namespace PlanningExamples.ShopButtons
open Gamelib

def rows : Transitions String String :=
  [⟨"home","shop","store"⟩, ⟨"store","back","home"⟩]

def panel (screen : String) :=
  if screen == "home" then ["shop"] else ["back"]

def stale (screen : String) :=
  if screen == "store" then ["shop","back"] else panel screen

def hidden (screen : String) :=
  if screen == "store" then [] else panel screen

#guard rows.diagnoseAvailability stale "home" 1 == .cutoff
#guard rows.diagnoseAvailability stale "home" 2 ==
  .rejected ["shop"] "store" "shop" (.unexpectedRejection "shop")
#guard rows.diagnoseAvailability hidden "home" 2 ==
  .failed ["shop"] "store" "back" "home" [] (.unexpectedAcceptance "back")

example {path : List String} {screen : String}
    (run : rows.follow "home" path = some screen) (action : String) :
    action ∈ panel screen ↔ ∃ target, rows.step screen action = some target :=
  rows.availability_iff panel "home" 2 (by native_decide) run action

end PlanningExamples.ShopButtons
```

{name Gamelib.Transitions.availabilityAttempts}`Transitions.availabilityAttempts` lists enabled buttons first, then the remaining table actions at that screen. Repeated actions keep their first position. The first matching table row determines the destination. Each action that either side allows appears in the search.

{name Gamelib.Transitions.diagnoseAvailability}`Transitions.diagnoseAvailability` checks both directions. The hidden back action still gets tested because the table accepts it. An action absent on both sides needs no test. {name Gamelib.Transitions.availability_iff}`Transitions.availability_iff` turns an unreachable result into agreement after every successful replay from the chosen start, including the empty replay.

This check compares enabled actions. Use {ref "controls-pointer-availability"}[pointer availability] to check whether a player can click them. For a game with custom step logic, use {ref "verification-button-availability"}[state-dependent attempts].

## Repair enabled buttons across reachable screens
%%%
tag := "planning-repair-buttons"
%%%

The home screen still shows a retired sale button and lacks the shop button. Inside the shop, the receipt screen has no way back. The table defines which actions the UI must offer, so the audit can find both problems even while the shop is inaccessible through the UI.

Import `Gamelib.Verification.FlowRoute`.

```lean
namespace PlanningExamples.RepairButtons
open Gamelib

def rows : Transitions String String :=
  [⟨"home","shop","store"⟩, ⟨"store","buy","receipt"⟩,
   ⟨"store","back","home"⟩, ⟨"receipt","back","store"⟩]

def panel : String → List String
  | "home" => ["sale"]
  | "store" => ["back","buy"]
  | "receipt" => []
  | _ => ["debug"]

def edits := rows.buttonChanges panel "home"
def fixed := Transitions.applyButtonChanges panel edits

#guard rows.reachableStates "home" == ["home","store","receipt"]
#guard edits == [("home",⟨["shop"],["sale"]⟩),("receipt",⟨["back"],[]⟩)]
#guard fixed "store" == ["back","buy"]
#guard fixed "receipt" == ["back"]
#guard fixed "tools" == ["debug"]
#guard rows.buttonChanges fixed "home" == []

example {path : List String} {screen : String}
    (run : rows.follow "home" path = some screen) (a : String) :
    a ∈ fixed screen ↔ ∃ t, rows.step screen a = some t :=
  (rows.buttonChanges_eq_nil_iff fixed "home").mp (rows.apply_buttonChanges panel "home") path screen run a

end PlanningExamples.RepairButtons
```

{name Gamelib.Transitions.buttonChanges}`Transitions.buttonChanges` checks the start and all states reachable through first-match table transitions. It needs no depth limit. Screens appear in first mention order after the start. Each affected screen gets one pair of lists. Enable missing actions in table order and disable stale actions in button order.

{name Gamelib.Transitions.applyButtonChanges}`Transitions.applyButtonChanges` returns a new button function. It removes every occurrence of a disabled action, preserves the order and multiplicity of retained actions and appends new actions. Unlisted screens keep their original buttons. The transition table stays unchanged.

{name Gamelib.Transitions.buttonChangesAt_minimal}`Transitions.buttonChangesAt_minimal` proves that any edit using these operations to restore agreement on a screen must include each reported change. This guarantee concerns action membership. It leaves button placement, labels and duplicate retained controls to the UI design.

## Reproduce a trap with the fewest inputs
%%%
tag := "planning-shortest-trap"
%%%

A one-way lift leaves the lobby. The player can also enter a gallery and walk back through a hall. The gallery takes two moves to escape, while the lift has no return route.

Import `Gamelib.Verification.FlowRoute`.

```lean
namespace PlanningExamples.Lift
open Gamelib

def mapRows : Transitions String String :=
  [⟨"lobby", "walk", "gallery"⟩, ⟨"gallery", "turn", "hall"⟩,
   ⟨"hall", "return", "lobby"⟩, ⟨"gallery", "descend", "pit"⟩,
   ⟨"lobby", "lift", "pit"⟩]

#guard mapRows.findStranded "lobby" ["lobby"] 0 == .cutoff
#guard mapRows.findStranded "lobby" ["lobby"] 1 == .found ["lift"]
#guard mapRows.follow "lobby" ["lift"] == some "pit"
#guard mapRows.findStranded "pit" ["lobby"] 0 == .found []
#guard mapRows.findRoute "gallery" 2 (· == "lobby") == .found ["turn", "return"]

def repaired := mapRows ++ [Edge.mk "pit" "climb" "hall"]
#guard repaired.findStranded "lobby" ["lobby"] 1 == .unreachable
end PlanningExamples.Lift
```

{name Gamelib.Transitions.findStranded}`Transitions.findStranded` bounds the number of inputs to reach the trap. It considers escape paths of any finite length. The repaired pit remains safe even though climbing out and returning to the lobby takes two inputs. The search checks the start before consuming input and breaks ties in table order.

{name Gamelib.Transitions.findStranded_sound}`Transitions.findStranded_sound` proves that a returned trace is shortest and admits no continuation to a goal. A cutoff rules out traces through the inclusive limit. An unreachable result rules them out at every depth. An invalid certificate gives no guarantee. Use {name Gamelib.Transitions.findRoute}`Transitions.findRoute` with a state predicate to search for a specific destination. Both searches require a hashable state type.

## Repair escape routes within a budget
%%%
tag := "planning-repair-escapes"
%%%

A lift drops the player into a pit. A direct return costs five units of level design work. Two smaller changes cost one each. A free shortcut from the lobby opens a second trap.

Import `Gamelib.Verification.FlowRepair`.

```lean
namespace PlanningExamples.EscapeRepair
open Gamelib

def current : Transitions String String := [⟨"lobby", "lift", "pit"⟩]
def options : Transitions String String :=
  [⟨"pit", "warp", "lobby"⟩, ⟨"pit", "climb", "hall"⟩,
   ⟨"hall", "walk", "lobby"⟩, ⟨"lobby", "slide", "cellar"⟩]

def cost (row : Edge String String) : Nat :=
  match row.action with
  | "warp" => 5
  | "slide" => 0
  | _ => 1

def repair := current.repairEscapes? "lobby" ["lobby"] options cost
#guard (repair 1).isNone
#guard (repair 5).map (List.map Edge.action) == some ["climb", "walk"]
#guard (repair 2).any fun rows =>
  (current ++ rows).follow "lobby" ["lift", "climb", "walk"] == some "lobby"
#guard ((current ++ options).audit [] "lobby" ["lobby"]).stranded == ["cellar"]
end PlanningExamples.EscapeRepair
```

Append the returned rows in order. {name Gamelib.Transitions.follow_append_rows}`Transitions.follow_append_rows` proves that every previously accepted trace keeps its endpoint. An existing row takes priority over a proposed row with the same source and action.

{name Gamelib.Transitions.repairEscapes_spec}`Transitions.repairEscapes_spec` guarantees minimum total cost among the supplied subsequences. Ties favor skipping the first row where two choices differ. The budget includes its endpoint. An empty list means the current table already works. A result of `none` rules out affordable repairs using these proposals. With no goals, even the empty trace has no continuation to a goal.

Keep the candidate list small. The search can check exponentially many subsequences because adding another row can create a new trap. Use {ref "planning-shortest-trap"}[the shortest trap search] to investigate an unsuccessful design.

# Check for an escape from every reachable state
%%%
tag := "planning-check-for-an-escape-from-every-reachable-state"
%%%

A menu opens settings with `true` and returns home with `false`. Disabling the return action traps the player after a single input. The initial state already satisfies the goal, so checking only whether the player can reach home at least once would miss the bug.

Import `Gamelib.Verification.Recovery`.

```lean
namespace PlanningExamples.CheckForAnEscapeFromEveryReachableState
open Gamelib

def menu (broken : Bool) : Gamelib.System Bool Bool Unit :=
  ⟨false,fun shown openIt =>
    if shown == openIt || (shown && broken) then none else some ⟨openIt,[]⟩⟩

def keys := [false,true]
def home (shown : Bool) := !shown

private def checkResult1 : Bool :=
  match (menu true).recovery keys 1 home with
    | .trapped path => path == [true]
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match (menu false).recovery keys 1 home with
    | .safe distances =>
      distances[true]? == some 1 &&
      (menu false).recoveryKeys keys distances true == [false]
    | _ => false
#guard checkResult2
end PlanningExamples.CheckForAnEscapeFromEveryReachableState
```

Pass the allowed actions, an inclusive exploration depth and a goal predicate. Use the same check on a controller from `Panel.modalController` with a goal such as `fun x => x.1.callers.isEmpty` to check whether the player can close all dialogs.

:::table +header
*
  * Result
  * Meaning
*
  * `.safe distances`
  * Every reachable state has a route to a goal. The table gives the minimum number of actions from each such state.
*
  * `.trapped path`
  * Replaying the path reaches a state from which no continuation can reach a goal, even beyond the search limit.
*
  * `.cutoff`
  * The search reached its limit without certifying a trap or recovery from every state.
*
  * `.invalidCertificate`
  * Verification failed. The result gives no verdict.
:::

The search follows transitions backward from goals. It also treats edges leaving the explored region as possible exits. A closed trap on another branch can still yield a witness. All guarantees concern the supplied actions. A player who can exit may still choose to stay indefinitely.

`recovery_sound` proves the trap guarantee or validates the distance table. For a checked table, `recovery_replay` covers every successful replay. `recovery_witness` and `recovery_distance` prove that the recorded length is attainable and minimal. `mem_recoveryKeys` characterizes the first actions of all shortest escapes. At a goal the distance is zero and the list is empty.

# Check for a way back without a purchase
%%%
tag := "planning-check-for-a-way-back-without-a-purchase"
%%%

A shop opens with Confirm. Pressing Confirm again buys the item and closes the shop. A controller with only that key can reach home, but the player cannot cancel.

Import `Gamelib.Verification.Recovery`.

```lean
namespace PlanningExamples.CheckForAWayBackWithoutAPurchase
open Gamelib

def shop : Gamelib.System Bool String String where
  initial := false
  step shown key := match shown,key with
    | false,"Confirm" => some ⟨true,["open"]⟩
    | true,"Confirm" => some ⟨false,["charge"]⟩
    | true,"Back" => some ⟨false,["cancel"]⟩
    | _,_ => none

def freeReturn (_ : Bool) (_ : String) (out : Change Bool String) :=
  !out.signals.contains "charge"

private def checkResult1 : Bool :=
  match shop.recoveryWith ["Confirm"] 1 (!·) freeReturn with
    | .trapped path => path == ["Confirm"]
    | _ => false
#guard checkResult1

def keys := ["Confirm","Back"]
#guard shop.worstRecoveryWith keys 1 (!·) freeReturn == .longest ["Confirm"] ["Back"]
private def checkResult2 : Bool :=
  match shop.recoveryWith keys 1 (!·) freeReturn with
    | .safe dist => (shop.permitting freeReturn).recoveryPath keys dist true == some ["Back"]
    | _ => false
#guard checkResult2
end PlanningExamples.CheckForAWayBackWithoutAPurchase
```

`System.recoveryWith` explores every setup allowed by the supplied keys. The return rule sees the state before each step, the input and the resulting state and events. It applies only on the way back. To protect inventory, for example, compare the item count before and after each step. A temporary decrease fails such a rule even if a later step replaces the item.

Use `worstRecoveryWith` to find the screen that takes the most inputs to leave under the return rule. In the example, Confirm opens the shop and Back closes it without charging the player. For a `.longest setup escape` result, replay `setup ++ escape` on the original system. The rule applies only to `escape`. The exploration limit bounds the setup length. A return may take more steps.

`worstRecoveryWith_sound` proves that the escape is shortest for that screen, every reachable state has a permitted escape at least as short, and no shorter setup reaches a state with the same maximum. `worstRecoveryWith_replay` proves that the combined replay reaches the goal and emits the setup events followed by the return events.

A `.trapped` path reaches a state with no permitted return of any length. For a `.safe` table, use `recoveryKeys` or `recoveryPath` on `shop.permitting freeReturn`. Querying the original system could recommend a forbidden action that happens to decrease the distance. The cutoff and certificate results have the same meanings as in `recovery`.

`recoveryWith_sound` checks the trap or the distance table, including coverage of setup moves. `recoveryWith_path` proves that after every successful setup the suggested path is shortest among permitted returns and replays with the same final state and events on the original system.

# Check recovery after a trigger
%%%
tag := "planning-check-recovery-after-a-trigger"
%%%

Use `System.recoveryWhen` when only some reachable states carry an
obligation. Here every player who earned a parcel must have a way to
collect it. Players who skipped the quest never earned it. Checking for
a route to payment from every state would flag that branch too.

Import `Gamelib.Simulation.Claims`, `Gamelib.Verification.Recovery`.

```lean
namespace PlanningExamples.CheckRecoveryAfterATrigger
open Gamelib

inductive Stage where
  | start | skipped | full | space
  deriving DecidableEq, Hashable

inductive Move where
  | skip | finish | clear
  deriving DecidableEq

def parcel : Claims Stage Move Unit Unit where
  game := ⟨.start,fun s a => match s,a with
    | .start,.inl .skip => some ⟨.skipped,[]⟩
    | .start,.inl .finish => some ⟨.full,[]⟩
    | .full,.inl .clear => some ⟨.space,[]⟩
    | .space,.inr () => some ⟨.full,[()]⟩
    | _,_ => none⟩
  eligible := fun s _ => s == .full || s == .space

def game := parcel.system []
def actions : List (Move ⊕ Unit) := [.inl .skip,.inl .finish,.inl .clear,.inr ()]
def paid (s : Stage × List Unit) := s.2.contains ()
def pending (s : Stage × List Unit) := parcel.eligible s.1 () && !paid s

#guard game.worstRecoveryWhen actions 5 pending paid ==
  some (.longest [.inl .finish] [.inl .clear,.inr ()])

private def checkResult1 : Bool :=
  match game.recoveryWhen actions 5 pending paid with
    | .safe [.inl .finish] dist =>
      game.recoveryPath actions dist (.full,[]) == some [.inl .clear,.inr ()]
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match game.recoveryWhen actions 5 pending paid
      (fun _ a _ => a != .inl .clear) with
    | .trapped [.inl .finish] => true
    | _ => false
#guard checkResult2
end PlanningExamples.CheckRecoveryAfterATrigger
```

The optional rule limits only the continuation. To replay a suggested
route under that rule, use `(game.permitting allow).recoveryPath` with the
returned table and the same actions. Dropping the trigger during recovery
does not discharge the obligation. The continuation must reach the goal.

`System.recoveryWhen_sound` proves the following results for the supplied
actions and rules.

- `.inactive` means no input sequence reaches the trigger.
- `.safe setup dist` supplies a shortest path to a trigger and a table
  that yields a shortest permitted route from every reachable trigger state
  (`System.recoveryWhen_optimal`).
  The player can choose that route. They can also postpone the goal.
- `.trapped setup` supplies a path to a trigger from which no permitted
  continuation of any length reaches the goal.
- `.cutoff` and `.invalidCertificate` leave the question open.

## Measure the largest number of required inputs
%%%
tag := "planning-measure-the-largest-number-of-required-inputs"
%%%

In the parcel example, a player with space needs one action to claim the
reward. A player with a full inventory needs two. The result
`some (.longest setup rest)` gives the shortest setup for a worst case and a
shortest continuation from there. Only `rest.length` counts toward the input
budget. Replay `setup ++ rest` to reproduce both parts.

`System.worstRecoveryWhen_longest` proves that every reachable trigger state
admits a permitted continuation of at most `rest.length` actions and that
the reported state requires that many. A shorter setup can only reach a
trigger with a smaller minimum. Players who take detours can use more inputs.

If every trigger already satisfies the goal, the continuation is empty.
`none` means the trigger is unreachable. A trapped result retains the setup
that leads to the trap. Cutoff and certificate failures provide no bound.

See the example in {ref "planning-check-recovery-after-a-trigger"}[Check recovery after a trigger].

## Find the shortest setup that misses an input budget
%%%
tag := "planning-find-the-shortest-setup-that-misses-an-input-budget"
%%%

A player who opens a menu from the map must be able to return to the map
in one action. The same rule applies to the journal. A shortcut always
opens the map, so it helps only players who started there.

Import `Gamelib.Verification.Recovery`.

```lean
namespace PlanningExamples.FindTheShortestSetupThatMissesAnInputBudget
open Gamelib

inductive Screen where
  | map | journal
  deriving DecidableEq, Hashable

inductive Button where
  | journal | openMenu | back | shortcut
  deriving DecidableEq

abbrev View := Screen × Nat

def ui : Gamelib.System View Button Unit where
  initial := (.map,0)
  step s a := match a with
    | .journal => if s.2 == 0 then some ⟨(.journal,0),[]⟩ else none
    | .openMenu => some ⟨(s.1,min 2 (s.2+1)),[]⟩
    | .back => some ⟨(s.1,s.2-1),[]⟩
    | .shortcut => some ⟨(.map,0),[]⟩

def buttons := [Button.journal,.openMenu,.back,.shortcut]
def inMenu (s : View) : Bool := s.2 > 0
def returned (start last : View) := start.1 == last.1 && last.2 == 0

#guard ui.recoveryMiss buttons 4 inMenu returned (fun _ => 1) ==
  .found [.journal,.openMenu,.openMenu]
#guard ui.recoveryMiss buttons 4 inMenu returned
    (fun s => if s.1 == .journal then 2 else 1) == .unreachable
end PlanningExamples.FindTheShortestSetupThatMissesAnInputBudget
```

The first argument to `returned` stays fixed throughout the return.
The budget counts only return actions. An optional final predicate can
restrict which transitions are legal during the return. A zero budget
requires the goal to hold at the trigger itself.

`System.recoveryMiss_sound` certifies a shortest failing setup for
`.found`. A failure can mean the route is too long or that no route exists.
`.unreachable` excludes failures at all depths, including when the trigger
never fires. `.cutoff` excludes failures through the inclusive setup limit.
`System.recoveryMiss_pass` gives a continuation within budget for each
trigger covered by either result. An invalid certificate gives no guarantee.

The search checks each trigger state with a separate bounded search.
For one state use `System.canEscape`. For a shared goal and distances
from every trigger, use `System.recoveryWhen`.

# Find the longest return to a goal
%%%
tag := "planning-find-the-longest-return-to-a-goal"
%%%

A quick menu jumps directly from home to any of three screens. The back button moves up only one level. A player can reach screen 3 in one press and needs three more to return.

Import `Gamelib.Verification.Recovery`.

```lean
namespace PlanningExamples.FindTheLongestReturnToAGoal
open Gamelib

def screens : Gamelib.System Nat Nat Unit where
  initial := 0
  step s a :=
    if s == 0 && a ≤ 3 then some ⟨a,[]⟩
    else if a == 0 then some ⟨s-1,[]⟩ else none

def keys := [0,1,2,3]
#guard screens.worstRecovery keys 1 (· == 0) == .longest [3] [0,0,0]
private def checkResult1 : Bool :=
  match screens.recovery keys 1 (· == 0) with
    | .safe distances =>
      screens.recoveryPath keys distances 2 == some [0,0] &&
      screens.recoveryPath keys distances 0 == some [] &&
      screens.recoveryPath keys distances 4 == none
    | _ => false
#guard checkResult1
end PlanningExamples.FindTheLongestReturnToAGoal
```

`worstRecovery` maximizes the shortest escape length over all reachable states. The input limit bounds the search from the initial state. The escape itself can take more inputs. The result `.longest setup escape` lets you replay the setup and then the escape. The theorem `worstRecovery_sound` proves that no shorter escape works there, every reachable state has an escape at least as short, and every shorter setup admits a strictly shorter escape. These claims cover the supplied actions.

The search preserves `.trapped`, `.cutoff` and `.invalidCertificate` from `recovery`. It checks the maximum with a second forward search after validating the distance table. For repeated queries from specific states, keep the table from `.safe` and pass it to `recoveryPath` with the same actions. It follows the first distance-decreasing action in list order at each step. `recoveryPath_spec` proves that the path reaches the goal in the recorded number of actions for each state in a checked table.

See {ref "economy-sum-production-and-consumption-over-many-cycles"}[production over many cycles] to measure resource changes along a repeating route.
