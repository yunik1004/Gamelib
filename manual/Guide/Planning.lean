import VersoManual
import Gamelib.AI.Perception
import Gamelib.AI.Flock
import Gamelib.Simulation.Policy
import Gamelib.Core.Probability.Expectation
import Gamelib.AI.Planning
import Gamelib.AI.Routine
import Gamelib.Logic.Decision
import Gamelib.Logic.Ranking
import Gamelib.Physics.ContactTime
import Gamelib.Physics.UnitDynamics
import Gamelib.Presentation.GuidedIK
import Gamelib.Presentation.FreeIK
import Gamelib.Physics.OrbitContact
import Gamelib.Simulation.Bulletin
import Gamelib.Simulation.Claims
import Gamelib.Space.Navigation
import Gamelib.Space.Network
import Gamelib.Space.Passage.Dash
import Gamelib.Space.Reverse
import Gamelib.Space.Route
import Gamelib.Time.Agenda
import Gamelib.Time.AgendaPlan
import Gamelib.Verification.CostRoute
import Gamelib.Verification.Flow
import Gamelib.Verification.FlowRepair.Indexed
import Gamelib.Verification.FlowRoute
import Gamelib.Verification.FlowRoute.Audit
import Gamelib.Verification.FlowRoute.Buttons
import Gamelib.Verification.FlowRoute.Indexed
import Gamelib.Verification.LoopRoute
import Gamelib.Verification.Observation.Availability
import Gamelib.Verification.Orbit.Basic
import Gamelib.Verification.Reachability
import Gamelib.Verification.Reachability.Resume
import Gamelib.Verification.Recovery
import Gamelib.Verification.StateSet
import Gamelib.Verification.Tradeoffs

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Planning routes and AI behavior" =>
%%%
tag := "planning"
%%%

# Choose a sound for a guard to investigate
%%%
tag := "planning-hear-signal"
%%%

A corridor carries sound from room 0 toward room 3. A guard in room 2 hears a bell two doors away and a knock one door away. A third sound comes from room 3, against the direction of the edges.

Import `Gamelib.Space.Navigation`.

```lean
namespace PlanningExamples.Guard
open Gamelib

def corridor : Network Nat := ⟨fun n => if n < 3 then [n+1] else []⟩
def sounds : List (Stimulus Nat) := [⟨"bell",0,2⟩, ⟨"knock",1,1⟩, ⟨"alarm",3,5⟩]

#guard (perceive corridor 2 sounds).map Stimulus.id == some "knock"
#guard (perceive corridor 2 [⟨"alarm",3,5⟩]).isNone

-- Both sounds originate in room 0. Only the bell reaches room 2.
def shared : List (Stimulus Nat) := [⟨"alarm",0,1⟩, ⟨"bell",0,2⟩]
#guard (perceiveIndexed corridor 2 shared).map Stimulus.id == some "bell"

example (xs : List (Stimulus Nat)) : perceiveIndexed corridor 2 xs = perceive corridor 2 xs :=
  perceiveIndexed_eq corridor 2 xs

def remembered : Memory String := ⟨"knock",10⟩
def investigate : Gate String := ⟨["on duty"], ["locked"], [["bell"], ["knock"]]⟩
def canLeave (now : Nat) (facts : List String) :=
  investigate.opened (facts ++ (remembered.recall now).toList)

#guard canLeave 9 ["on duty"]
#guard !canLeave 9 ["on duty", "locked"]
#guard !canLeave 10 ["on duty"]
end PlanningExamples.Guard
```

{name Gamelib.perceive}`perceive` measures the shortest directed path from each origin to the listener. A signal at exactly its radius qualifies. The nearest wins, with ties broken by ascending ID and then input order. {name Gamelib.perceive_eq_none_iff}`perceive_eq_none_iff` characterizes silence. {name Gamelib.perceive_spec}`perceive_spec` proves that the chosen signal comes from the input, reaches the listener and ranks at least as high as every other signal that reaches the listener. Compiled code keeps one candidate while scanning the signals. It runs a distance search for each signal.

When many signals share an origin, {name Gamelib.perceiveIndexed}`perceiveIndexed` searches once per origin up to the largest radius there. The alarm in room 0 still falls short. {name Gamelib.Network.distance_restrict}`Network.distance_restrict` shows that filtering the distance by a smaller radius gives the same result as a shorter search. {name Gamelib.perceiveIndexed_eq}`perceiveIndexed_eq` proves that both selectors return the same signal. Use `perceive` when origins are distinct to avoid building a hash table.

{name Gamelib.Memory.recall}`Memory.recall` forgets the sound at tick 10. {name Gamelib.Gate.opened}`Gate.opened` checks every required fact, rejects any forbidden fact and accepts either sound. With no alternative paths the guard only checks the required and forbidden facts.

# Choose a target by distance and health
%%%
tag := "planning-rank-target"
%%%

A sentry prefers the nearest enemy. Among enemies at the same distance, it chooses the one with the least health. If both values tie, the earlier entry wins.

Import `Gamelib.Logic.Ranking`.

```lean
namespace PlanningExamples.Targets
open Gamelib

structure Target where
  name : String
  distance : Nat
  health : Nat

def prefer : Target → Target → Bool :=
  preferBy [ascending Target.distance, ascending Target.health]

def enemies : List Target :=
  [⟨"scout",4,1⟩, ⟨"guard",2,8⟩, ⟨"archer",2,3⟩, ⟨"rider",2,3⟩]

#guard (bestBy? prefer enemies).map Target.name == some "archer"
#guard (bestBy? prefer []).isNone
end PlanningExamples.Targets
```

{name Gamelib.preferBy}`preferBy` compares keys from left to right. {name Gamelib.ascending}`ascending` puts smaller values first. {name Gamelib.bestBy?}`bestBy?` compares each new candidate with the current winner. A strict comparison would replace the winner on a tie.

For a total, transitive comparator, {name Gamelib.bestBy?_eq_head?_mergeSort}`bestBy?_eq_head?_mergeSort` proves that the scan returns the first entry of a stable sort. {name Gamelib.bestBy?_spec}`bestBy?_spec` proves that a result belongs to the input and wins or ties against every candidate.

# Check which rooms are beyond a patrol radius
%%%
tag := "planning-patrol-radius"
%%%

A guard can cross two doors per turn. Room 2 is exactly in range. Room 3 takes another step, and no hallway leads to room 4. Both rooms appear in the result because the search stops at the patrol radius.

Import `Gamelib.Space.Network`.

```lean
namespace PlanningExamples.Patrol
open Gamelib

def halls : Network Nat := ⟨fun n => if n < 3 then [n + 1, n + 1] else []⟩

#guard halls.distanceIndexed 0 2 2 == some 2
#guard (halls.distanceIndexed 0 3 2).isNone
#guard halls.unreachableIndexed 0 [3, 1, 4, 3, 0] 2 == [3, 4, 3]

example : halls.Walk 0 2 2 ∧ ∀ n, halls.Walk 0 2 n → 2 ≤ n := by
  exact ((halls.distance_eq_some_iff 0 2 2 2).mp (by decide)).2

example : ∀ n, halls.Walk 0 3 n → 2 < n := by
  exact (halls.distance_eq_none_iff 0 3 2).mp (by decide)

example (targets : List Nat) (limit : Nat) :
    halls.unreachableIndexed 0 targets limit =
      targets.filter (fun t => (halls.distance 0 t limit).isNone) := by
  rw [Network.unreachableIndexed_eq, Network.unreachable_eq_filter]

end PlanningExamples.Patrol
```

Count each directed door crossing as one edge. {name Gamelib.Network.Walk}`Network.Walk` records the exact number of edges. Use {name Gamelib.Network.distance_eq_some_iff}`distance_eq_some_iff` to prove that two crossings suffice for room 2 and that no shorter route exists. With {name Gamelib.Network.distance_eq_none_iff}`distance_eq_none_iff`, the failed search for room 3 rules out routes of at most two crossings. A longer route can still reach it.

For long routes or large target lists, {name Gamelib.Network.distanceIndexed}`distanceIndexed` and {name Gamelib.Network.unreachableIndexed}`unreachableIndexed` use hash sets to track visits. The latter checks all targets in one search and keeps both entries for room 3 in input order. On small maps, {name Gamelib.Network.distance}`distance` and {name Gamelib.Network.unreachable}`unreachable` can be faster because they skip the cost of building the sets.

# Find the nearest exit and replay the route
%%%
tag := "planning-nearest-exit"
%%%

The player starts in room 0. The first corridor leads to exit 7 in three moves. Exits 5 and 6 each take two moves. The map lists room 2 before room 1, so the player heads to exit 6.

Import `Gamelib.Space.Route`.

```lean
namespace PlanningExamples.NearestExit
open Gamelib

def rooms : Network Nat := ⟨fun room => match room with
  | 0 => [3, 2, 1]
  | 3 => [4]
  | 4 => [7]
  | 2 => [6]
  | 1 => [5]
  | _ => []⟩

def isExit (room : Nat) := [5, 6, 7].contains room

#guard rooms.route 0 isExit 3 == some [2, 6]
#guard rooms.route 0 isExit 2 == some [2, 6]
#guard rooms.route 0 isExit 1 == none
#guard rooms.route 6 isExit 0 == some []
#guard (rooms.route 0 isExit 2).bind (rooms.follow 0) == some 6
#guard rooms.follow 0 [2, 5] == none

example (dst limit : Nat) :
    (rooms.route 0 (· == dst) limit).map List.length = rooms.distance 0 dst limit :=
  rooms.route_length_eq_distance 0 dst limit

end PlanningExamples.NearestExit
```

{name Gamelib.Network.route}`Network.route` counts edges and includes the limit. It uses a hash set to track visited rooms. The steps omit the starting room, so an empty route succeeds when the player already stands at an exit. Pass the start and steps to {name Gamelib.Network.follow}`Network.follow` to check each door. Room 2 has no door to room 5, so that replay fails.

{name Gamelib.Network.route_sound}`route_sound` guarantees that replay reaches a matching room. {name Gamelib.Network.route_le}`route_le` bounds the number of moves by the search limit. {name Gamelib.Network.route_minimal}`route_minimal` rules out a shorter route to any matching room. By {name Gamelib.Network.route_none_iff}`route_none_iff`, a failed search rules out exits within the limit. Use {name Gamelib.Network.follow_walk}`follow_walk` to turn a successful replay into a walk of the same length.

# Reroute after a door closes
%%%
tag := "planning-blocked-route"
%%%

The player has reached room 3 when the door to exit 4 locks. Keep the two moves already spent and find an exit from room 3. The blocked move costs nothing in this example.

Import `Gamelib.Space.Route`.

```lean
namespace PlanningExamples.LockedDoor
open Gamelib

def building (locked : Bool) : Network Nat := ⟨fun room => match room with
  | 0 => [2]
  | 2 => [3]
  | 3 => if locked then [5] else [4, 5]
  | 5 => [6]
  | _ => []⟩

def isExit (room : Nat) := room == 4 || room == 6
def planned := [2, 3, 4]
def current := building true

#guard (building false).route 0 isExit 4 == some planned
theorem blocked : current.followChecked 0 planned = .error ⟨2, 3, 4⟩ := rfl

def reroute (budget : Nat) : Option (List Nat) :=
  match current.followChecked 0 planned with
  | .ok room => if isExit room && planned.length ≤ budget then some planned else none
  | .error e => do
    guard (e.index ≤ budget)
    let detour ← current.route e.source isExit (budget - e.index)
    return planned.take e.index ++ detour

#guard reroute 3 == none
#guard reroute 4 == some [2, 3, 5, 6]
#guard (reroute 4).bind (current.follow 0) == some 6

example (detour : List Nat) :
    current.follow 0 ([2, 3] ++ detour) = current.follow 3 detour := by
  exact current.follow_replace blocked detour

end PlanningExamples.LockedDoor
```

{name Gamelib.Network.followChecked}`followChecked` reports the first blocked edge. The zero-based index in {name Gamelib.Network.BlockedEdge}`BlockedEdge` counts valid moves before that edge. By {name Gamelib.Network.followChecked_error_iff}`followChecked_error_iff`, replaying that prefix reaches the reported source. With four moves in total, the player can spend the remaining two on the detour.

Use {name Gamelib.Network.follow_append}`follow_append` to split replay at the join. After a blocked move, {name Gamelib.Network.follow_replace}`follow_replace` lets you check any detour from room 3 and get the same result as replaying the revised route from room 0. {name Gamelib.Network.followChecked_ok_iff}`followChecked_ok_iff` relates a successful check to the room returned by {name Gamelib.Network.follow}`follow`.

# Find a reachable goal
%%%
tag := "planning-find-a-reachable-goal"
%%%

Import `Gamelib.Verification.Reachability.Search`.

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

def depths := Std.HashMap.ofList [(0,0),(1,1),(2,1),(3,2),(4,2)]
#guard meter.checkRoute [1,2] 3 (· ≥ 5) depths (.found [1,2,2])
#guard !meter.checkRoute [1,2] 4 (· ≥ 5) depths (.found [1,1,1,2])
#guard meter.checkRoute [1,2] 2 (· ≥ 5) depths .cutoff
#guard !meter.checkRoute [1,2] 2 (· ≥ 5) depths .unreachable
end PlanningExamples.FindAReachableGoal
```

Use `routeTo` for a predicate. Import `Gamelib.AI.Planning` for `plan` with an exact state. Breadth-first search minimizes action count and breaks ties in input order. Include all relevant history in the state. Equal states must hash equally. Use `counterexample` for checks that distinguish event histories. The order of `Reachability.violations` depends on hash table traversal.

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

Use `checkRoute` or `checkRouteBy` to verify a claim without repeating the search. Import `Gamelib.Verification.Reachability.Certificate` for these checks alone. The table above covers states through depth two. It rules out shorter paths to five and supports a cutoff at two. The four-input path reaches five but fails the shortest-path check. The table cannot establish unreachability because two more charges from state four lead outside the table.

A failed check means the evidence was insufficient. The checker always rejects `.invalidCertificate`. A passing check gives the corresponding guarantee in the table above, as proved by `checkRoute_sound` and `checkRouteBy_sound`.

In the meter example, using only increments of two makes 5 unreachable. Adding increments of one changes the answer. To exclude a state for the entire system, prove that the list covers every enabled action at every reachable state.

Import `Gamelib.Verification.Reachability.Search`.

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

## Pause a room search between batches
%%%
tag := "planning-resume-exploration"
%%%

Room 0 lists exits to 2 and 1 in that order. Both rooms lead to 3, so the route through 2 wins. Stop after expanding two rooms, then finish the queue on the next update.

Import `Gamelib.Verification.Reachability.Resume`.

```lean
namespace PlanningExamples.RoomBatches
open Gamelib

def rooms : Gamelib.System Nat Nat Unit := ⟨0,fun _ dest => some ⟨dest,[]⟩⟩
def exits : Nat → List Nat
  | 0 => [2,1]
  | 1 | 2 => [0,3]
  | _ => []

def start := rooms.beginExploreBy exits
def paused := start.resume 2
#guard paused.discovered == #[0,2,1,3]
#guard paused.expanded == 2 && paused.pending == 2
#guard paused.route 3 == some [2,3]
#guard !paused.complete && (paused.resume 2).complete

example (n : Nat) : start.resume (2+n) = paused.resume n :=
  start.resume_add 2 n
end PlanningExamples.RoomBatches
```

The budget counts states. Expanding one state tries its entire action list, even if it has thousands of exits. A missing route while the queue is nonempty leaves the destination undecided.

Keep the latest cursor returned by {name Gamelib.System.Exploration.resume}`resume` to reuse the queue and visited table. {name Gamelib.System.Exploration.resume_preserves}`resume_preserves` proves that later batches append discoveries and retain existing routes. {name Gamelib.System.Exploration.route_sound}`route_sound` proves that a reported route follows the supplied menus and reaches the destination.

# Stop a dash before a wall
%%%
tag := "planning-grid-dash"
%%%

A two-cell-wide actor tries to dash nine cells east. The destination is clear, but a wall at column 6 blocks the path. Use `advance` when the move must cover the full distance. Use {name Gamelib.FloorPlan.dash}`FloorPlan.dash` to stop with the actor covering columns 4 and 5.

Import `Gamelib.Space.Passage.Dash`.

```lean
namespace PlanningExamples.GridDash
open Gamelib

def hall : FloorPlan := ⟨⟨0,0,12,3⟩,[⟨6,1,1,2⟩]⟩
def size : Point2 := (2,1)

#guard hall.fits size (9,1)
#guard hall.advance size (0,1) (.east 9) == none
#guard hall.dash size (0,1) (.east 9) == some ((4,1),4)
#guard hall.dash size (4,1) (.east 9) == some ((4,1),0)
#guard hall.dash size (5,1) (.east 9) == none
#guard hall.dash size (0,0) (.east 20) == some ((10,0),10)

end PlanningExamples.GridDash
```

Read the result as the final top-left cell and the distance traveled. Starting against the wall gives a distance of zero. Starting across the wall gives `none` because the actor already overlaps it. In row 0 the actor reaches the map edge.

{name Gamelib.FloorPlan.dash_spec}`dash_spec` proves that every distance up to the returned length works and every longer distance through the request fails. {name Gamelib.FloorPlan.dash_full_iff}`dash_full_iff` relates a full dash to `advance`. The existing {ref "modeling-test-a-doorway-with-different-footprints"}[route search] still requires each move to cover its full distance.

# Time a push and a crossfade in clip frames
%%%
tag := "planning-unit-dynamics"
%%%

A 24 fps clip starts 125 milliseconds into a 60 Hz simulation. Its first frame falls between simulation ticks. For a duration, {name Gamelib.UnitClock.convertSpan?}`convertSpan?` ignores both clock origins. Twelve frames last exactly 30 ticks.

Import `Gamelib.Physics.UnitDynamics`.

```lean
namespace PlanningExamples.TimedPush
open Gamelib Gamelib.Motion Gamelib.UnitClock

inductive Meter
inductive Kilogram
def clip : UnitClock Frame := {rate := ⟨24⟩, origin := seconds ⟨125⟩}
def sim : UnitClock Tick := {rate := ⟨60⟩}
#guard clip.convert? sim ⟨0⟩ == none
#guard clip.convertSpan? sim ⟨12⟩ == some ⟨30⟩

def crate : UnitBody Meter Kilogram := {inverseMass := ⟨1/2⟩}
def push : Quantity (UnitBody.Force Meter Kilogram) Vector3 := ⟨⟨8,0,0⟩⟩
def moved := crate.advanceSamples clip ⟨12⟩ push crate.position
#guard moved.velocity.x.value == 2
#guard moved.position.value.x == 1

def fade := Animation.Transition.fromFrames? clip sim "slide" (fun _ : Unit => true)
#guard (fade ⟨2⟩ ⟨4⟩).map (fun r => (r.minimumAge,r.duration)) == some (5,10)
#guard (fade ⟨2⟩ ⟨1⟩).isNone

end PlanningExamples.TimedPush
```

{name Gamelib.Motion.UnitBody.advanceSamples}`advanceSamples` takes one semi-implicit step. The eight-newton push accelerates the two-kilogram crate to two meters per second. The integrator uses that final velocity for the full half second. Splitting the push into 30 steps changes the displacement.

{name Gamelib.Animation.Transition.fromFrames?}`fromFrames?` requires a whole tick count for both the minimum age and the fade. A one-frame fade lasts five halves of a tick, so the conversion fails.

# Choose actions at each state
%%%
tag := "planning-choose-actions-at-each-state"
%%%

Use `findRouteBy` when the available actions depend on the current state. Here each action names the next room. Only the current room's exits need to be checked.

Import `Gamelib.Verification.Reachability.Issues`.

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

#guard rooms.endpointBy exits 0 [2,3] == some 3
#guard rooms.endpointBy exits 0 [3] == none
#guard rooms.endpointBy exits 2 [3] == some 3
#guard rooms.routeToBy exits 2 (· == 3) == some [2,3]
#guard (rooms.exploreBy exits 2).route 3 == some [2,3]
#guard rooms.findRouteBy exits 2 (· == 3) == .found [2,3]
#guard rooms.findRouteBy exits 1 (· == 3) == .cutoff
#guard rooms.findRouteBy exits 3 (· == 4) == .unreachable

def trapped (room : Nat) : Option String :=
  if (exits room).isEmpty then some "no exit" else none

#guard rooms.findStateIssueBy trapped exits 2 == .found [2,3] 3 "no exit"
#guard rooms.findStateIssueBy trapped exits 1 == .cutoff
#guard rooms.findStateIssue trapped [1,2,3] 1 == .found [3] 3 "no exit"
def report := rooms.findStateIssueBy trapped exits 2
#guard report.map String.length == .found [2,3] 3 7
#guard report.diagnostic == some "no exit"
#guard (rooms.findStateIssueBy trapped exits 1).diagnostic == none
#guard rooms.endpoint 0 [4] == some 4

def building : Gamelib.System Nat Nat Empty :=
  ⟨0,fun s t => if t ∈ exits s then some ⟨t,[]⟩ else none⟩

example (s : Nat) (seen : building.Reachable s) : s ≠ 4 := by
  have h : building.findRouteBy exits 2 (· == 4) = .unreachable := by native_decide
  have safe := building.findRouteBy_unreachable h (by
    intro source _ destination change step
    apply Classical.byContradiction
    intro missing
    simp [building,missing] at step) seen
  simpa using safe

def depths := (building.exploreDepthsBy exits 1).2
#guard depths[2]? == some 1
#guard building.excludesBy exits (· == 3) (some 2) depths
#guard !building.excludesBy exits (· == 3) (some 3) depths
end PlanningExamples.ChooseActionsAtEachState
```

Use `endpointBy` to replay a path from any state without hashing states. It returns `none` if a choice is unavailable or a step fails. `System.endpointBy_append` lets you check a path in two parts, starting the second part at the first part's endpoint.

Use `routeToBy` for one candidate path. A missing path can mean the search reached its limit. Use `exploreBy` to query several destinations and check whether the search was complete.

`System.findRouteBy_sound` gives the same shortest path and exclusion guarantees as `findRoute`, relative to the choices available at each step. A transition must also succeed in `System.step`. `System.ReachesBy` records both conditions. An empty list closes that branch. The initial state can still satisfy the goal with an empty path.

In `rooms`, the search reports room 4 as unreachable even though the system accepts `[4]`. In `building`, the transition itself checks the exits. The proof shows that every accepted move from a reachable room occurs in the list for that room. With this coverage, `findRouteBy_unreachable` rules out room 4 for every replay. `findRouteBy_sound_of_coverage` also transfers shortest paths and cutoffs to all successful replays.

Use `exploreDepthsBy` to keep discovery depths. The bound in `excludesBy` is exclusive. The table through depth 1 rules out room 3 in fewer than two moves. It cannot rule out a two-move route. For each permitted replay within a passing bound, `excludesBy_depth` proves that the table records an endpoint depth no greater than the replay length.

{name Gamelib.System.findStateIssueBy}`System.findStateIssueBy` returns the shortest path, the room it reaches and the diagnostic. Room three has no exit. Reaching it takes two moves through the doors. The fixed input list in {name Gamelib.System.findStateIssue}`System.findStateIssue` permits a direct jump because this example's step function accepts any destination.

{name Gamelib.RouteReport.map}`RouteReport.map` changes only the diagnostic. {name Gamelib.RouteReport.diagnostic}`RouteReport.diagnostic` returns `none` for a cutoff, an unreachable target or a failed certificate. Check the route to distinguish those outcomes.

{name Gamelib.RouteReport.route}`RouteReport.route` keeps the path and search status. {name Gamelib.System.findStateIssueBy_route}`System.findStateIssueBy_route` proves that this result agrees with the corresponding route search. {name Gamelib.System.findStateIssueBy_found}`System.findStateIssueBy_found` verifies the endpoint and the check's value there. A failed certificate gives no verdict.

Use this search to reduce branching only when the choice function covers every transition you want to consider. For example, {ref "modeling-search-every-valid-camera-origin"}[camera routing] proves that every legal step lies inside its local search region.

# Find a missing menu input
%%%
tag := "planning-find-a-missing-menu-input"
%%%

Check a menu against an independent list of candidate inputs. In this game, pressing `true` opens a panel. Pressing `false` closes it, but the panel has no close button.

Import `Gamelib.Verification.Reachability.Menu`.

```lean
namespace PlanningExamples.MissingButton
open Gamelib

def panel : Gamelib.System Bool Bool Unit :=
  ⟨false, fun opened button =>
    if opened == button then none else some ⟨button,[]⟩⟩

def menu (opened : Bool) := if opened then [] else [true]
def repaired (opened : Bool) := [!opened]

#guard panel.findMissingInput menu [false,true] 0 == .cutoff
#guard panel.findMissingInput menu [false,true] 1 == .found [true] true false
#guard panel.findMissingInput menu [true] 2 == .unreachable
#guard panel.findMissingInput repaired [false,true] 2 == .unreachable

example (clear : panel.findMissingInput repaired [false,true] 2 = .unreachable) :
    ∀ s, panel.Reachable s → ∀ a c, panel.step s a = some c → a ∈ repaired s :=
  panel.findMissingInput_covers repaired clear (by intro a; cases a <;> decide)
end PlanningExamples.MissingButton
```

The report gives the shortest setup `[true]`, the open state `true` and the missing input `false`. The limit counts only setup inputs. A zero limit checks the initial state. If several candidates are missing, the first one in candidate order wins.

With only `[true]` as candidates, the search cannot detect the missing close button. An `.unreachable` result excludes omissions among the candidates at all states reachable through the menu. A `.cutoff` excludes them only through the limit. An `.invalidCertificate` gives no guarantee.

Use `findMissingInputBy` for state-dependent candidates. If the candidates include every omitted accepted input at each reachable state, `findMissingInputBy_sound_of_coverage` proves the same bounds for unrestricted play. A path that uses a hidden input must first reach a menu that omits it. Pass the coverage proof from `findMissingInputBy_covers` to {ref "finite-replay-a-progress-failure"}[the safety and playability checks].

# Check both directions of button availability
%%%
tag := "planning-check-button-availability"
%%%

Use `diagnoseAvailability` when the interface may also show buttons that the game rejects. In this example, opening a panel emits signal 1. Closing it emits signals 2 and 3.

Import `Gamelib.Verification.Observation.Availability`.

```lean
namespace PlanningExamples.ButtonAvailability
open Gamelib

def panel : Gamelib.System Bool Bool Nat :=
  ⟨false,fun opened button =>
    if opened == button then none
    else some ⟨button,if opened then [2,3] else [1]⟩⟩

def stale (_ : Bool) := [true]
def hidden (opened : Bool) := if opened then [] else [true]
def repaired (opened : Bool) := [!opened]

#guard panel.diagnoseAvailability stale [] 2 ==
  .rejected [true] true true (.unexpectedRejection true)
#guard panel.diagnoseAvailability hidden [false] 1 == .cutoff
#guard panel.diagnoseAvailability hidden [false] 2 ==
  .failed [true] true false false [2,3] (.unexpectedAcceptance false)
#guard panel.diagnoseAvailabilityBy repaired (fun s => [s]) 2 == .unreachable

def candidates (opened : Bool) := [!opened]

#guard panel.diagnoseAvailabilityByIndexed hidden candidates [false] 2 ==
  .failed [true] true false false [2,3] (.unexpectedAcceptance false)

example (hints : List Bool) (limit : Nat) :
    panel.diagnoseAvailabilityByIndexed hidden candidates hints limit =
      panel.diagnoseAvailabilityBy hidden candidates limit :=
  panel.diagnoseAvailabilityByIndexed_eq hidden candidates hints limit

end PlanningExamples.ButtonAvailability
```

The search tries displayed buttons first, even with an empty candidate list. It then tries extra candidates in order, skipping duplicates. The stale menu still shows the open button after the panel opens. The hidden menu omits the working close button. The second report includes only the signals from closing the panel.

The limit counts the final attempt. Checking the close button takes two inputs. The {ref "planning-find-a-missing-menu-input"}[omission search] counts only the one input needed to open the panel. Both searches return `.cutoff` when the bound stops exploration and `.invalidCertificate` if the result fails verification.

Use `diagnoseAvailabilityBy` for state-dependent candidates. If they include every hidden accepted input at reachable states, `diagnoseAvailabilityBy_sound_of_coverage` proves the shortest failure and exclusion bounds for unrestricted play. Under the same condition, `diagnoseAvailabilityBy_iff` turns `.unreachable` into exact agreement between the menu and the game.

With {name Gamelib.System.diagnoseAvailabilityByIndexed}`diagnoseAvailabilityByIndexed`, list the states whose menus you want to cache on first use. For each cached menu, the search checks membership in the button list when the displayed buttons and extra candidates total at most four entries before deduplication. For longer lists it uses a hash set.

Here `[false]` names only the closed panel, yet the search still reaches the open panel and reports the missing close button with signals 2 and 3. {name Gamelib.System.diagnoseAvailabilityByIndexed_eq}`diagnoseAvailabilityByIndexed_eq` proves that any hint list preserves the full report.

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

def buttons : Nat → List Bool
  | 0 => [false]
  | 1 => [true]
  | _ => []

#guard (menu.checkedStatesBy buttons 1).map (fun xs => xs.mergeSort) == .throughLimit [0,1]
#guard (menu.checkedDepthsBy buttons 2).map (fun rows => rows.mergeSort (fun a b => a.1 ≤ b.1)) ==
  .exact [(0,0),(1,1),(2,2)]
#guard menu.checkDepthsBy buttons none distances
#guard menu.depthIssuesBy buttons none (Std.HashMap.ofList [(0,0),(1,1)]) ==
  [.successor 1 1 true 2 none]
end PlanningExamples.CountTheFewestInputsToEachState
```

Use `checkDepths` to verify a supplied table. Pass `none` for an exhaustive table or `some n` for exactly the states reachable within `n` inputs. A missing successor, an unreachable state or a wrong depth fails the check. The table maps the initial state to zero.

With both buttons available on every page, the shortcut takes state 0 at depth 0 to state 2 in one step. The table still lists depth 2 for that state. `depthIssues` reports the input and both states so you can reproduce the discrepancy.

With `buttons`, only page 1 offers the shortcut. The same distance table now passes. Removing the row for page 2 leaves a missing successor on page 1. `checkedStatesBy` and `checkedDepthsBy` count only inputs available at their source page. An empty list ends that branch.

Import `Gamelib.Verification.StateSet.Certificate` alone to check tables without importing the search. `checkDepthsBy_iff` proves that a table passes exactly when it covers all permitted paths in range and records a shortest distance for each listed state. `depthIssuesBy_nil_iff` relates an empty diagnostic list to the same check.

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

# Check a recorded input loop
%%%
tag := "planning-check-recorded-loop"
%%%

A player opens a panel with a sound and switches tabs twice in silence. The recording can repeat from the open panel if the switches return to the same tab. One switch also stays silent, but leaves the player on the other tab.

Import `Gamelib.Verification.LoopRoute.Basic`.

```lean
namespace PlanningExamples.RecordedLoop
open Gamelib

inductive Key where
  | enter | switchTab
  deriving DecidableEq

def panel : System (Option Bool) Key Unit where
  initial := none
  step s a := match s,a with
    | none,.enter => some ⟨some false,[()]⟩
    | some tab,.switchTab => some ⟨some (!tab),[]⟩
    | _,_ => none

def silent (_ : Option Bool) (_ : Key) (c : Change (Option Bool) Unit) := c.signals.isEmpty
def keys : List Key := [.enter,.switchTab]
def switches : List Key := [.switchTab,.switchTab]

#guard panel.checkRun silent keys [.enter] [.switchTab]
#guard !panel.checkLoop silent keys [.enter] [.switchTab]
#guard panel.checkLoop silent keys [.enter] switches

example (n : Nat) : ∃ run, panel.HasRun silent keys [.enter] run ∧ run.length = n := by
  have loop := (panel.checkLoop_iff silent keys [.enter] switches).mp (by decide)
  exact loop.exactRun panel silent n
end PlanningExamples.RecordedLoop
```

Both checks reject unlisted or unavailable inputs in either part. The step predicate applies only after setup. `checkRun` accepts an empty run after a valid setup. `checkLoop` requires at least one step and compares the final state with the state after setup. Neither check needs a state hash.

`Loops.exactRun` allows a run to stop midway through a repetition. `Loops.exceedsRun` proves that any finite cap can fail after the setup and exactly `cap + 1` qualifying steps. These results concern the supplied recording. Use {ref "planning-find-a-repeatable-input-sequence"}[loop search] to minimize the total input count.

# Find a repeatable input sequence
%%%
tag := "planning-find-a-repeatable-input-sequence"
%%%

A menu can open once and switch between two tabs indefinitely. The opening action may emit a sound. Only the repeated part must stay silent.

Import `Gamelib.Verification.LoopRoute.Search`, `Gamelib.Verification.LoopRoute.Longest`.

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

Import `Gamelib.Verification.LoopRoute.Longest`, `Gamelib.Verification.LoopRoute.Limit`.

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

Import `Gamelib.Verification.CostRoute.Search`, `Gamelib.Verification.Reachability.Search`.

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

def fares := Std.HashMap.ofList [((0,0),0),((1,1),2)]
#guard train.checkCostWithinBy fare (fun _ _ _ => 1) 2 departures (· == 3) fares (.found 4 [1,3])
#guard !train.checkCostWithinBy fare (fun _ _ _ => 1) 1 departures (· == 3) fares (.found 4 [1,3])
end PlanningExamples.PriceActionsAvailableAtEachState
```

`cheapestBy` takes a function from the current state to a list of actions. `pricedFromBy` checks membership before applying each transition. `checkCostBy` checks both the replay and the lower bounds against the same choices.

To price a saved trip in chunks, pass the previous stop and fare to `pricedFromBy`. `pricedFromBy_append` proves that this gives the same result as pricing the combined trip, including a rejection in either chunk. Import `Gamelib.Verification.CostRoute.Replay` for replay alone.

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

def arrivals := Std.HashMap.ofList [((0,0),0),((1,4),5),((1,8),1)]
def check (deadline : Nat) :=
  network.checkCostWithin energy ticks deadline [.slow,.express,.transfer] (· == 2) arrivals

#guard check 10 (.found 7 [.express,.transfer])
#guard !check 10 (.found 3 [.slow,.transfer])
#guard !check 11 (.found 7 [.express,.transfer])
#guard check 11 (.found 3 [.slow,.transfer])
end PlanningExamples.MinimizeEnergyUnderADeadline
```

`System.cheapestWithin` minimizes the first measure and caps the second. Both accept natural numbers, including zero. The deadline is inclusive. The final argument limits how many pairs of world state and usage the search expands. At the hub, four ticks and eight ticks spent represent different states.

Import `Gamelib.Verification.CostRoute.Budget` to verify a proposed result without running the search. For `checkCostWithin` and `checkCostWithinBy`, key each energy lower bound by the stop and elapsed ticks. The table records both arrivals at the hub. At ten ticks the slow route misses the deadline. At eleven ticks it meets the deadline, so the express route fails the minimum-cost check. A failed check can also mean that the table lacks evidence.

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

def bounds := Std.HashMap.ofList [(false,[(0,0)]),(true,[(2,9),(5,3)])]
def candidates : List (Tradeoff Trip) := [⟨2,9,[.walk]⟩,⟨5,3,[.ride]⟩]
def certify := network.certifyTradeoffs energy ticks [.wait,.walk,.ride] id
#guard certify bounds candidates == .complete candidates
#guard certify bounds candidates.tail == .invalidCertificate
#guard certify (bounds.erase true) candidates == .invalidCertificate
end PlanningExamples.CompareTimeAndEnergyAcrossDeadlines
```

Waiting returns to the same state, spends time and saves no energy. The search drops it. Each state stores pairs of price and resource usage. Queue entries also carry the path. A new label survives only if no existing label costs at most as much on both measures. If waiting changes later options, include the clock in the state.

At a given state, equal price and usage keep the first arrival. The search orders surviving labels by usage. As usage increases, price must decrease. To check a new arrival, the search looks up the highest usage that still fits. If its price is low enough, that label covers the new arrival. Otherwise the search inserts the arrival and removes any labels it dominates.

Import `Gamelib.Verification.Tradeoffs.Certificate` to check saved candidates without running the search. Give `certifyTradeoffs` a list of lower bounds for each state. Each pair lists price first and usage second. In the example the initial pair covers waiting. The destination needs both pairs because walking saves energy and riding saves time. Omitting the walk leaves a feasible route uncovered. Use `certifyTradeoffsBy` when the input list depends on the current state.

The checker filters candidates before replay. For equal cost pairs it keeps the last candidate. Only the returned plans carry replay guarantees. Missing bounds or a failed replay can produce `.invalidCertificate`. A complete empty list rules out every goal path under the supplied inputs.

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

Import `Gamelib.Verification.Tradeoffs.Plans`.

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

Import `Gamelib.AI.Routine`, `Gamelib.Verification.Reachability.Search`.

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

Import `Gamelib.Verification.Orbit.Basic`.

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

Import `Gamelib.Verification.Reachability.Peak`.

```lean
namespace PlanningExamples.FindTheMaximumReachableValue
open Gamelib

def meter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s add => some ⟨if add then min 5 (s+2) else 0,[]⟩⟩

#guard meter.peak [false,true] 2 id == .throughLimit 4 [true,true]
#guard meter.peak [false,true] 3 id == .exact 5 [true,true,true]
#guard meter.peak [false] 3 id == .exact 0 []

def buttons (s : Nat) := if s < 4 then [true,false] else [false]
#guard meter.peakBy buttons 1 id == .throughLimit 2 [true]
#guard meter.peakBy buttons 2 id == .exact 4 [true,true]

example (s : Nat) (reachable : meter.Reachable s) : s ≤ 5 := by
  have result : meter.peak [false,true] 3 id = .exact 5 [true,true,true] := by native_decide
  exact meter.peak_le result (fun _ _ a _ _ => by cases a <;> simp) reachable
end PlanningExamples.FindTheMaximumReachableValue
```

Supply actions, an inclusive input limit and a state measurement with a total order. The search includes the initial state. `System.peak_sound` proves that the returned path reaches the reported value with the fewest actions. If several shortest paths reach the maximum, any one can appear.

Use `peakBy` when the available inputs depend on the state. Here the charge button disappears at four. The exact maximum drops to four even though the transition function still accepts another charge. `peakBy_sound` bounds replays that respect the buttons. To apply `peakBy_le` to the full system, prove that every reachable state offers each input its transition function accepts.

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

#guard rows.diagnoseAvailabilityIndexed stale "home" 2 ==
  .rejected ["shop"] "store" "shop" (.unexpectedRejection "shop")

example (buttons : String → List String) (limit : Nat) :
    rows.diagnoseAvailabilityIndexed buttons "home" limit =
      rows.diagnoseAvailability buttons "home" limit := by
  rw [Transitions.diagnoseAvailabilityIndexed_eq]

example {path : List String} {screen : String}
    (run : rows.follow "home" path = some screen) (action : String) :
    action ∈ panel screen ↔ ∃ target, rows.step screen action = some target :=
  rows.availability_iff panel "home" 2 (by native_decide) run action

end PlanningExamples.ShopButtons
```

{name Gamelib.Transitions.availabilityAttempts}`Transitions.availabilityAttempts` lists enabled buttons first, then the remaining table actions at that screen. Repeated actions keep their first position. The first matching table row determines the destination. Each action that either side allows appears in the search.

{name Gamelib.Transitions.diagnoseAvailability}`Transitions.diagnoseAvailability` checks both directions. The hidden back action still gets tested because the table accepts it. An action absent on both sides needs no test. {name Gamelib.Transitions.availability_iff}`Transitions.availability_iff` turns an unreachable result into agreement after every successful replay from the chosen start, including the empty replay.

For a large table, {name Gamelib.Transitions.diagnoseAvailabilityIndexed}`diagnoseAvailabilityIndexed` indexes the bindings before searching. {name Gamelib.Transitions.diagnoseAvailabilityIndexed_eq}`diagnoseAvailabilityIndexed_eq` preserves the entire report, including the input sequence and the action that exposed the mismatch.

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

#guard Transitions.applyButtonChanges fixed edits "home" == ["shop","shop"]

def saved := Transitions.repeatableButtonChanges edits
def once := Transitions.applyButtonChanges panel saved
def twice := Transitions.applyButtonChanges once saved

#guard twice "home" == ["shop"]
#guard twice "receipt" == ["back"]

example : once = fixed := by
  unfold once saved fixed edits
  rw [Transitions.repeatableButtonChanges_eq_apply]

example : twice = once := by
  unfold twice once saved
  rw [Transitions.apply_repeatableButtonChanges_idem]

def idx := rows.index
#guard (idx.buttonChangesAt panel "home").disable == ["sale"]
#guard (idx.buttonChangesAt panel "receipt").enable == ["back"]

def changes := rows.buttonChangesIndexed panel "home"
def layout := Transitions.prepareButtonChanges panel changes
#guard changes == edits
#guard layout.lookup "home" == ["shop"]
#guard layout.lookup "receipt" == ["back"]
#guard layout.lookup "tools" == ["debug"]

example : layout.lookup = fixed := by
  simp only [layout, changes, fixed, edits, Transitions.prepareButtonChanges_eq,
    Transitions.buttonChangesIndexed_eq]

example : rows.buttonChangesIndexed layout.lookup "home" = [] :=
  rows.apply_buttonChangesIndexed panel "home"

example {path : List String} {screen : String}
    (run : rows.follow "home" path = some screen) (a : String) :
    a ∈ fixed screen ↔ ∃ t, rows.step screen a = some t :=
  (rows.buttonChanges_eq_nil_iff fixed "home").mp (rows.apply_buttonChanges panel "home") path screen run a

end PlanningExamples.RepairButtons
```

{name Gamelib.Transitions.buttonChanges}`Transitions.buttonChanges` checks the start and all states reachable through first-match table transitions. It needs no depth limit. Screens appear in first mention order after the start. Each affected screen gets one pair of lists. Enable missing actions in table order and disable stale actions in button order.

{name Gamelib.Transitions.applyButtonChanges}`Transitions.applyButtonChanges` returns a new button function. It removes every occurrence of a disabled action, preserves the order and multiplicity of retained actions and appends new actions. Unlisted screens keep their original buttons. The transition table stays unchanged.

If the game might retry a saved patch, convert it with {name Gamelib.Transitions.repeatableButtonChanges}`repeatableButtonChanges` before saving. Reapplying the original edits adds a second shop button. For each screen, {name Gamelib.Transitions.ButtonChanges.repeatable}`ButtonChanges.repeatable` removes existing copies of the actions to enable before appending the saved list. Buttons outside the edit keep their order and multiplicity.

For edits generated from this table and applied to the original panel, {name Gamelib.Transitions.repeatableButtonChanges_eq_apply}`repeatableButtonChanges_eq_apply` proves that conversion preserves the first result. {name Gamelib.Transitions.apply_repeatableButtonChanges_idem}`apply_repeatableButtonChanges_idem` proves that a retry leaves the result unchanged. Use {name Gamelib.Transitions.ButtonChanges.apply_repeatable_idem}`ButtonChanges.apply_repeatable_idem` for a single screen.

For individual screens, build {name Gamelib.Transitions.index}`Transitions.index` once and reuse it for both lookups. {name Gamelib.Transitions.index_buttonChangesAt}`index_buttonChangesAt` proves that each lookup gives the same edits as the table. For all reachable screens, use {name Gamelib.Transitions.buttonChangesIndexed}`buttonChangesIndexed`. Call {name Gamelib.Transitions.prepareButtonChanges}`prepareButtonChanges` once. Keep the resulting {name Gamelib.Transitions.ButtonLayout}`ButtonLayout` and use `layout.lookup` to share the edit index across screens.

{name Gamelib.Transitions.buttonChangesIndexed_eq}`buttonChangesIndexed_eq` preserves the ordered edits. {name Gamelib.Transitions.prepareButtonChanges_eq}`prepareButtonChanges_eq` shows that the prepared layout gives the same buttons as `applyButtonChanges` on any screen. {name Gamelib.Transitions.apply_buttonChangesIndexed}`apply_buttonChangesIndexed` proves that checking the repaired layout from the same start returns no further edits.

{name Gamelib.Transitions.buttonChangesAt_minimal}`Transitions.buttonChangesAt_minimal` proves that any edit using these operations to restore agreement on a screen must include each reported change. This guarantee concerns action membership. It leaves button placement, labels and duplicate retained controls to the UI design.

Reuse one layout for retries of the same saved patch. For a sequence of different patches, pass the batches to {name Gamelib.Transitions.prepareButtonBatches}`prepareButtonBatches` in release order. You can rebuild the layout from the original panel and the saved edits without loading a transition table.

Import `Gamelib.Verification.FlowRoute.Buttons`.

```lean
namespace PlanningExamples.ButtonBatches
open Gamelib

def panel : String → List String
  | "home" => ["sale"]
  | "receipt" => []
  | _ => ["debug"]

def batches : List (List (String × Transitions.ButtonChanges String)) :=
  [[("home", ⟨["market"], ["sale"]⟩), ("home", ⟨["promo"], []⟩)],
   [("home", ⟨["shop"], ["market"]⟩), ("receipt", ⟨["back"], []⟩)]]

def upgraded := Transitions.prepareButtonBatches panel batches
#guard upgraded.lookup "home" == ["shop"]
#guard upgraded.lookup "receipt" == ["back"]
#guard upgraded.lookup "tools" == ["debug"]
#guard (Transitions.prepareButtonBatches panel batches.reverse).lookup "home" == ["shop", "market"]

example : upgraded.lookup = batches.foldl Transitions.applyButtonChanges panel :=
  Transitions.prepareButtonBatches_eq panel batches

end PlanningExamples.ButtonBatches
```

Only the first edit for each screen in each batch applies. The first batch replaces `sale` with `market` and skips the second home edit, so `promo` never appears. The second batch replaces `market` with `shop`. Reversing the batches leaves both buttons on the home screen.

Preparation computes the buttons for affected screens up front. Later lookups avoid a chain of patch functions. {name Gamelib.Transitions.prepareButtonBatches_eq}`prepareButtonBatches_eq` proves that the resulting layout matches applying each batch in turn.

## Reproduce a trap with the fewest inputs
%%%
tag := "planning-shortest-trap"
%%%

A one-way lift leaves the lobby. The player can also enter a gallery and walk back through a hall. The gallery takes two moves to escape, while the lift has no return route.

Import `Gamelib.Verification.FlowRoute.Search`.

```lean
namespace PlanningExamples.Lift
open Gamelib

def mapRows : Transitions String String :=
  [⟨"lobby", "walk", "gallery"⟩, ⟨"gallery", "turn", "hall"⟩,
   ⟨"hall", "return", "lobby"⟩, ⟨"gallery", "descend", "pit"⟩,
   ⟨"lobby", "lift", "pit"⟩]

#guard mapRows.findStranded "lobby" ["lobby"] 0 == .cutoff
#guard mapRows.findStranded "lobby" ["lobby"] 1 == .found ["lift"]
#guard mapRows.diagnoseStranded "lobby" ["lobby"] 1 == .found ["lift"] "pit" ["pit"]
#guard mapRows.follow "lobby" ["lift"] == some "pit"
#guard mapRows.findStranded "pit" ["lobby"] 0 == .found []
#guard mapRows.findRoute "gallery" 2 (· == "lobby") == .found ["turn", "return"]

def repaired := mapRows ++ [Edge.mk "pit" "climb" "hall"]
#guard repaired.findStranded "lobby" ["lobby"] 1 == .unreachable
end PlanningExamples.Lift
```

{name Gamelib.Transitions.findStranded}`Transitions.findStranded` bounds the number of inputs to reach the trap. It considers escape paths of any finite length. The repaired pit remains safe even though climbing out and returning to the lobby takes two inputs. The search checks the start before consuming input and breaks ties in table order.

{name Gamelib.Transitions.findStranded_sound}`Transitions.findStranded_sound` proves that a returned trace is shortest and admits no continuation to a goal. A cutoff rules out traces through the inclusive limit. An unreachable result rules them out at every depth. An invalid certificate gives no guarantee. Use {name Gamelib.Transitions.findRoute}`Transitions.findRoute` with a state predicate to search for a specific destination. Both searches require a hashable state type.

Use `diagnoseStranded` to see the endpoint and the states still reachable from it. The pit has no outgoing edge, so the list contains only the pit itself. `diagnoseStranded_route` proves that this report preserves the path and status of `findStranded`.

## Reuse a transition table for replay and route searches
%%%
tag := "planning-index-transitions"
%%%

Two rows bind the lobby lift to different rooms. The first sends the player to the gallery, so the later vault binding never applies. Both the lift and the stairs lead to the roof in two moves.

Import `Gamelib.Verification.FlowRoute.Indexed`.

```lean
namespace PlanningExamples.Lobby
open Gamelib

def edges : Transitions String String :=
  [⟨"lobby", "lift", "gallery"⟩, ⟨"lobby", "stairs", "hall"⟩,
   ⟨"lobby", "lift", "vault"⟩, ⟨"gallery", "climb", "roof"⟩,
   ⟨"hall", "climb", "roof"⟩]

def idx := edges.index

#guard idx.step "lobby" "lift" == some "gallery"
#guard idx.actionsAt "lobby" == ["lift", "stairs"]
#guard idx.effective.neighbors "lobby" == ["gallery", "hall"]
#guard idx.follow "lobby" ["lift", "climb"] == some "roof"
#guard idx.follow "lobby" ["stairs", "climb"] == some "roof"
#guard idx.follow "lobby" ["lift", "stairs"] == none
#guard idx.findRoute "lobby" 2 (· == "roof") == .found ["lift", "climb"]
#guard idx.findRoute "lobby" 1 (· == "roof") == .cutoff
#guard idx.findRoute "lobby" 3 (· == "vault") == .unreachable

example (start : String) : idx.system start = edges.system start :=
  edges.index_system start

end PlanningExamples.Lobby
```

Build {name Gamelib.Transitions.index}`Transitions.index` once when states and actions both support hashing. The lift wins the tie because it appears first in the table. Rebuild the index when the table changes.

{name Gamelib.Transitions.index_step}`index_step` and {name Gamelib.Transitions.index_actionsAt}`index_actionsAt` preserve the first binding and the order of distinct actions. {name Gamelib.Transitions.index_effective}`index_effective` preserves the resulting network. Use {name Gamelib.Transitions.index_follow}`index_follow` and {name Gamelib.Transitions.index_findRoute}`index_findRoute` to transfer replay and search results between the index and the original table.

## Separate reachable traps from rooms the player cannot enter
%%%
tag := "planning-indexed-audit"
%%%

The lobby lift drops the player into a pit with no return. The attic has no way back either, but the player cannot enter it from the lobby. A second lift binding names an undeclared vault.

Import `Gamelib.Verification.FlowRoute.Audit`, `Gamelib.Space.Reverse`.

```lean
namespace PlanningExamples.ReturnToLobby
open Gamelib

def rooms := ["lobby", "hall", "pit", "attic"]
def rows : Transitions String String :=
  [⟨"lobby", "lift", "pit"⟩, ⟨"lobby", "lift", "vault"⟩,
   ⟨"lobby", "walk", "hall"⟩, ⟨"hall", "back", "lobby"⟩]

def report := rows.auditIndexed rooms "lobby" ["lobby"]

#guard report.collisions == [("lobby", "lift")]
#guard report.undeclared == ["vault"]
#guard report.unreachable == ["attic"]
#guard report.stranded == ["pit"]
#guard rows.effective.cannotReach rooms ["lobby"] == ["pit", "attic"]

example (states : List String) (start : String) (goals : List String) :
    rows.auditIndexed states start goals = rows.audit states start goals := by
  simp only [Transitions.auditIndexed_eq]

def tunnels := rows ++
  [⟨"cave", "crawl", "pit"⟩, ⟨"pit", "drop", "ledge"⟩, ⟨"ledge", "cross", "cave"⟩]

#guard tunnels.findStrandedIndexed "lobby" ["lobby"] 0 == .cutoff
#guard tunnels.findStrandedIndexed "lobby" ["lobby"] 1 == .found ["lift"]
#guard tunnels.reachableStatesIndexed "pit" == ["pit", "cave", "ledge"]
#guard tunnels.diagnoseStrandedIndexed "lobby" ["lobby"] 1 ==
  .found ["lift"] "pit" ["pit", "cave", "ledge"]

def repaired := tunnels ++ [Edge.mk "pit" "climb" "lobby"]
#guard repaired.findStrandedIndexed "lobby" ["lobby"] 0 == .unreachable

end PlanningExamples.ReturnToLobby
```

{name Gamelib.Transitions.auditIndexed}`auditIndexed` checks references in all rows, including the vault binding that loses to the first lift row. Only the winning binding controls movement. The report lists the attic under `unreachable` and the pit under `stranded`. {name Gamelib.Transitions.auditIndexed_eq}`auditIndexed_eq` preserves the full report from {name Gamelib.Transitions.audit}`audit`, including list order.

To check escape routes regardless of where the player starts, use {name Gamelib.Network.cannotReach}`Network.cannotReach`. The room list here is closed under {name Gamelib.Transitions.effective}`effective` because every winning move stays inside it. Under that condition, {name Gamelib.Network.mem_cannotReach}`mem_cannotReach` characterizes the listed rooms with no path to any goal. The lobby itself has a zero-step path.

The tunnels let the player move around below the lobby. {name Gamelib.Transitions.findStrandedIndexed}`findStrandedIndexed` limits the inputs to enter a trap. At limit zero, `.cutoff` rules out a trap at the start. One input reveals the lift. After the player can climb back, `.unreachable` rules out a reachable trap at any depth, even with the limit set to zero.

{name Gamelib.Transitions.diagnoseStrandedIndexed}`diagnoseStrandedIndexed` includes the rooms still accessible from the pit. {name Gamelib.Transitions.reachableStatesIndexed}`reachableStatesIndexed` puts the starting room first, then lists reachable rooms in order of first mention in the table. The cave appears before the ledge even though the player must cross the ledge to reach it.

The simplification lemmas {name Gamelib.Transitions.findStrandedIndexed_eq}`findStrandedIndexed_eq`, {name Gamelib.Transitions.diagnoseStrandedIndexed_eq}`diagnoseStrandedIndexed_eq` and {name Gamelib.Transitions.reachableStatesIndexed_eq}`reachableStatesIndexed_eq` let you reuse proofs about the corresponding table searches.

## Repair escape routes within a budget
%%%
tag := "planning-repair-escapes"
%%%

A lift drops the player into a pit. A direct return costs five units of level design work. Two smaller changes cost one each. A free shortcut from the lobby opens a second trap.

Import `Gamelib.Verification.FlowRepair.Indexed`.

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

def waits : Transitions String String :=
  (List.range 40).map fun i => ⟨"pit", s!"wait{i}", "pit"⟩

#guard current.blockedEscapes "lobby" ["lobby"] waits cost 40 == ["pit"]
#guard current.blockedEscapes "lobby" ["lobby"] options cost 1 == []
#guard (current.repairEscapesIndexed? "lobby" ["lobby"] waits cost 40).isNone
#guard (current.repairEscapesIndexed? "lobby" ["lobby"] options cost 1).isNone
#guard (current.repairEscapesIndexed? "lobby" ["lobby"] options cost 2).map
  (List.map Edge.action) == some ["climb", "walk"]

example (proposals : Transitions String String) (budget : Nat) :
    current.repairEscapesIndexed? "lobby" ["lobby"] proposals cost budget =
      current.repairEscapes? "lobby" ["lobby"] proposals cost budget := by
  rw [Transitions.repairEscapesIndexed_eq]

example (proposals : Transitions String String) (budget : Nat)
    (blocked : current.blockedEscapes "lobby" ["lobby"] proposals cost budget ≠ []) :
    current.repairEscapes? "lobby" ["lobby"] proposals cost budget = none :=
  current.blockedEscapes_sound "lobby" ["lobby"] proposals cost budget blocked

end PlanningExamples.EscapeRepair
```

Append the returned rows in order. {name Gamelib.Transitions.follow_append_rows}`Transitions.follow_append_rows` proves that every previously accepted trace keeps its endpoint. An existing row takes priority over a proposed row with the same source and action.

Before searching, `repairEscapes?` checks whether the start or any existing or proposed destination belongs to the goal list. If none does, it returns `none` without enumerating subsequences. A matching destination alone cannot establish a route. An earlier row can hide the move.

{name Gamelib.Transitions.repairEscapesIndexed?}`repairEscapesIndexed?` checks the original table first. If the player can reach a goal from every reachable room, it returns `some []` without examining proposals.

Otherwise, it checks whether the proposals could give every originally reachable room a route to a goal. The lobby already counts as a goal, but the player can take the lift to the pit. All 40 proposed wait actions leave the player there, so the check rules out a repair without trying subsequences.

Use {name Gamelib.Transitions.blockedEscapes}`blockedEscapes` to list the rooms that fail this check in the original reachability order. By {name Gamelib.Transitions.blockedEscapes_sound}`blockedEscapes_sound`, a single listed room rules out every affordable repair.

An empty list leaves the question open. The preliminary search keeps the first existing binding for each room and action. For unbound pairs it considers all individually affordable proposals, even conflicting ones. With a budget of one, the search sees both `climb` and `walk`, but together they cost two.

The search drops proposals that exceed the budget or repeat a binding from the original table. It keeps competing proposals for a new binding because skipping the first can make a later one usable. When the preliminary check passes, the search uses indexed audits to test subsequences of the remaining proposals. {name Gamelib.Transitions.repairEscapesIndexed_eq}`repairEscapesIndexed_eq` proves that both methods return the same result, including the choice between tied repairs.

{name Gamelib.Transitions.repairEscapes_spec}`Transitions.repairEscapes_spec` guarantees minimum total cost among the supplied subsequences. Ties favor skipping the first row where two choices differ. The budget includes its endpoint. An empty list means the current table already works. A result of `none` rules out affordable repairs using these proposals. With no goals, even the empty trace has no continuation to a goal.

Keep the candidate list small. The search can check exponentially many subsequences because adding another row can create a new trap. Use {ref "planning-shortest-trap"}[the shortest trap search] to investigate an unsuccessful design.

# Check for an escape from every reachable state
%%%
tag := "planning-check-for-an-escape-from-every-reachable-state"
%%%

A menu opens settings with `true` and returns home with `false`. Disabling the return action traps the player after a single input. The initial state already satisfies the goal, so checking only whether the player can reach home at least once would miss the bug.

Import `Gamelib.Verification.Recovery.Analysis`.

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

Import `Gamelib.Verification.Recovery.Worst`.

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

Import `Gamelib.Simulation.Claims`, `Gamelib.Verification.Recovery.Worst`.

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
{name Gamelib.System.worstRecoveryWhen_replay}`System.worstRecoveryWhen_replay` proves that the setup reaches a trigger and the return reaches the goal. The combined replay preserves both signal lists in order, including duplicates.

`System.worstRecoveryWhen_longest` proves that every reachable trigger state
admits a permitted continuation of at most `rest.length` actions and that
the reported state requires that many. A shorter setup can only reach a
trigger with a smaller minimum. Players who take detours can use more inputs.

Use {name Gamelib.System.worstRecoveryWhen_sound}`System.worstRecoveryWhen_sound` to handle all search results. If every trigger already satisfies the goal, the continuation is empty.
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

Import `Gamelib.Verification.Recovery.Budget`.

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

Import `Gamelib.Verification.Recovery.Worst`.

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

# Share a sighting across a patrol
%%%
tag := "planning-patrol"
%%%

A wall blocks the rear guard's view of an intruder. The forward guard reports the intruder once. Both guards steer from the same snapshot, so neither reacts to a position reached during this tick.

Import `Gamelib.AI.Perception`, `Gamelib.AI.Flock`.

```lean
namespace PlanningExamples.Patrol
open Gamelib

def patrol (front : Bool) : Flock.Member :=
  ⟨⟨if front then 4 else 0,0,0⟩,⟨0,0,0⟩⟩
def view (front : Bool) : Sight := ⟨(patrol front).position,⟨1,0,0⟩,8,1/2⟩
def wall : Box3 := ⟨⟨2,-1,-1⟩,⟨2,1,1⟩⟩
def intruder : Vec3 := ⟨6,1,0⟩
def alerts := Sight.shared [view false,view true] [wall] id [intruder]
#guard !(view false).sees [wall] intruder
#guard alerts == [intruder]

def regroup : Flock := ⟨5,1,1,0,2,1⟩
def next := if alerts.isEmpty then [] else regroup.step [false,true] patrol
#guard next.map (fun p => p.2.position.x) == [1,3]

end PlanningExamples.Patrol
```

# Plan around a counterattack
%%%
tag := "planning-counterattack"
%%%

Holding the gate earns one point and ends the encounter. Charging earns three points but lets the opponent retaliate for a loss of four. The first turn alone favors charging. Looking two turns ahead favors holding.

Import `Gamelib.Simulation.Policy`, `Gamelib.Core.Probability.Expectation`.

```lean
namespace PlanningExamples.Gate
open Gamelib

def gate : Gamelib.Process Nat Bool where
  actions := [false,true]
  step
    | 0, false => some (.certain (2,1))
    | 0, true => some (.certain (1,3))
    | 1, retaliate => some (.certain (2,if retaliate then -4 else 0))
    | _, _ => none

def opening (depth : Nat) :=
  (gate.minimax (· != 1) [0,1,2] depth).toOption.bind (·.get? 0)

#guard opening 1 == some ⟨some true,3⟩
#guard opening 2 == some ⟨some false,1⟩

end PlanningExamples.Gate
```

# Bound a landing time between ticks
%%%
tag := "planning-contact-window"
%%%

A falling crate starts two units above the floor. Its gap at time `t` is `2 − t²`. The crate touches the floor at √2 ticks. Use {name}`Gamelib.Quadratic.firstNonpositive` for the first whole tick by which it has landed. For a tighter bound, pass a deadline and a bit count to {name}`Gamelib.Quadratic.contactWindow`.

Import `Gamelib.Physics.ContactTime`.

```lean
namespace PlanningExamples.Crate
open Gamelib

def gap : Quadratic := ⟨-1,0,2⟩
def low : Rat := 181/128
def high : Rat := 2897/2048

#guard gap.firstNonpositive 2 == some (2,2)
#guard gap.contactWindow 2 12 == some (low,high)
#guard low*low < 2 && 2 < high*high
#guard high - low == 1/2048
#guard gap.contactWindow low 12 == none

example {lo hi : Rat} (bits : Nat) (found : gap.contactWindow 2 bits = some (lo,hi)) :
    (hi-lo) * 2^bits ≤ 2 :=
  (gap.contactWindow_spec found).2.2.2.2.2

end PlanningExamples.Crate
```

With a deadline of two ticks, twelve refinements give a window at most `1/2048` tick wide. The squared endpoints above put √2 inside that window.

{name}`Gamelib.Quadratic.contactWindow_spec` quantifies over rational times. It guarantees a nonpositive gap at the upper endpoint and positive gaps at all nonnegative rational times before the lower endpoint. For a nonnegative deadline, {name}`Gamelib.Quadratic.contactWindow_none_iff` rules out contact at any rational time through that deadline. A negative deadline also returns `none`.

# Pin a five-link arm at three points
%%%
tag := "planning-guided-ik"
%%%

A crane has two folding sections joined by a rigid spacer. Pin the first section at (2, 0, 0), the spacer at (2, 0, 1) and the hook at (4, 0, 1). Each {name}`Gamelib.Animation.GuidedIK.Span.pair` takes its link lengths from a straight reference pose. The poles put the two free joints on opposite sides of the arm.

Import `Gamelib.Presentation.GuidedIK`.

```lean
namespace PlanningExamples.Crane
open Gamelib Gamelib.Animation Gamelib.Animation.GuidedIK

def base : Vector3 := ⟨0,0,0⟩
def straight (n : Rat) : TwoBone := ⟨base,⟨n,0,0⟩,⟨2*n,0,0⟩⟩
def crane (spacerSq : Rat) : List Span :=
  [.pair ⟨2,0,0⟩ (straight 2) ⟨0,1,0⟩,
   .single ⟨2,0,1⟩ spacerSq,
   .pair ⟨4,0,1⟩ (straight 3) ⟨2,-1,1⟩]

def heights (joints : List (Option Joint)) :=
  joints.map fun joint => joint.map fun j => (j.box.y.first,j.box.y.last)
#guard (solve? 100 base (crane 1)).map heights ==
  some [some (173/100,174/100),none,some (-283/100,-282/100)]
#guard (solve? 100 base (crane 4)).isNone
end PlanningExamples.Crane
```

{name}`Gamelib.Animation.GuidedIK.solve?` encloses the two joint heights √3 and −√8 separately. The middle row is empty because {name}`Gamelib.Animation.GuidedIK.Span.single` has no free joint. Changing the spacer’s squared length to four makes its pins incompatible, so the whole solve fails.

# Reach a target without intermediate pins
%%%
tag := "planning-free-ik"
%%%

A three-link arm can fold back to its base if all three links have length one. Replace the middle link with a six-unit beam and the tip stays at least four units from the base. Give {name}`Gamelib.Animation.FreeIK.solve?` the link lengths in order and the target distance. The initial axis points toward the target.

Import `Gamelib.Presentation.FreeIK`.

```lean
namespace PlanningExamples.FoldingArm
open Gamelib.Animation.FreeIK

#guard (solve? [1,1,1] 0).any fun p =>
  p.error == 0 && p.steps == [⟨1,0⟩,⟨1/2,3/4⟩,⟨1,0⟩]
#guard (solve? [1,6,1] 2).any fun p => p.reach == 4 && p.error == 2
#guard (solve? [1,6,1] 9).any fun p => p.reach == 8 && p.error == 1
#guard (solve? [1,-1,1] 2).isNone
end PlanningExamples.FoldingArm
```

Each {name}`Gamelib.Animation.FreeIK.Step` stores the forward offset and the square of the transverse offset. For the middle step of the folded arm the transverse offset is √3/2. Use {name}`Gamelib.Animation.FreeIK.Step.bounds?` for a rational enclosure. Reorient the local frame toward the selected tip after each link. The nearest-tip guarantee assumes free joints with no obstacles or angle limits.

# Bracket a rotating sphere’s first contact
%%%
tag := "planning-orbit-contact"
%%%

A sphere center moves on a circle of radius five. Set the half-angle tangent to time squared. The center passes through (3,4,0) only at √(1/2) of the frame. Use zero contact distance to test this single instant.

Import `Gamelib.Physics.OrbitContact`.

```lean
namespace PlanningExamples.Orbit
open Gamelib.Motion

def pass : OrbitContact :=
  {arm := 5, target := ⟨3,4,0⟩, distance := 0, power := 1}

#guard pass.first? 10 == some (724/1024,725/1024)
#guard pass.clearThrough (724/1024) && !pass.clearThrough (725/1024)
#guard {pass with target := ⟨3,4,1⟩}.first? 10 == none
end PlanningExamples.Orbit
```

{name}`Gamelib.Motion.OrbitContact.clearThrough` checks the entire prefix of the frame. The upper endpoint returned by {name}`Gamelib.Motion.OrbitContact.first?` can lie after separation. For spheres with positive radii, use their sum as the contact distance. The second center stays fixed in the orbit frame.
