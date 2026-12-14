# Modeling game systems

[Module guide](Modules.md) · [Verification guide](Verification.md)

## Give content a checked type

Use a channel type for the kinds of output your game supports. A slot accepts an identifier only when the catalog lists it once and includes the requested channel.

```lean
import Gamelib
open Gamelib

inductive Channel where
  | icon | sound
  deriving DecidableEq

def catalog : Catalog String Channel :=
  ⟨[("bell", [.sound]), ("coin", [.icon])]⟩

structure Reward where
  icon : SlotRef catalog .icon
  cue : SlotRef catalog .sound
  amount : Nat

def reward : Template Nat Reward :=
  ⟨fun n => ⟨{ id := "coin" }, { id := "bell" }, n⟩⟩

def bonus := reward.derive fun _ r => { r with amount := 2 * r.amount }
def amounts := Distribution.percent [(1,75), (3,25)]
#guard (bonus.sample amounts [74,75,100]).map (·.amount) == [2,6,2]
```

Each `derive` applies its edit after the parent builds the value. Use `adapt` to change the input type. Use `generate` to retain the full distribution. For reproducible samples, `sample` reduces each supplied number modulo the total weight. Uniform sampling requires uniform residues.

For a known value, use `rule.certify` with evidence that the check passes. For values loaded at runtime, `rule.validate` returns an optional `Checked rule`. A `Ref scope` proves membership only. Use `SlotRef` when duplicate identifiers must fail. An `Inventory Item n` counts list entries, including duplicates.

## Measure success over repeated attempts

```lean
import Gamelib.Core.Probability
open Gamelib

def attempt (done : Bool) : Distribution Bool :=
  if done then .certain true else .percent [(true,25),(false,75)]

def afterTwo := (Distribution.certain false).evolve attempt 2
#guard afterTwo.probability id == 7/16
#guard afterTwo.variance (fun x => if x then 1 else 0) == 63/256
#guard (afterTwo.given id).map (·.probability id) == some 1
```

Use `bind` for branches with different ticket totals. Each branch contributes its conditional probability. Conditioning on an event with zero mass returns `none`. Each step of `evolve` merges equal outcomes, drops zero weights and divides by the common factor. This preserves probabilities but can change ticket order and counts.

Pass level outcomes to `difficultyViolations` to find clear rates outside each level's inclusive band. For a fixed policy, `System.balances` records opening cash and each signed event. A disabled action reports the zero-based tick, state and action. A policy returning `none` ends the run.

## Choose an action for a finite horizon

```lean
import Gamelib.Simulation.Policy
open Gamelib

def farm : Gamelib.Process Bool Bool where
  actions := [false,true]
  step grown plant :=
    if grown then some (.certain (true,4))
    else if plant then some (.certain (true,0))
    else some (.certain (false,1))

#guard (farm.optimize [false,true] 2).toOption.any fun values =>
  values.get? false == some ⟨some true,4⟩
```

For each state, `optimize` returns the first action that maximizes expected immediate reward plus discounted future value. Include all positive-weight successors in the state list. A missing successor returns `Except.error`. At horizon zero or with no enabled actions, the result uses the terminal score and no action. Recompute with the remaining horizon for later decisions. The discount is a rational multiplier with default 1.

## Find a reachable goal

```lean
import Gamelib.AI.Planning
open Gamelib

def meter : Gamelib.System Nat Nat Unit :=
  ⟨0, fun s a => if s + a ≤ 6 then some ⟨s+a,[]⟩ else none⟩

#guard meter.routeTo [1,2] 3 (· ≥ 5) == some [1,2,2]
#guard meter.findRoute [1,2] 3 (· ≥ 5) == .found [1,2,2]
#guard meter.findRoute [1,2] 2 (· ≥ 5) == .cutoff
#guard meter.findRoute [2] 3 (· == 5) == .unreachable
#guard !(meter.explore [1,2] 2).complete
#guard (meter.explore [1,2] 3).complete
```

Use `plan` for an exact state or `routeTo` for a predicate. Breadth-first search minimizes action count and breaks ties in input order. Include all relevant history in the state. Equal states must hash equally. Use `counterexample` for checks that distinguish event histories. The order of `Reachability.violations` depends on hash table traversal.

A complete search has no unseen successors under the supplied actions. An incomplete search still includes all states within the depth limit. A missing plan then rules out only routes within that limit.

Use `findRoute` when you need a checked result. It records distances during the search and checks them against the transitions. `System.findRoute_sound` gives these guarantees for the supplied actions. The shared predicate `RouteResult.Spec` also applies to transition searches and grid routes. Use `RouteResult.Spec.transfer` to express the same guarantees for an equivalent path condition.

| Result | Guarantee |
|---|---|
| `.found path` | The path replays successfully, reaches a goal within the limit and uses the fewest actions. |
| `.cutoff` | No path up to and including the limit reaches a goal. Longer paths remain undecided. |
| `.unreachable` | No finite path reaches a goal. |
| `.invalidCertificate` | The checks failed. The search gives no verdict. |

In the meter example, using only increments of two makes 5 unreachable. Adding increments of one changes the answer. To exclude a state for the entire system, prove that the list covers every enabled action at every reachable state.

```lean
import Gamelib.Verification.Reachability
open Gamelib

def counter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s inc => some ⟨if inc then min 2 (s+1) else 0,[]⟩⟩

#guard counter.findRoute [false,true] 2 (· == 3) == .unreachable

example (s : Nat) (hr : counter.Reachable s) : s ≠ 3 := by
  have result : counter.findRoute [false,true] 2 (· == 3) = .unreachable := by native_decide
  have safe := counter.findRoute_unreachable result
    (fun _ _ a _ _ => by cases a <;> simp) hr
  simpa using safe
```

Here `native_decide` trusts Lean's compiled evaluation for the concrete search result. `findRoute_unreachable` combines that result with the coverage proof. The general theorem uses no native evaluation.

Behavior trees restart at the root each tick. A sequence stops on failure or a running action. A selector stops on success or a running action. Utility scores skip disabled choices and favor the first maximum. Check `shadowed` and `invalidActions` over the states you want to cover.

## Test a doorway with different footprints

The wall at x = 2 leaves one open row at y = 1. Both actors fit at the start and destination. Only the shorter one can cross.

```lean
import Gamelib.Space.Passage
open Gamelib

def room : FloorPlan := ⟨⟨0,0,5,3⟩, [⟨2,0,1,1⟩, ⟨2,2,1,1⟩]⟩

#guard room.route (1,1) (0,1) (4,1) GridMove.unitSteps 4 ==
  .found (List.replicate 4 (.east 1))
#guard room.route (1,2) (0,1) (4,1) GridMove.unitSteps 9 == .unreachable
#guard room.follow (1,1) (0,0) [.east 4] == none
#guard room.follow (1,1) (0,1) [.east 4] == some (4,1)
```

Pass the footprint as `(width,height)` and positions as the top-left corner. Coordinates increase to the right and down. Walls can touch the footprint along an edge. Each move sweeps the entire rectangle along one axis. A zero-length move checks the current placement. Moving past coordinate zero fails.

Use `follow` to test a proposed path. Use `route` to minimize the number of moves from the supplied list. For example, `.east 4` costs one move and checks the three intermediate positions too. The model keeps the footprint fixed and the walls stationary.

`route_sound` proves shortest length for a found route. A `cutoff` excludes routes through the given move count. An `unreachable` result excludes routes of any length, including when either endpoint fails the fit check. Treat `invalidCertificate` as inconclusive. With the same anchors and moves, `unreachable_larger` extends an impossibility result for a positive footprint to any footprint at least as wide and tall.

## Wait for a timed door

The middle tile closes on turn 0 of a three-turn cycle. Starting on turn 0, the actor can wait once, enter the doorway on turn 1 and leave on turn 2.

```lean
import Gamelib.Space.PhasePlan
open Gamelib

def doors := PhasePlan.periodic fun phase : Fin 3 =>
  ⟨⟨0,0,3,1⟩, if phase == 0 then [⟨1,0,1,1⟩] else []⟩

#guard doors.route (1,1) (0,0,0) (2,0) [.east 1,.wait] 3 ==
  .found [.wait,.east 1,.east 1]
#guard doors.route (1,1) (0,0,0) (2,0) [.east 1] 3 == .unreachable
#guard doors.follow (1,1) (2,0,0) [.east 1] == none
#guard doors.follow (1,1) (2,1,0) [.east 1] == some (0,2,0)
```

The starting state contains the phase, x and y. Each move takes one turn. Include `GridMove.wait` (an alias for `.east 0`) to let the actor stay put for a turn. The actor must clear the whole move under the current layout and fit at the destination under the next layout. On turn 2 the actor can leave the doorway before it closes. Entering it on that turn fails. Walls switch between turns without traveling through intervening space.

Use `PhasePlan.route` to find a shortest path to the target in any phase. The search distinguishes visits to the same tile in different phases. `route_sound` uses the same [result guarantees](#find-a-reachable-goal) as `System.findRoute`. With `periodic`, `periodic_arrival` proves the final phase equals the starting phase plus the path length modulo the period.

For a pressure plate, supply a custom `PhasePlan.update` that records whether the actor stepped on the plate. It receives the prior phase, departure point, move and arrival point. Use `turn_on_path` to recover the clearance checks and phase change for any step of a successful path.

## Route past moving obstacles

A cart and the player exchange positions in a single turn. Both endpoints are free when the player occupies them. The two actors overlap between one quarter and three quarters of the turn.

```lean
import Gamelib.Space.Traffic
open Gamelib

def aisle : Traffic (Fin 2) String where
  plan := PhasePlan.periodic fun _ => ⟨⟨0,0,3,2⟩,[]⟩
  obstacles := ["cart"]
  extent _ := (1,1)
  anchor phase _ := if phase == 0 then (2,1) else (0,1)

#guard aisle.conflicts (1,1) (0,0,1) (1,2,1) == [("cart",1/4,3/4)]
#guard aisle.advance (1,1) (0,0,1) (.east 2) == none
#guard aisle.route (1,1) (0,0,1) (2,1) [.east 2,.wait] 2 == .unreachable
#guard aisle.route (1,1) (0,0,0) (2,0) [.east 2,.wait] 2 == .found [.east 2]
```

List moving obstacles separately from the walls in `plan.layout`. Each obstacle keeps its dimensions and travels in a straight line between its two phase anchors at constant speed. The player follows the same timing, even when a move covers multiple cells. Waiting can cause a collision. Touching edges alone is safe.

Pass two states to `conflicts` to inspect a proposed translation. It reports obstacle IDs and time bounds in list order. It checks moving obstacles only. Use `advance` to check the underlying phase update and walls too. `route_sound` gives the shortest-path guarantees for `route`. For any step in a successful replay, `turn_on_path` proves that the phase plan accepts the move and no listed obstacle overlaps the player at any rational time strictly inside the turn.

## Check a moving body

`Motion.Frame` uses integer positions and quarter turns. `Body.sweep` returns rational bounds for positive-area overlap during a linear step from time 0 to 1. The boxes keep their axis alignment. Touching alone gives no hit. For rational times strictly between 0 and 1, `Body.sweep_interior` proves that a time falls strictly inside the returned interval exactly when the boxes overlap. `Body.sweep_iff` proves that the check returns an interval exactly when such a time exists.

Build a `SpatialIndex` with a positive cell width. A query returns each overlapping identifier once. Use `region` to explore translations against static obstacles. It rejects empty or obstructed starting boxes and checks the full path of each move. Supply boundary obstacles to enclose a map.

## Recover a session

Pass each authenticated identity alongside its submission. `Session.orders` checks the sender, turn, roster and permissions against the same starting state. The resolver receives one choice per player in roster order. `collectRound_iff` proves that rebuilding the submissions from those choices gives a permutation of the input. Every player appears once and every command belongs to the requested turn.

```lean
import Gamelib.Simulation.Session
open Gamelib

def matchSession : Session Nat (List Nat) Nat where
  players := [2,1]
  authorized := fun _ player choice => choice ≤ player
  resolve := fun history orders => some (history ++ orders.map Prod.snd)

def checkpoint : Snapshot (List Nat) := ⟨4,[]⟩
def packets : List (Nat × Submission Nat Nat) :=
  [(1,⟨1,4,1⟩),(2,⟨2,4,2⟩)]

#guard matchSession.advance checkpoint packets.reverse == some ⟨5,[2,1]⟩
#guard match matchSession.replayChecked checkpoint [packets,packets] with
  | .error failure =>
    failure.before == ⟨5,[2,1]⟩ && failure.issue == .wrongTurn 1 4
  | .ok _ => false
```

The first round succeeds. Reusing the same packets fails because turn 5 requires new submissions. `checkOrders` reports identity mismatches, invalid rosters, wrong turns, missing or duplicate participants, unexpected senders and unauthorized choices. `checkRound` also reports resolver rejection. When several packets fail at the same stage, the reported player can depend on arrival order.

`advance_perm` and `replay_perm` prove that reordering packets within a turn preserves acceptance and the resulting snapshot. Keep the turns themselves in order. Each accepted turn increments the turn number by one. `replayChecked_eq` connects the diagnostic replay to `replay`. On failure, `first_rejection` proves that the earlier rounds replay to the reported snapshot and the next round fails there.

For reconnection, supply a trusted checkpoint, the authoritative current snapshot and all intervening rounds. Recovery requires roster membership and exact replay agreement on both turn and state. `reconnect_suffix` lets you start at a verified intermediate checkpoint and replay only the remaining rounds. The caller handles transport, authentication and storage.

## Simplify a proof

```lean
import Gamelib.Tactic
open Gamelib

example (f : Motion.Frame) (p : Motion.Point) (rule : Check Motion.Point) :
    (rule.validate (f.localPoint (f.world p))).isSome = rule.test p := by
  simp only [game_simps]
```

Use `decide` for closed, decidable goals. The [simp set](../Gamelib/Tactic.lean) also includes inventory capacity, template edits, rate composition, solvency, growth and reconnection.

## Check what a composition guarantees

Use the [composition tests](../GamelibTest/Composition.lean) to compare these cases. Each test supplies the relevant state, inputs or measurements.

| Design question | Operation | Limit |
|---|---|---|
| Which offered route meets a deadline at minimum cost? | Filter by arrival time, then use `preferBy` with cost, arrival, stops and ID in that order. | The caller supplies routes. `System.plan` minimizes action count, so it can prefer one expensive step to two cheap steps. |
| Does a sprite sheet contain all required frames? | Map each state to a cell with `Zones.grid` and check the sheet bounds and anchors with `Zones.valid`. | Supply the mapping and pivot. Bounds alone cannot identify the artwork in a cell. |
| Does a choice require several facts and one of two alternatives? | Put the shared facts in `Gate.required` and each alternative in its own list. | Compute facts such as level thresholds from the current state before calling `opened`. |
| Can a player pay from a specific account? | Give each account a separate key and call `Exchange.settle`. | The caller decides who may spend from each account. |
| Did each prompt receive a response? | Use `Response.answered` for independent deadlines. | One input can satisfy two overlapping prompts. Use `Prompt.judge` for exclusive presses. |
| Did music pause while menu sounds continued? | Check track membership with `Presentation.expected`. | A shared track emits no start or stop. Use `Clocks` to track each playback position across pause and resume. |
| Do objects touch at a boundary? | Use `Box3.touches` for closed contact and `Box3.penetrates` for positive volume. | Use `Motion.Body.contact` for penetration and `Motion.Capsule.sweep` for translating capsules. |
| Do pieces cover a board exactly? | Use `Cover.exactFit` for occupied cells or `Cover.solve` to enumerate placements. | Distinct origins from `allocations` alone allow overlapping pieces. |

Keep story interpretations, authored mappings and design priorities in the project. When a requirement depends on player understanding or perceived quality, supply observations and specify the acceptance criterion separately.

## Pause gameplay while a menu fade continues

```lean
import Gamelib.Time.Clock
open Gamelib

inductive Bus where
  | world | soundtrack | menu
  deriving DecidableEq

def live : Clocks Bus := fun _ => ⟨175,false⟩
def stopped := (live.setPaused (· != .menu) true).advance 50
def nextFrame := (stopped.setPaused (fun _ => true) false).advance 1
def fade : Ramp := { start := 1, finish := 0, duration := 50 }
#guard (stopped .menu).sample fade 175 == 0
#guard ((stopped .soundtrack).phase 100).val == 75
#guard (nextFrame .world).ticks == 176
```

Supply elapsed ticks per update. Paused cursors discard elapsed time. Resuming preserves the cursor position. Use the menu clock for the gain envelope if the sound cursor must stay frozen. The ramp duration and start tick use the sampling clock's units. The caller stores the previous game mode and applies playback commands.

## Give each press to one prompt

```lean
import Gamelib.Interaction.Consumption
open Gamelib

def cue : Prompt Nat := { key := 1, start := 2, target := ⟨4,6,by decide⟩, stop := 8 }
def traceKeys : Timeline Nat (KeyChange Nat) := [⟨4,1,true⟩,⟨5,1,true⟩]
#guard (Prompt.judge [cue,cue] traceKeys 8).results == [(.hit,some 0),(.missed,none)]
```

Pass the full trace and the keys held before it started. Event IDs are zero-based positions in this trace. Presses follow timestamp order with source order breaking ties. A repeated down event needs an intervening release to count again.

Prompts claim presses in list order. Each takes the earliest unused press of its key between start and stop, including both endpoints. An early or late press consumes the attempt. The target includes both endpoints. A prompt without a press stays pending until its stop tick. The result lists unused fresh presses observed by the supplied tick. `Judgments.unique` proves that assigned IDs never repeat.

Use `KeyChange.quiet` for a rest. A key held on entry fails the rest even if the first event at the boundary releases it. Check the complete interval before awarding a rest.

## Resolve contact and bound damping

```lean
import Gamelib.Physics.Capsule
import Gamelib.Physics.Contact
import Gamelib.Physics.Drag
open Gamelib.Motion

def player : Body := ⟨⟨2,2⟩,(0,0)⟩
def wall : Body := ⟨⟨2,2⟩,(3,0)⟩
#guard (player.separate wall 1).center == (-2,0)

def mover : Capsule := ⟨⟨0,0,0⟩,⟨0,4,0⟩,1⟩
def obstacle : Capsule := ⟨⟨5,2,-2⟩,⟨5,2,2⟩,1⟩
#guard (mover.sweep ⟨10,0,0⟩ obstacle ⟨0,0,0⟩ 12).any fun (lo,hi) =>
  lo ≤ 3/10 && 3/10 ≤ hi && hi-lo ≤ 1/4096
#guard (damp 10 1 1 (1/1000000) 10).isSome
```

For positive-area 2D box overlap, `contact` gives the minimum axial displacement of the first box away from the second. Equal depths favor x. Equal centers on the chosen axis favor the positive direction. `Body.separated` proves separation for any nonnegative margin against that box. Check other obstacles again after moving.

Capsules use integer endpoints and radii in one fixed-point unit. Endpoints may coincide to form a sphere. Both capsules translate at constant velocities with fixed orientations. Supply each displacement over the full step. The sweep minimizes squared centerline distance over both segments and the time interval using rational arithmetic. It includes tangency. An initial contact returns `(0,0)`. Bisection brackets the first contact within 2 to the power of minus the requested bit count, as a fraction of the step.

Use `enters` to exclude grazing. At existing contact it checks inward motion. The static `normal` points from the second centerline toward the first without normalization. Coincident closest points give no direction.

For drag, use reciprocal time units for the rate and matching units for elapsed time. `dragBounds x n` bounds the multiplier for nonnegative exposure `x = rate × elapsed`. It splits the exposure into equal parts of at most one, sums the positive exponential series through order `n`, bounds the remaining terms by a geometric series and takes reciprocals. `damp` uses the midpoint and rejects negative parameters other than velocity or a bracket wider than twice the multiplier tolerance. Increase the order if necessary. Large exposures can produce large rational denominators.

## Cover a board with multi-cell pieces

```lean
import Gamelib.Verification.Cover
open Gamelib Gamelib.Motion

def board : List Point := [(0,0),(1,0),(0,1),(1,1)]
def domino := Cover.placements board board [.identity,.left] [(0,0),(1,0)]
#guard (Cover.solve (fun _ => domino) board [0,1]).length == 4
#guard !Cover.exactFit [0,1,2] [[0,1],[1,2]]
```

Supply the target cells, candidate pivots, allowed quarter turns and local shape offsets. `placements` removes duplicate footprints after sorting cells. Supply custom footprints directly for other geometries.

`Cover.exactFit_iff` characterizes exact coverage by cell membership and absence of duplicates. `Cover.solve_iff` proves that a solution appears exactly when each item has an allowed nonempty footprint in input order and the footprints cover the board exactly. The example counts both orders of the two labeled pieces. Search prunes occupied cells but enumerates all solutions, so the cost can grow exponentially.

## Find an exposed input area

```lean
import Gamelib.Interaction.Access
open Gamelib

def overlay : Panel Nat Bool Unit Unit := ⟨⟨0,0,100,100⟩,[
  {id := 0, frame := ⟨0,0,100,100⟩, handle := fun _ _ => some ()},
  {id := 1, frame := ⟨24,0,52,100⟩, visible := id,
    enabled := fun _ => false, handle := fun _ _ => none}]⟩

#guard overlay.smallTargets true (40,40) == []
#guard (overlay.exposed true 0 (40,40)).isNone
#guard (overlay.exposed true 0 (24,100)).isSome
```

The center overlay leaves two strips 24 pixels wide. The underlying button passes the frame-size check but cannot expose a 40 by 40 rectangle. Disabled overlays still intercept input. Check `Panel.valid` first. A hidden or disabled target, an invalid panel and insufficient room all yield `none`.

`Panel.exposed_sound` proves that every point in a returned rectangle reaches the named enabled widget. Use `Panel.diagnose` to test the actual action at a point. For arbitrary blockers, `Rect.findSpace_iff` proves that searching only the container origin and blocker edges suffices. Work depends on the number of blockers rather than the screen resolution.

## Limit overlapping sounds and effects

Three sounds play on a bus with two voices. At tick 4 the bus needs an extra voice. Two sounds end at tick 5.

```lean
import Gamelib.Time.Capacity
open Gamelib

def bus : Capacity Nat := { limit := 2 }
def sounds : List (Booking Unit Nat) :=
  [⟨(),8,⟨0,5,by decide⟩⟩,⟨(),4,⟨3,10,by decide⟩⟩,⟨(),3,⟨4,5,by decide⟩⟩]
#guard bus.profile () sounds == [(0,1),(3,2),(4,3),(5,1),(10,0)]
#guard bus.peak () sounds == 3
#guard bus.peakTime () sounds == 4
#guard bus.overloads () sounds == [4]
#guard (bus.overloadSpans () sounds).map (fun w => (w.start,w.stop)) == [(4,5)]
#guard (bus.overloadWindows () sounds).map (fun (w,ids) => (w.start,w.stop,ids)) ==
  [(4,5,[8,4,3])]
#guard bus.select (Capacity.activeAt () sounds 4) [ascending id] == [3,4]
```

Use one owner per resource pool. Each task costs one unit unless you supply a cost function. `peak` gives the smallest limit that covers every tick. `peak_spec` proves that `peakTime` returns the first tick with that load, including tick zero when all loads are zero. The search checks booking boundaries, so a long silence adds no work.

Use `profile` for a timeline of (tick, load) pairs. The sweep sorts starts and stops, then records one sample after all changes at each boundary. `mem_profile` and `profile_order` prove that each boundary appears once, in increasing order, with the same load as `loadAt`.

Use `overloads` for start ticks or `overloadSpans` for half-open windows. Each window includes its start and excludes its stop. A boundary splits a window even when one task replaces another at the same cost.

Request `overloadWindows` when you also need the active tasks in booking order, including duplicates. This report can grow quadratically if many tasks stay active across many boundaries. Use `overloadSpans` to avoid building those lists.

`overloadWindows_iff` proves that the report covers exactly the ticks above the limit and lists the tasks active at each tick. `overloadWindows_unique` rules out distinct windows covering the same tick. `peak_le_iff` connects the budget check to an empty list of overloads.

Use `select` at each scheduling decision. Equal ranks retain input order. Tasks that exceed the remaining budget leave room for later tasks. The caller decides whether a skipped effect can resume. Use `Timeline.debounce` before booking if repeated triggers should merge.

## Choose effects under a shared budget

Use `Capacity.select` when the first effect in priority order must play if it fits. Use `Capacity.allocate` when you want the greatest total value across the effects you play together.

This pool has ten units. Each pair gives the cost and value of one effect. The first effect costs six and scores nine. The other two fit together and score fourteen.

```lean
import Gamelib.Time.Allocation
open Gamelib

def effects : List (Nat × Int) := [(6,9),(5,7),(5,7)]
def pool : Capacity (Nat × Int) := ⟨10,Prod.fst⟩

#guard pool.select effects == [(6,9)]
#guard (pool.allocate Prod.snd effects).tasks == [(5,7),(5,7)]

def options := pool.frontier Prod.snd effects
#guard options.map (fun p => (p.used,p.score)) == [(0,0),(5,7),(6,9),(10,14)]
#guard (Capacity.Allocation.atMost options 7).tasks == [(6,9)]
```

Each occurrence can play once. The result keeps input order and reports `tasks`, `used` and `score`. Equal scores favor lower cost. If both match, the first differing input goes to the selection that includes it. This can include a free effect worth zero. Values are signed integers and costs are natural numbers.

For several budgets, compute `frontier` once at the largest limit. It lists the cheapest way to reach each improvement in score. Pass that list in order to `Allocation.atMost`. The search merges candidates by cost and discards choices that cannot improve the score. Its work depends on how many cost and score combinations survive each step. Large numbers of distinct tradeoffs can still make the search expensive.

`allocate_optimal` proves the budget, maximum score and minimum cost at that score. `frontier_optimal` gives the same guarantees for every smaller budget. `select_le_allocate` compares the score with any priority ordering. These guarantees cover one decision with additive values. For successive decisions, decide which tasks may stop or resume before building the next candidate list.

## Schedule uninterrupted clips on one channel

Use `Booking.schedule` when every selected clip must play from its fixed start to its fixed stop. The recap occupies the whole eight-tick window and scores eight. The intro and exit share a boundary at tick four and score nine together.

```lean
import Gamelib.Time.Playback
open Gamelib

abbrev Clip := Booking String (String × Int)
def queue : List Clip := [
  ⟨"voice",("exit",5),⟨4,8,by decide⟩⟩,
  ⟨"voice",("intro",4),⟨0,4,by decide⟩⟩,
  ⟨"voice",("recap",8),⟨0,8,by decide⟩⟩,
  ⟨"music",("theme",20),⟨0,8,by decide⟩⟩
]

def value (clip : Clip) := clip.task.2
def chosen := Booking.schedule value "voice" queue
#guard chosen.entries.map (·.task.1) == ["intro","exit"]
#guard chosen.score == 9

example (t : Nat) : (Capacity.activeAt "voice" chosen.entries t).length ≤ 1 :=
  Booking.schedule_single value "voice" queue t
```

Pass a signed value per booking and the owner of the resource. You can supply bookings in any order. The result lists the selected occurrences in playback order. Use separate calls for independent channels. Each channel allows one active booking at a time.

The scheduler sorts the start and stop events and scans backward. At each start, it compares skipping the clip with taking it plus the best schedule available at its stop. On equal totals it skips the current candidate. For equal starts the scan visits later input entries first. An empty schedule scores zero.

`Booking.schedule_optimal` proves that the result uses available occurrences, respects every selected window and scores at least as much as any compatible subset for the owner. `Booking.schedule_single` bounds the active count at every tick.

## Play every clip with the fewest channels

Use `Booking.channels` when each booking needs one interchangeable channel for its whole window. In this queue, the chime overlaps both lines. The two lines can reuse the same channel because one ends when the next begins.

```lean
import Gamelib.Time.Channels
open Gamelib

def queue : List (Booking String String) := [
  ⟨"dialogue","second line",⟨4,6,by decide⟩⟩,
  ⟨"dialogue","chime",⟨1,5,by decide⟩⟩,
  ⟨"dialogue","first line",⟨0,4,by decide⟩⟩,
  ⟨"music","theme",⟨0,8,by decide⟩⟩
]

def tracks := Booking.channels "dialogue" queue
#guard tracks.map (fun row => row.map Booking.task) ==
  [["first line","second line"],["chime"]]
#guard tracks.length == ({limit := 2} : Capacity String).peak "dialogue" queue
```

Each inner list gives one channel in playback order. The algorithm processes bookings by decreasing stop time, visiting equal stops in reverse input order. It uses the first channel with room before its earliest booking and opens a channel only when all existing channels are busy. For an empty pool you get an empty list.

`channels_packing` proves that every occurrence for the owner appears exactly once, including duplicates. `channels_order` proves chronological order. `channels_minimal` rules out a packing with fewer channels. Use `channels_fit_iff` to check an existing channel limit against the unit-cost overload report. These guarantees assume fixed windows, one channel per booking and no restrictions on which channel can play a clip.

## Route clips to eligible channels

Two channels can carry two clips at once. A long clip can use either channel, but it must keep that channel throughout playback. A short clip needs the left channel in the first half and another needs the right channel in the second half. The long clip has nowhere to play.

```lean
import Gamelib.Time.Routing
open Gamelib

abbrev Clip := Booking Unit String
def long : Clip := ⟨(), "line", ⟨0,4,by decide⟩⟩
def early : Clip := ⟨(), "early", ⟨0,2,by decide⟩⟩
def late : Clip := ⟨(), "late", ⟨2,4,by decide⟩⟩
def extra : Clip := ⟨(), "extra", ⟨4,5,by decide⟩⟩

def allowed (clip : Clip) :=
  match clip.task with
  | "early" => ["left"]
  | "late" => ["right"]
  | _ => ["left","right"]

#guard (Booking.routeChannels allowed [long,early]).map (·.map Prod.snd) ==
  some ["right","left"]
#guard Booking.channelOptions allowed [long,early] 0 == some ["right"]
#guard Booking.channelOptions allowed [long,early,late] 0 == some []
#guard Booking.channelOptions allowed [long,early] 2 == none
#guard (Booking.routeOn allowed [long,long] 0 "right").map (·.map Prod.snd) ==
  some ["right","left"]
#guard (Booking.routeChannels allowed [long,early,late]).isNone
#guard (Booking.channelConflict allowed [extra,long,early,late]).map (·.map Booking.task) ==
  some ["line","early","late"]
#guard match Booking.routePinned allowed [long,long,extra]
    [(2,"right"),(0,"left"),(1,"left")] with
  | .conflict pins => pins == [(0,"left"),(1,"left")]
  | _ => false
```

List eligible channels in preference order. `routeChannels` returns one booking and channel pair per input occurrence in input order. A channel can start another clip at the previous clip's stop. Equal channel IDs refer to the same resource across the entire input. For independent pools, include the pool ID in the channel ID or pass separate queues.

Use `channelOptions` to check which channels a booking can use in a complete routing. The long clip allows either channel on its own. With the early clip present, only the right channel works. A missing index gives `none`. An existing index in an impossible queue gives `some []`. Indices start at zero and distinguish repeated bookings.

Use `routeOn` to pin one occurrence and get a complete routing. The theorem `channelOptions_routeOn` proves that every listed channel has such a witness and that no other channel works. Options at different indices may require different routings. Use `classifyChannels` for the whole queue. It returns `.impossible`, `.unique pairs` or `.multiple first second` with two distinct routings.

Use `routePinned` to fix several channels at once. It keeps all bookings and isolates conflicting (index, channel) requests. Here the first two clips overlap. Both need the left channel under the requested pins. The third clip can keep its requested channel. `routePinned_sound` proves the guarantees for each result.

`routeChannels_valid` proves eligibility and freedom from overlaps. `routeChannels_none_iff` rules out every assignment when the search returns `none`. Use `channelConflict` to isolate a failing sublist. By `channelConflict_minimal`, removing any occurrence from it restores feasibility. Other conflicts may remain in the full queue. The sublist can depend on input order and can be larger than another conflict.

For other choices, use `Assignment.solve compatible rows`. Supply a list of candidates for each row. The predicate receives the earlier choice first for each pair. The search removes incompatible candidates from later rows and backtracks if necessary. Worst-case work grows exponentially. Conflict isolation can repeat the search once per input. For interchangeable channels, use [`Booking.channels`](#play-every-clip-with-the-fewest-channels).

## Check whether a design choice is forced

Two clothing slots accept several asset IDs. In this example each ID's first digit identifies its color family. The slots must use different families. The helmet can use two files, but each valid outfit has the same color scheme.

```lean
import Gamelib.Verification.Assignment
open Gamelib

def family (asset : Nat) := asset / 10
def compatible (a b : Nat) := family a != family b
def slots := [[11,12,21],[22]]

#guard Assignment.support compatible id slots 0 == [11,12]
#guard Assignment.solveAt compatible slots 0 (· == 21) == none
#guard Assignment.classifyBy compatible id slots == .multiple [11,22] [12,22]
#guard Assignment.classifyBy compatible family slots == .unique [11,22]
```

`classifyBy` compares the list of keys in row order. With `id`, every distinct file ID counts. With `family`, the two helmets count as the same choice. `classifyBy_sound` proves that a unique result fixes every key across all valid assignments. An empty problem has one solution, the empty list.

`support` checks each distinct key in the requested row and returns those that work in at least one complete assignment. It returns an empty list for a missing row. For a single condition, use `solveAt` to search once.

## Isolate conflicting design requests

Three player markers must use distinct colors. Each marker can use red, blue or green. A designer asks to reserve green for the environment. Any two markers can avoid green. All three cannot.

```lean
import Gamelib.Verification.Assignment
open Gamelib

def markers := List.replicate 3 ["red","blue","green"]
def avoidGreen (i : Nat) : Assignment.Restriction String :=
  ⟨i, fun color => color != "green"⟩

#guard Assignment.solveWith (· != ·) avoidGreen markers [0,2] ==
  some ["red","green","blue"]
#guard Assignment.diagnose (· != ·) avoidGreen markers [0,1,2] ==
  .conflict [0,1,2]
#guard Assignment.diagnose (· != ·) avoidGreen markers [3] == .invalidRow 3
#guard Assignment.diagnose (· != ·) avoidGreen [["red"],["red"]] [] == .impossible
```

Supply requests in your own type and map each one to a zero-based row and a predicate. Use `Assignment.Restriction.pin key i k` to require a specific key. Multiple requests on one row must all hold.

Use `solveWith` for a witness and `diagnose` to explain failures. The diagnostic checks row indices first. It returns `.assigned` with a complete solution, `.impossible` when the original design has no solution, or `.conflict` with a nonempty sublist of requests. The original rows remain in place throughout the check.

`diagnose_sound` proves that every proper sublist of the reported conflict admits a solution. A separate conflict elsewhere in the request list can still prevent a solution. Diagnosis may rerun the search once per request.

## Check a complete feedback recording

```lean
import Gamelib.Presentation.Feedback
open Gamelib

def bell : CueRule Nat Unit Nat :=
  ⟨⟨100,7⟩,(),[1],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩
def plan : CuePlan Nat Unit Nat := ⟨⟨[(1,[()])]⟩,[bell]⟩
def sounds : Timeline Nat (Cue Nat Unit Nat) := [⟨101,7,(),1⟩,⟨106,7,(),1⟩]
#guard bell.satisfied sounds
#guard plan.issues 106 sounds == [.unexpected 1]
```

The first bell meets the count. The second falls outside the allowed window. A closed plan requires each output to match at least one rule and every declared variant to resolve in the catalog. Multiple rules may count the same output. Use distinct trigger IDs to separate occurrences. Record through the last inclusive deadline, including for rules that forbid a cue. Error indices start at zero and refer to the original lists.

`CuePlan.issues_iff` connects the detailed report to `accepts`. For accepted recordings, `CuePlan.bound` proves that every emitted asset resolves on its channel.

## Require exactly one matching accessory

```lean
import Gamelib.Logic.Basic
open Gamelib

inductive Tag where
  | avatar | blue

def look : LinkRule Tag Unit :=
  ⟨.has .avatar,⟨1,1,by decide⟩,(),⟨1,1,by decide⟩,.has .blue⟩

def scene (ids : List Nat) : Graph Nat Tag Unit where
  nodes := ids
  has i tag := match tag with
    | .avatar => i == 0
    | .blue => i == 1
  link i _ j := i == 0 && j != 0

#guard (scene [0,1]).accepts look
#guard !(scene [0,1,2]).accepts look
#guard (scene [0,1,2]).wrongCounts look == [0]
#guard (scene [0,1,2]).wrongTargets look 0 == [2]
```

`Rule.needs` asks for at least one matching target. `Graph.accepts` also rejects duplicate node IDs, checks both inclusive count ranges and tests every target. Both operations inspect only registered nodes. Set the minimum source count to one when a missing source must fail.

Use `Assembly.mount` when the relation has a specific slot path. Unlike the first-match lookup in `resolve`, it rejects any assembly issue, including an unrelated cycle. A successful `Mounted` value carries evidence of the path, structural validity and the payload check.

## Assign each cue to one trigger

Two presses of the same button can share a sound and have overlapping response windows. Use `CuePlan.assign` when each recorded sound must count toward exactly one press.

```lean
import Gamelib.Presentation.Attribution
open Gamelib

def click (tick : Nat) : CueRule Unit Unit Nat :=
  ⟨⟨tick,()⟩,(),[1],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩

def presses : CuePlan Unit Unit Nat :=
  ⟨⟨[(1,[()])]⟩,[click 100,click 102]⟩
def shared : Timeline Nat (Cue Unit Unit Nat) := [⟨103,(),(),1⟩]

#guard presses.accepts 107 shared
#guard match presses.assign 107 shared with
  | .ok (.shortage [0,1]) => true
  | _ => false

#guard match presses.assign 107 (shared ++ [⟨101,(),(),1⟩]) with
  | .ok (.assigned [1,0]) => true
  | _ => false
```

Both windows include tick 103. With one sound the independent counts pass, but two presses need two separate sounds. With both recordings, only the first press can own tick 101. The assignment gives tick 103 to the second press. The output follows the original recording order, including when timestamps coincide.

| Result | Meaning |
|---|---|
| `.ok (.assigned owners)` | Each recording position has one rule index. All assigned counts fall inside their ranges. |
| `.ok (.shortage rules)` | Too few eligible recordings exist to meet the combined minimum of these rules. |
| `.ok (.overload rules)` | More recordings depend on these rules alone than their combined maximum allows. |
| `.error issues` | Inspect the recording, observation deadlines, asset bindings and forbidden cues. |
| `.ok .invalidInput` or `.ok .invalidCertificate` | No verdict. The generic solver rejected the indices or could not verify its result. |

A zero maximum forbids every matching cue, even when another rule could own it. Positive maxima apply to assigned cues. Use `CuePlan.accepts` separately for limits that must count every matching output.

`CuePlan.assign_sound` proves that the owner list covers the recording in order, each assigned rule accepts its cue and each count meets its bounds. `assign_impossible` excludes every assignment for a reported shortage or overload. The solver can find one feasible explanation of a recording. It cannot infer which trigger caused a sound when several assignments fit.

For other allocation problems, pass eligible bin indices and inclusive bin limits to `Matching.solve`. Each item needs exactly one owner. A bin with zero capacity takes no items. An item with no eligible bins produces an overload of the empty set when the minima are feasible. `Matching.solve_spec` checks the returned assignment or capacity inequality.

## Check translations and display budgets

Declare each message key and the slots it needs. The translation can reorder those slots. In this score display, the second translation puts the score before the name.

```lean
import Gamelib.Presentation.Localization
open Gamelib

inductive Field where
  | player | score
  deriving DecidableEq

def scores : Localization String Nat Field where
  locales := ["en","fr"]
  keys := [1]
  parameters := fun _ => [.player,.score]
  entries := [
    (("en",1),[.slot .player,.literal ": ",.slot .score]),
    (("fr",1),[.slot .score,.literal " / ",.slot .player])]

def values : Field → Option String
  | .player => some "Lee"
  | .score => some "42"

#guard scores.issues == []
#guard (scores.prepare.render "en" 1 values String.length 7).toOption == some "Lee: 42"
#guard scores.audit (fun _ _ => [values]) (fun _ _ => String.length) (fun _ _ => 7) ==
  [.sample "fr" 1 0 (.overflow 8 7)]
```

`Localization.issues` checks that both declaration lists are nonempty and contain no duplicates. Each declared pair needs one translation, and every translation needs a declared pair. `lookup_iff` requires a permutation of the slot list, so repeating a slot changes the required count. Use separate keys for plural forms or other variants that need different slots.

Keep `scores.prepare` for repeated lookups. `Localizer.render` reports the first unbound slot, rejects strings empty after trimming ASCII whitespace and measures the substituted text. Supply the metric for the target display. `String.length` counts Unicode code points and `String.utf8ByteSize` counts bytes. Neither measures the width of rendered glyphs.

`Localization.audit` reports table errors first. Once the table passes, it requires at least one set of values for each locale and key. Indices start at zero within each pair. `audit_iff` and `render_iff` describe exactly what the supplied samples establish.

For a bound on every possible substitution, give each slot a maximum length. Here the score display fits in 14 code points whenever the name uses at most eight and the score at most four.

```lean
import Gamelib.Presentation.Localization
open Gamelib

def line : List (TextPart Bool) := [.slot false,.literal ": ",.slot true]
def cap (isScore : Bool) := if isScore then 4 else 8

example (value : Bool → String) (h : ∀ k, (value k).length ≤ cap k) :
    (TextPart.format line value).length ≤ 14 := by
  exact Nat.le_trans (TextPart.format_length_le line value cap (fun k _ => h k)) (by decide)
```

`TextPart.extent` charges each slot occurrence. Use `format_bytes_le` for byte budgets. For a custom metric, `format_le` requires proof that the empty string measures zero and joining two strings costs at most the sum of their measurements.
