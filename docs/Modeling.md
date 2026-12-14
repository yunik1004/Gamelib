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

## Find the maximum reachable value

A meter starts at zero and holds up to five charges. An input either adds two charges or empties the meter. Two inputs reach four. Three reach five, and further inputs cannot exceed it.

```lean
import Gamelib.Verification.Reachability
open Gamelib

def meter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s add => some ⟨if add then min 5 (s+2) else 0,[]⟩⟩

#guard meter.peak [false,true] 2 id == .throughLimit 4 [true,true]
#guard meter.peak [false,true] 3 id == .exact 5 [true,true,true]
#guard meter.peak [false] 3 id == .exact 0 []

example (s : Nat) (reachable : meter.Reachable s) : s ≤ 5 := by
  have result : meter.peak [false,true] 3 id = .exact 5 [true,true,true] := by native_decide
  exact meter.peak_le result (fun _ _ a _ _ => by cases a <;> simp) reachable
```

Supply actions, an inclusive input limit and a state measurement with a total order. The search includes the initial state. `System.peak_sound` proves that the returned path reaches the reported value with the fewest actions. If several shortest paths reach the maximum, any one can appear.

An `.exact` result bounds all finite replays over the supplied actions. A `.throughLimit` result bounds replays up to the input limit. Treat `.invalidCertificate` as inconclusive. Use `System.peak_le` with an action coverage proof to extend an exact maximum to all reachable states. The example uses `native_decide` for the concrete computation.

## Check for an escape from every reachable state

A menu opens settings with `true` and returns home with `false`. Disabling the return action traps the player after a single input. The initial state already satisfies the goal, so checking only whether the player can reach home at least once would miss the bug.

```lean
import Gamelib.Verification.Recovery
open Gamelib

def menu (broken : Bool) : Gamelib.System Bool Bool Unit :=
  ⟨false,fun shown openIt =>
    if shown == openIt || (shown && broken) then none else some ⟨openIt,[]⟩⟩

def keys := [false,true]
def home (shown : Bool) := !shown

#guard match (menu true).recovery keys 1 home with
  | .trapped path => path == [true]
  | _ => false

#guard match (menu false).recovery keys 1 home with
  | .safe distances =>
    distances[true]? == some 1 &&
    (menu false).recoveryKeys keys distances true == [false]
  | _ => false
```

Pass the allowed actions, an inclusive exploration depth and a goal predicate. Use the same check on a controller from `Panel.modalController` with a goal such as `fun x => x.1.callers.isEmpty` to check whether the player can close all dialogs.

| Result | Meaning |
|---|---|
| `.safe distances` | Every reachable state has a route to a goal. The table gives the minimum number of actions from each such state. |
| `.trapped path` | Replaying the path reaches a state from which no continuation can reach a goal, even beyond the search limit. |
| `.cutoff` | The search reached its limit without certifying a trap or recovery from every state. |
| `.invalidCertificate` | Verification failed. The result gives no verdict. |

The search follows transitions backward from goals. It also treats edges leaving the explored region as possible exits. A closed trap on another branch can still yield a witness. All guarantees concern the supplied actions. A player who can exit may still choose to stay indefinitely.

`recovery_sound` proves the trap guarantee or validates the distance table. For a checked table, `recovery_replay` covers every successful replay. `recovery_witness` and `recovery_distance` prove that the recorded length is attainable and minimal. `mem_recoveryKeys` characterizes the first actions of all shortest escapes. At a goal the distance is zero and the list is empty.

## Find the longest return to a goal

A quick menu jumps directly from home to any of three screens. The back button moves up only one level. A player can reach screen 3 in one press and needs three more to return.

```lean
import Gamelib.Verification.Recovery
open Gamelib

def screens : Gamelib.System Nat Nat Unit where
  initial := 0
  step s a :=
    if s == 0 && a ≤ 3 then some ⟨a,[]⟩
    else if a == 0 then some ⟨s-1,[]⟩ else none

def keys := [0,1,2,3]
#guard screens.worstRecovery keys 1 (· == 0) == .longest [3] [0,0,0]
#guard match screens.recovery keys 1 (· == 0) with
  | .safe distances =>
    screens.recoveryPath keys distances 2 == some [0,0] &&
    screens.recoveryPath keys distances 0 == some [] &&
    screens.recoveryPath keys distances 4 == none
  | _ => false
```

`worstRecovery` maximizes the shortest escape length over all reachable states. The input limit bounds the search from the initial state. The escape itself can take more inputs. The result `.longest setup escape` lets you replay the setup and then the escape. The theorem `worstRecovery_sound` proves that no shorter escape works there, every reachable state has an escape at least as short, and every shorter setup admits a strictly shorter escape. These claims cover the supplied actions.

The search preserves `.trapped`, `.cutoff` and `.invalidCertificate` from `recovery`. It checks the maximum with a second forward search after validating the distance table. For repeated queries from specific states, keep the table from `.safe` and pass it to `recoveryPath` with the same actions. It follows the first distance-decreasing action in list order at each step. `recoveryPath_spec` proves that the path reaches the goal in the recorded number of actions for each state in a checked table.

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

## Simulate voice stealing on an audio bus

A warning interrupts a long ambient sound on a bus with one voice. A second ambient request arrives while the warning plays. The bus falls silent when the warning ends because neither ambient request resumes.

```lean
import Gamelib.Time.Voices
open Gamelib

def bus : VoicePool String :=
  ⟨1,fun clip => if clip == "warning" then 10 else 1⟩

def sounds : List (Booking String String) := [
  ⟨"effects","wind",⟨0,10,by decide⟩⟩,
  ⟨"effects","warning",⟨3,5,by decide⟩⟩,
  ⟨"effects","wind",⟨4,8,by decide⟩⟩]

#guard VoicePool.required "effects" sounds == 3
#guard (bus.firstLoss "effects" sounds).map (·.tick) == some 3
#guard bus.capacity.peakTime "effects" sounds == 4

def schedule := VoicePool.prepare "effects" sounds
#guard (schedule.firstLoss {bus with limit := 2}).map (·.tick) == some 4
#guard (schedule.firstLoss {bus with limit := 3}).isNone

def trace := schedule.frames bus
#guard trace.map (·.tick) == [0,3,4]
#guard trace.map (fun f => f.interrupted.map (·.index)) == [[],[0],[]]
#guard trace.map (fun f => f.rejected.map (·.index)) == [[],[],[2]]
#guard (VoicePool.snapshot trace 4).map (·.task) == ["warning"]
#guard (VoicePool.snapshot trace 5).isEmpty
#guard (bus.durations "effects" sounds).map (fun (v,n) => (v.index,n)) ==
  [(0,3),(1,2),(2,0)]
```

Use `VoicePool.required` to size the bus before choosing priorities. All three original windows overlap at tick 4, so preserving every sound takes three voices. `required_iff` proves that this minimum works for any priority function.

Use `bus.firstLoss` to inspect the earliest interruption or rejection without processing later batches. Here the first loss happens at tick 3, before peak demand. `firstLoss_spec` proves that the original demand first exceeds the limit at this tick. Later demand still counts interrupted clips until their scheduled stops, so a later overload need not cause another loss.

Use `VoicePool.prepare` once when testing several limits or priority functions on the same bus. It indexes bookings by start tick and preserves input order within each batch. `schedule.frames bus` returns the same trace as `bus.frames "effects" sounds`. The theorem `prepared_firstLoss` proves that both ways of finding the first loss agree.

Each booking takes one voice. `VoicePool.frames` groups starts on the selected bus by tick. It releases expired voices before ranking the remaining voices and new requests together. Higher scores win. Equal scores preserve the incumbent first, then the earlier input occurrence. Indices start at zero in the original booking list across all buses.

Each frame lists the voices still playing after the decision. `started` selects new admissions. `lost` combines interrupted voices and rejected arrivals. Natural endings never appear in `lost`. Reuse a trace with `snapshot` for repeated queries, including ticks without a frame. `playingAt` builds the trace for a single query.

Use `durations` to check how much of each sound plays. The first wind plays for three ticks, the warning plays for two and the rejected wind plays for zero. The result follows booking order on the selected bus. `duration_iff` proves that an occurrence with duration `n` appears in `playingAt` exactly from its scheduled start up to, but excluding, `start + n`. The calculation visits start batches and indexes losses by booking number, so it does not need to sample every tick.

`frames_valid` proves that every arrival appears once, a loss requires a full pool, and no lost voice outranks a survivor. `no_resumption` excludes lost occurrences from all later frames. A new booking of the same clip can play again. The model assumes fixed priority and immediate cuts. It does not model fades or virtual playback.

### Guarantee a minimum playback time

A wind loop starts at tick 0. A higher-priority warning arrives at tick 3 and lasts two ticks. A second wind request arrives at tick 4. Keeping every clip requires three voices, but one voice can play the first two ticks of wind and the entire warning.

```lean
import Gamelib.Time.Voices
open Gamelib

def sounds : List (Booking Unit String) := [
  ⟨(),"wind",⟨0,10,by decide⟩⟩,
  ⟨(),"warning",⟨3,5,by decide⟩⟩,
  ⟨(),"wind",⟨4,8,by decide⟩⟩]

def priority (clip : String) := if clip == "warning" then 10 else 1

def need (v : VoicePool.Voice String) :=
  if v.task == "warning" then v.slot.stop - v.slot.start
  else if v.index == 0 then 2 else 0

#guard VoicePool.required () sounds == 3
#guard match VoicePool.minimumFor () sounds need priority with
  | .ok n => n == 1
  | .error _ => false

def bus : VoicePool String := ⟨1,priority⟩
#guard (bus.shortfalls () sounds need).isEmpty
#guard (bus.shortfalls () sounds (fun _ => 1)).map (fun (v,n) => (v.index,n)) == [(2,0)]
```

The minimum counts consecutive ticks from the scheduled start. Zero allows a request to be rejected. All requests still compete for voices until their scheduled end or interruption. A minimum changes the check without changing playback.

`shortfalls` returns the missed occurrences and their actual durations in booking order. `shortfalls_empty_iff` connects an empty report to playback at every required tick. `minimumFor_spec` proves the smallest passing pool size for the supplied priorities. An `.error` identifies a request whose minimum exceeds its entire booking, which no pool size can fix.

The search reuses the start batches while testing sizes below peak demand. If every clip must finish, the answer follows directly from peak demand.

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

## Keep channel changes within budget

A four-second line overlaps two consecutive two-second cues. All three prefer the left channel. Moving the line costs five points. Moving both cues costs six. A final cue starts when the line ends and must stay on the left.

```lean
import Gamelib.Time.Routing
open Gamelib

abbrev Clip := Booking Unit String
def clips : List Clip :=
  [⟨(),"line",⟨0,4,by decide⟩⟩, ⟨(),"early",⟨0,2,by decide⟩⟩,
   ⟨(),"late",⟨2,4,by decide⟩⟩, ⟨(),"final",⟨4,5,by decide⟩⟩]
def channels (_ : Clip) := ["left","right"]
def cost (request : Nat × String) := if request.1 == 0 then 5 else 3
def fixed := [(3,"left")]
def prefs := [(0,"left"),(1,"left"),(2,"left")]

#guard match Booking.routePreferred channels cost clips fixed prefs with
  | .assigned pairs missed total =>
    pairs.map Prod.snd == ["right","left","left","left"] &&
    missed == [(0,"left")] && total == 5
  | _ => false
#guard (Booking.routeWithin channels cost clips fixed prefs 4).isNone
#guard (Booking.routeWithin channels cost clips fixed prefs 5).map Prod.snd == some 5
```

Use zero-based booking indices for both lists. Each missed preference incurs its own cost. A channel outside a booking's eligible list makes a fixed pin impossible. As a preference it always incurs its cost. An out-of-range index in either list gives `.invalidRow` before the feasibility check. For `.impossible`, use `routePinned` with the fixed pins to diagnose the conflict.

`routePreferred_sound` proves that the routing keeps all bookings and fixed pins, reports the exact missed preferences and minimizes their total cost. Use `routeWithin` to start the search with an inclusive budget. It returns `some (pairs, total)` for a minimum-cost routing or `none` for invalid indices, infeasibility or insufficient budget. The theorems `routeWithin_valid` and `routeWithin_iff` cover these guarantees.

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

## Minimize the cost of unmet preferences

Keep green off marker 0. Using green on marker 1 costs eight points and using it on marker 2 costs three. With three distinct colors, the cheapest assignment puts green on marker 2.

```lean
import Gamelib.Verification.Repair
open Gamelib.Assignment

def markers := List.replicate 3 ["red","blue","green"]
def avoidGreen (i : Nat) : Restriction String :=
  ⟨i, fun color => color != "green"⟩
def cost (i : Nat) := if i == 1 then 8 else 3

#guard repair (· != ·) avoidGreen cost markers [0] [1,2] ==
  .assigned ["red","blue","green"] [2] 3
#guard repair (· != ·) avoidGreen cost markers [0,1,2] [] == .impossible
#guard repair (· != ·) avoidGreen cost markers [] [3] == .invalidRow 3
#guard repairWithin (· != ·) avoidGreen cost markers [0] [1,2] 2 == none
#guard repairWithin (· != ·) avoidGreen cost markers [0] [1,2] 3 ==
  some (["red","blue","green"],3)
```

Pass required requests first, then preferences. An invalid row in either list takes precedence over infeasibility. Use `diagnose` on the required requests to investigate an `.impossible` result.

`repair_sound` proves that the assignment satisfies every required request and minimizes the sum of penalties over all such assignments. The result lists unmet preferences in input order. Each occurrence contributes its own cost, including duplicates. A zero-cost preference can still appear on the list.

Use `repairWithin` to set an inclusive cost limit. The theorem `repairWithin_iff` characterizes success by valid indices and the existence of an assignment within budget. The theorem `repairWithin_valid` proves that the returned assignment minimizes cost among all assignments that meet the requirements.

The unbounded search first tries to satisfy every request. If that fails, it splits each affected row into candidates that satisfy the next preference and candidates that violate it. It explores the satisfying group first and skips branches that cannot lower the best cost. Ties favor the first solution found. Repeated preferences still count toward the total, but each complete assignment belongs to only one branch at each split. The search can still take exponential time as the number of rows grows.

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

## Check a character and its mounted assets

The courier carries a brass lantern in the right hand. Its glass must use one of two blue shades. Only the right hand may have an attachment on the courier, and nothing may attach to the glass.

```lean
import Gamelib.Presentation.Assembly
open Gamelib

inductive PartId where
  | courier | lamp | lens
  deriving DecidableEq
inductive Slot where
  | rightHand | leftHand | window
  deriving DecidableEq
inductive Shape where
  | body | lantern | pane
  deriving DecidableEq
inductive Surface where
  | cloth | brass | glass
  deriving DecidableEq

abbrev Look := VisualRule PartId Shape Surface RGB
def blue : RGB := ⟨0,100,220⟩
def ice : RGB := ⟨180,220,255⟩
def amber : RGB := ⟨230,160,50⟩

def courier (tint : RGB) : Assembly PartId Slot (Visual Shape Surface RGB) :=
  [⟨⟨.courier,"",⟨.body,.cloth,blue⟩⟩,[⟨.rightHand,.lamp⟩]⟩,
   ⟨⟨.lamp,"",⟨.lantern,.brass,amber⟩⟩,[⟨.window,.lens⟩]⟩,
   ⟨⟨.lens,"",⟨.pane,.glass,tint⟩⟩,[]⟩]

def outfit : List (MountSpec PartId Slot Look) :=
  [⟨.courier,[],[],some [.rightHand]⟩,
   ⟨.courier,[.rightHand],[.id .lamp,.geometry .lantern,.material .brass,.color amber],none⟩,
   ⟨.courier,[.rightHand,.window],[.material .glass,.palette [blue,ice]],some []⟩]

#guard (courier ice).audit VisualRule.accepts outfit == []
#guard (courier amber).audit VisualRule.accepts outfit ==
  [.atPath .courier [.rightHand,.window] (.rejected .lens (.palette [blue,ice]))]
```

Each `MountSpec` requires the full path to exist even when the rule list is empty. Use `[]` for the root path. The optional slot list restricts immediate children. Use `none` to allow any children and `some []` to require a leaf. Listing a slot permits it. Add a path through that slot to require it.

`Assembly.audit` checks the assembly structure once. If it finds structural errors, it returns those errors and skips path checks. Otherwise it reports the first missing step on each unresolved path, every failed rule and each unexpected child. Shared assets retain the path of each failed request.

`audit_iff` characterizes an empty report. By `audit_resolves`, all rules for a path hold on the same asset. Supply a custom rule type and a function from a rule and an asset to `Bool` for other payloads. These checks cover declared asset data. They do not inspect rendered pixels or infer properties from the intent string.

## Compare mounted assets

Three costume badges must use distinct asset IDs and the same enamel color. The designer can change the color without editing the rule. A shared asset fails the ID check even when the slots differ.

```lean
import Gamelib.Presentation.Assembly
open Gamelib

def badges (last : Nat) : Assembly Nat Nat (Visual Unit Unit RGB) :=
  let enamel : Visual Unit Unit RGB := ⟨(),(),⟨24,60,150⟩⟩
  [⟨⟨0,"costume",enamel⟩,[⟨1,10⟩,⟨2,20⟩,⟨3,last⟩]⟩,
   ⟨⟨10,"left",enamel⟩,[]⟩,⟨⟨20,"right",enamel⟩,[]⟩,⟨⟨30,"center",enamel⟩,[]⟩]

def paths : List (MountPath Nat Nat) := [⟨0,[1]⟩,⟨0,[2]⟩,⟨0,[3]⟩]
def checks : List (MountPair Nat Nat VisualRelation) :=
  MountPair.allPairs [.different .id,.same .color] paths

#guard (badges 30).auditPairs VisualRelation.accepts checks == []
#guard (badges 10).auditPairs VisualRelation.accepts checks ==
  [.rejected ⟨0,[1]⟩ ⟨0,[3]⟩ 10 10 (.different .id)]
```

Use one `MountPair` to compare two paths, even across different roots in the same assembly. Both paths must resolve. Each failed comparison includes both paths, both resolved IDs and the rule. Structural errors take precedence. Use `VisualRelation.same` or `VisualRelation.different` with `.id`, `.geometry`, `.material` or `.color`. For other relations, supply a function that takes a rule and two assets in left-to-right order.

`auditPairs_iff` proves that an empty report requires a valid structure and all comparisons to hold. `MountPair.allPairs` compares each earlier position with each later one, including repeated paths. The theorem `auditPairs_allPairs_iff` connects this check to Lean's `List.Pairwise`. An empty or singleton list generates no pairs. Use `Assembly.audit` to require individual paths regardless of group size.

## Select compatible assets from a catalog

The costume needs three enamel badges with distinct IDs and a shared color. Two blue badges and one red badge can fill any two slots. A third blue badge makes the full costume possible.

```lean
import Gamelib.Presentation.Selection
open Gamelib

abbrev Badge := Asset String (Visual Unit String RGB)
abbrev Rule := VisualRule String Unit String RGB
def blue : RGB := ⟨24,60,150⟩
def red : RGB := ⟨190,30,20⟩
def badge (name : String) (color : RGB) : Badge :=
  ⟨name,"",⟨(),"enamel",color⟩⟩

def stock := [badge "wave" blue,badge "leaf" red,badge "star" blue]
def slots := ["left","right","center"]
def plan (catalog : List Badge) :=
  AssetPlan.ofRules catalog VisualRule.accepts VisualRelation.accepts
    (fun _ => [.material "enamel"] : String → List Rule)
    (fun _ _ => [.different .id,.same .color])

#guard match (plan stock).select slots with
  | .conflict core => core == slots
  | _ => false
#guard (plan stock).viableIds ["left","right"] "left" == some ["wave","star"]
#guard (plan stock).viableIds slots "left" == some []

def available := plan (stock ++ [badge "moon" blue])
#guard match available.select slots with
  | .selected bs => bs.map (fun b => (b.1,b.2.id)) ==
    [("left","wave"),("right","star"),("center","moon")]
  | _ => false

def costume : Badge := ⟨"costume","",⟨(),"cloth",blue⟩⟩
#guard (available.assemble costume slots).any fun parts =>
  parts.issues.isEmpty &&
  (parts.resolve "costume" ["center"]).any (·.id == "moon") &&
  (parts.auditPairs VisualRelation.accepts
    (MountPair.allPairs [.same .color,.different .id]
      (slots.map fun s => ⟨"costume",[s]⟩))).isEmpty
```

Supply a rule list for each slot and a relation list for each ordered pair of distinct slots. The search checks both directions. For a one-way requirement, return an empty list in the other direction. Assets can fill multiple slots unless a rule forbids reuse. The same predicates work with `Assembly.audit` and `Assembly.auditPairs` after mounting. Selection alone does not check the mount hierarchy.

Use `assemble` to attach the selected assets directly to a root. The search excludes candidates with the root ID before choosing a combination. If assembly returns `none`, use `(available.forRoot costume).select slots` for the corresponding diagnostic. Duplicate IDs anywhere in the catalog still cause failure.

`assemble_iff` characterizes success by unique IDs, unique slots and a feasible selection with the root reserved. `assemble_valid` proves that the assembly passes structural checks and each requested path resolves to the complete selected asset. `assemble_exact` rules out extra slots, unused assets and duplicate entries. Several slots can share one leaf. The root comes first, followed by the used assets in catalog order.

For nested instances, use [path-based selection](#assemble-nested-assets). You can also construct the parts and child lists directly. To prove structural validity with `Assembly.issues_eq_nil_of_rank`, show that IDs and sibling slots are unique, every child exists, and a natural number assigned to each ID strictly decreases along each link. Each rank must be at most the number of parts.

`select` checks for duplicate catalog IDs before duplicate slot names. It then tries eligible assets in catalog order. `select_sound` proves that a successful result fills every requested slot in order. A conflict identifies a failing sublist of slots. Every proper sublist of that conflict admits a selection. Other conflicts may remain elsewhere.

Use `candidates` for local eligibility. Use `viableIds` for IDs that occur in at least one complete selection, as proved by `viableIds_iff`. An unknown slot or duplicate identifiers give `none`. A valid slot list with no solution gives `some []`. Each candidate can require a separate search, and the worst case is exponential in the number of slots.

## Identify conflicting asset rules

A costume has two ribbons. The left ribbon must be blue, the right ribbon must be red, and the two ribbons must match. Each pair of requirements works. All three together fail. A fourth request for silk has no bearing on the conflict.

```lean
import Gamelib.Presentation.Selection
open Gamelib

inductive Request where
  | blueLeft | redRight | matchColors | silkLeft
  deriving DecidableEq

abbrev Ribbon := Visual Unit String RGB
def blue : RGB := ⟨24,60,150⟩
def red : RGB := ⟨190,30,20⟩
def ribbons : AssetPlan String String Ribbon where
  catalog := [⟨"sky","",⟨(),"silk",blue⟩⟩,⟨"rose","",⟨(),"silk",red⟩⟩]
  eligible := fun _ _ => true

def rule : Request → AssetPlan.Requirement String String Ribbon
  | .blueLeft => .atSlot "left" (VisualRule.accepts (.color blue))
  | .redRight => .atSlot "right" (VisualRule.accepts (.color red))
  | .matchColors => .between "right" "left" (VisualRelation.accepts (.same .color))
  | .silkLeft => .atSlot "left" (VisualRule.accepts (.material "silk"))

#guard match ribbons.diagnose rule ["left","right"]
    [.blueLeft,.silkLeft,.redRight,.matchColors] with
  | .conflict core => core == [.blueLeft,.redRight,.matchColors]
  | _ => false

#guard (ribbons.constrain rule [.redRight,.matchColors]).viableIds
  ["left","right"] "left" == some ["rose"]

def penalty : Request → Nat
  | .blueLeft => 2
  | .redRight => 7
  | _ => 1

#guard match ribbons.repair rule penalty ["left","right"]
    [.matchColors] [.blueLeft,.redRight,.silkLeft] with
  | some (bs,unmet,total) =>
    bs.map (fun b => b.2.id) == ["rose","rose"] &&
    unmet == [.blueLeft] && total == 2
  | none => false
```

Use `AssetPlan.diagnose` to keep every slot and base condition fixed. It checks duplicate catalog IDs, duplicate slots, then the first request with an unknown slot or a relation from a slot to itself. A valid request list yields a selection, an impossible base plan or a conflict among the requests.

`diagnose_sound` proves that every proper sublist of the reported conflict works. Other conflicts can remain in the full list. Request order can change which conflict appears. The search can try one additional selection per request.

Use `constrain` to pass a revised plan to selection or assembly. It assumes the same slot names you validated with `diagnose`. An absent slot never triggers its predicate.

Use `repair` when some requests can yield. The example requires matching colors. Giving up blue costs 2 and giving up red costs 7, so both slots get the red ribbon. `repair_spec` proves that the selection meets every hard requirement and minimizes the total penalty across all such selections.

The result lists unmet preferences in input order. Repeated preferences count separately, including entries with zero cost. Ties favor satisfying earlier preferences. Invalid slot references, duplicate identifiers or infeasible hard requirements yield `none`. Use `diagnose` to check the hard requirements and `Requirement.valid` to check each preference.

`Preference.minimize` also works with a custom solver. Each search step first tries all remaining preferences together. If that fails, the solver checks each preference against the current requirements. It adds the cost of every impossible preference once per occurrence and branches on the first remaining choice. It skips relaxing that choice when the penalty alone would meet or exceed the cost of keeping it. The worst case takes exponentially many solver calls. To use `minimize_spec`, prove `Preference.SolverSpec` for the supplied solver, base condition and request predicate.

## Assemble nested assets

Two lamps use the same frame asset. The left lamp has a blue lens and the right one has an amber lens. Each instance has its own children because the mounting path identifies the instance.

```lean
import Gamelib.Presentation.Hierarchy
open Gamelib

inductive Slot where
  | left | right | lens
  deriving DecidableEq
open Slot

abbrev Model := Visual String Unit RGB
abbrev Rule := VisualRule String String Unit RGB
def blue : RGB := ⟨0,90,255⟩
def amber : RGB := ⟨255,150,10⟩
def stock : List (Asset String Model) :=
  [⟨"stand","",⟨"base",(),amber⟩⟩,⟨"frame","",⟨"lamp",(),amber⟩⟩,
   ⟨"cool","",⟨"glass",(),blue⟩⟩,⟨"warm","",⟨"glass",(),amber⟩⟩]

def rules : List Slot → List Rule
  | [] => [.id "stand"]
  | [left,lens] => [.geometry "glass",.color blue]
  | [right,lens] => [.geometry "glass",.color amber]
  | _ => [.id "frame"]

def plan := AssetPlan.ofRules stock VisualRule.accepts VisualRelation.accepts rules
  (fun p q => if p == [left] && q == [right] then [.same .id] else [])

def paths := [[],[left],[right],[left,lens],[right,lens]]
#guard match plan.assembleTree paths with
  | .built parts =>
    (plan.auditTree paths parts.reverse).isEmpty &&
    (parts.source [left,lens]).map Asset.id == some "cool" &&
    (parts.source [right,lens]).map Asset.id == some "warm"
  | _ => false
#guard match plan.assembleTree [[],[left,lens]] with
  | .missingPath [left] => true
  | _ => false
```

Include the root `[]` and every intermediate path exactly once. Paths can appear in any order. The search checks for a missing root first, then missing parents in input order, duplicate catalog IDs and duplicate paths. A `.conflict` lists incompatible selection requirements. That sublist can omit parents because it describes a conflict among choices.

`assembleTree_iff` proves that a tree exists exactly when the paths are complete, both sets of identifiers are unique and the selection is feasible. `assembleTree_sound` proves structural validity, preservation of the path list and recovery of every chosen source asset. Use `parts.source path` to retrieve the original ID and payload. In the underlying assembly the instance ID is the full path and the content is the original asset. For example, `Assembly.resolve parts [] [left]` returns the left instance.

## Check a supplied assembly against the plan

Use `auditTree` on a hierarchy supplied by another tool or assembled by hand. In this example the frame and the lens have the right IDs. Changing the recorded lens color without updating the catalog triggers a `.changed` issue.

```lean
import Gamelib.Presentation.Hierarchy
open Gamelib

def frame : Asset String RGB := ⟨"frame","",⟨40,40,40⟩⟩
def lens : Asset String RGB := ⟨"lens","",⟨0,90,255⟩⟩
def plan : AssetPlan String (List String) RGB where
  catalog := [frame,lens]
  eligible path a := a.id == (if path.isEmpty then "frame" else "lens")

def received (color : RGB) : AssetPlan.Hierarchy String String RGB :=
  [⟨⟨["glass"],"",{lens with content := color}⟩,[]⟩,
   ⟨⟨[],"",frame⟩,[⟨"glass",["glass"]⟩]⟩]

#guard plan.auditTree [[],["glass"]] (received lens.content) == []
#guard plan.auditTree [[],["glass"]] (received ⟨255,150,10⟩) ==
  [.changed ["glass"] "lens"]
```

The audit accepts any part order and any selection that satisfies the plan. Structural errors, duplicate identifiers and missing parent declarations take precedence. The remaining checks report extra or unresolved paths, links to the wrong instance, unknown or changed source assets, ineligible choices and incompatible pairs. Each directed relation can fail independently.

The audit requires decidable equality on the payload. It compares the source ID, intent string and payload with the catalog entry. The outer instance's intent string is independent. `auditTree_iff` characterizes an empty report. `assembleTree_audit` proves that every successful automatic assembly passes this audit.

## Rebuild a costume after a rule change

The two sleeve patches used to match. A new rule requires distinct colors. Replacing the left patch costs eight points and replacing the right one costs two. The new assembly keeps the left patch.

```lean
import Gamelib.Presentation.Hierarchy
open Gamelib

def coat : Asset String RGB := ⟨"coat","",⟨40,40,40⟩⟩
def blue : Asset String RGB := ⟨"blue","",⟨0,90,255⟩⟩
def gold : Asset String RGB := ⟨"gold","",⟨255,180,0⟩⟩
def original : AssetPlan String (List String) RGB where
  catalog := [coat,blue,gold]
  eligible path a := if path.isEmpty then a.id == "coat" else a.id != "coat"

def revised := { original with relates := fun p q a b =>
  p.isEmpty || q.isEmpty || a.content != b.content }
def price (p : List String) := if p == ["left"] then 8 else 2
def paths := [[],["left"],["right"]]

#guard match original.assembleTree paths with
  | .built old =>
    match revised.rebuild old price paths with
    | some (parts,changed,total) =>
      changed == [["right"]] && total == 2 &&
      parts.source ["left"] == some blue && parts.source ["right"] == some gold
    | none => false
  | _ => false
```

Pass the old hierarchy, a cost per path and the target path list. `rebuild` returns the new hierarchy, the changed paths in target order and their total cost. A change to a source ID, intent string or payload incurs the full cost of that path. New paths also count. Removed paths incur no cost. Two instances of one asset count separately. Equal costs can yield several optimal results.

`rebuild_valid` proves that the result passes `auditTree` and minimizes total cost across all hierarchies that pass it. By `rebuild_iff`, failure means the old assembly has structural issues or the new plan admits no hierarchy. Check `Assembly.issues old` and `revised.assembleTree paths` to diagnose failures. The old selection can violate the revised rules.

For a flat selection or a custom definition of change, use `plan.prefer keep cost slots`. The predicate `keep slot asset` identifies choices that incur no cost. The theorem `prefer_spec` covers the returned bindings, missed preferences and minimum cost. Both searches can take exponential time.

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

## Synchronize UI, sound and effects

A confirmation triggers a checkmark, a chime and a burst. All three must start within ten ticks. The chime may lead or follow the checkmark by two ticks. The burst must start with the checkmark or up to three ticks later.

```lean
import Gamelib.Presentation.Attribution
open Gamelib

def response (channel : String) : CueRule Unit String String :=
  ⟨⟨100,()⟩,channel,[channel],⟨0,10,by decide⟩,⟨1,1,by decide⟩⟩

def confirmation : CuePlan Unit String String :=
  ⟨⟨[("ui",["ui"]),("audio",["audio"]),("vfx",["vfx"])]⟩,
    [response "ui",response "audio",response "vfx"]⟩

def chimeOffset : CuePlan.Offset := ⟨0,1,⟨-2,2,by decide⟩⟩
def burstOffset : CuePlan.Offset := ⟨0,2,⟨0,3,by decide⟩⟩
def offsets := [chimeOffset,burstOffset]

def recording (chime : Nat) : Timeline Nat (Cue Unit String String) :=
  [⟨chime,(),"audio","audio"⟩,⟨104,(),"ui","ui"⟩,⟨107,(),"vfx","vfx"⟩]

#guard confirmation.accepts 110 (recording 101)
#guard confirmation.synchronize 110 (recording 101) offsets == .impossible
#guard confirmation.explainSync 110 (recording 101) offsets == .conflict [0]
#guard confirmation.minimumSlack 110 (recording 101) offsets == some 1
#guard confirmation.synchronize 110 (recording 101) (offsets.map (CuePlan.Offset.widen 1)) ==
  .assigned [1,0,2]
#guard confirmation.explainSync 110 ((recording 102).drop 1) offsets == .shortage [1]
#guard confirmation.synchronize 110 (recording 102) offsets == .assigned [1,0,2]

def budgets : List CuePlan.OffsetBudget :=
  [{offset := chimeOffset, early := 1, late := 1},
   {offset := burstOffset, late := 2}]

#guard confirmation.minimumSlackWithin 110 (recording 101) budgets == some 1
#guard confirmation.synchronize 110 (recording 101) (budgets.map (CuePlan.OffsetBudget.apply 1)) ==
  .assigned [1,0,2]
#guard confirmation.minimumSlackWithin 110 (recording 100) budgets == none
```

Each offset names two distinct zero-based rule indices. The inclusive interval bounds the target time minus the source time. Tick 101 passes the chime's own window but precedes the checkmark by three ticks. Moving it to 102 meets the lower bound.

The check applies to every pair of occurrences assigned to the two rules. If either has no assigned occurrences, the offset adds no restriction. Set a positive minimum count to require a response. For repeated triggers that need separate timing, give each occurrence its own rule.

`synchronize` reports recording issues first, then the first invalid offset index. It tries the ordinary capacity assignment and searches alternatives when needed. The search can take exponential time. `synchronize_sound` proves that assigned owners satisfy the matching and timing checks. `synchronize_spec` rules out every assignment for `.impossible`.

Use `explainSync` to investigate an impossible assignment. In the example, `.conflict [0]` identifies the first timing constraint. Removing the chime from the recording instead gives `.shortage [1]`, which points to the audio rule.

| Result | Meaning |
|---|---|
| `.shortage rules` or `.overload rules` | These rule counts already fail without timing constraints. |
| `.unassignable` | No assignment meets the base checks. The solver did not supply a shortage or overload certificate. |
| `.conflict indices` | The offsets at these zero-based positions conflict even with all other offsets removed. |

`explainSync` preserves successful assignments, recording issues and invalid offset reports. For a timing conflict, `explainSync_spec` proves that every proper sublist of the reported offsets admits an assignment with the original counts. Other conflicts can remain outside that list. Isolating a conflict can take one additional search per offset.

Use `minimumSlack` to measure how far a recording falls outside the timing specification. It returns the least number of ticks to subtract from every lower offset bound and add to every upper bound. In this example one tick widens the chime interval from [−2, 2] to [−3, 3] and the burst interval from [0, 3] to [−1, 4]. This permits the burst to precede the checkmark. Review the widened intervals before adopting them.

`some 0` means the original offsets work. `none` means recording or offset validation failed, or no assignment meets the original counts and individual response windows. `minimumSlack_spec` proves that an assignment exists exactly at or above the returned allowance. The search uses `Threshold.find?` to test a logarithmic number of allowances. Each test can require a new assignment search.

Use `minimumSlackWithin` to protect the order of the effects. Each `OffsetBudget` sets separate limits on how much earlier or later the target may start. Omitted limits default to zero. Here the burst can start up to two ticks later than originally allowed, and its earliest start stays at the checkmark.

At allowance 1, `OffsetBudget.apply` gives the chime [−3, 3] and the burst [0, 4]. A chime at tick 100 would require two extra ticks of lead, exceeding its budget. `minimumSlackWithin_spec` characterizes every feasible allowance. `minimumSlackWithin_le` proves that no permitted adjustment has a smaller maximum endpoint change. Several endpoints may change even if moving just one would suffice.

For other pair constraints use `Matching.solvePairs`. Its predicate takes two `(owner, itemIndex)` pairs in input order. `none` means no owner list passes `acceptsPairs`, which also requires valid bin indices.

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

## Fit translated dialogue into a text box

Use `Localizer.substitute` to validate the translation and fill its slots before choosing line breaks. Give `LineWrap.fit` an ordered list of tokens, a test for one complete line and a maximum line count. Each token stays intact.

This example uses single spaces between words and counts code points. The substituted name fits on the first line. A longer name may need its own line.

```lean
import Gamelib.Presentation.Localization
import Gamelib.Presentation.Wrapping
open Gamelib

def prompts : Localization String Nat Unit where
  locales := ["en"]
  keys := [0]
  parameters := fun _ => [()]
  entries := [(("en", 0), [.literal "Welcome ", .slot (), .literal " to camp"])]

def fits (words : List String) := decide ((String.intercalate " " words).length ≤ 12)

#guard match prompts.prepare.substitute "en" 0 (fun _ => some "Mira") with
  | .error _ => false
  | .ok text =>
    (LineWrap.fit fits (text.splitOn " ") 2).toOption ==
      some [["Welcome", "Mira"], ["to", "camp"]]

#guard match LineWrap.fit fits ["Welcome", "Alexandra", "to", "camp"] 2 with
  | .error (.overflow 3 2) => true
  | _ => false
```

Choose token boundaries for the language and content. For example, keep an icon together with its caption or reject a candidate line that starts with closing punctuation. Supply a font measurement function if the box uses pixel widths. The library does not infer word boundaries or glyph widths.

`LineWrap.wrap` minimizes the line count and prefers longer first lines on ties. It considers every possible contiguous line, including cases where a short line fails but a longer one passes. It tests at most one candidate per contiguous interval. The cost of measuring each candidate depends on the supplied test. Use separate calls for paragraphs with mandatory breaks.

`wrap_sound` proves that every line passes, concatenation restores the input tokens and no valid layout uses fewer lines. `wrap_none_iff` explains `.noLayout` when no partition works. `.overflow needed limit` reports the minimum required count when a layout exists but the box is too short. `fit_iff` proves that fitting succeeds exactly when a valid layout meets the limit. Empty input needs zero lines.

## Size one dialogue box for several translations

Use `LineWrap.Box.minimumWidth` when the line count is fixed and the width is still open. Use `LineWrap.sharedWidth` to size a box for several samples. Each sample can use its own line limit, break rules and measurement function.

In this example, the English label needs four code points per line. The French label needs nine because the second line contains both “la” and “partie”.

```lean
import Gamelib.Presentation.Wrapping
open Gamelib.LineWrap

def label (locale : String) : Box String where
  tokens := if locale == "fr" then ["Charger", "la", "partie"] else ["Load", "game"]
  limit := 2
  measure := fun words => (String.intercalate " " words).length

#guard (label "en").minimumWidth.toOption == some 4
#guard sharedWidth label ["en", "fr"] == .sized "fr" 9
#guard ((label "fr").layout 9).toOption == some [["Charger"], ["la", "partie"]]
#guard ((label "fr").layout 8).toOption == none
```

`Box.allowed` defaults to accepting any line. Use it to restrict breaks independently of width. For example, reject a line beginning with closing punctuation. `Box.measure` receives the complete candidate line, so it can account for kerning or spacing. The search first finds a layout without a width limit. Its widest line supplies an upper bound for binary search. The measured width of a longer string can be smaller than that of a shorter one.

- `.sized sample width` names the first sample requiring that width. `sharedWidth_iff` proves that all supplied samples fit exactly at widths greater than or equal to the result.
- `.blocked sample issue` identifies the first sample that cannot fit at any width. Check its break rules for `.noLayout` or its line limit for `.overflow`.
- `.empty` means there were no samples. A sample with no tokens needs zero lines and zero width.

For variable text, include the substitutions you want to cover in the sample IDs. The bound applies only to those samples and their supplied metrics.
