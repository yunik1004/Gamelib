# Modeling game systems

[Module guide](Modules.md) · [Verification guide](Verification.md) · [Interacting systems](Systems.md)

Run each example in its own file with `lake env lean Check.lean`.

[Model rules and check assumptions](#model-rules-and-check-assumptions) · [Movement and collision](#movement-and-collision) · [Sessions and interaction](#sessions-and-interaction) · [Placement and constraints](#placement-and-constraints) · [Related guides](#related-guides)

## Model rules and check assumptions

### Give content a checked type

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

### Measure success over repeated attempts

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

### Choose an action for a finite horizon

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

### Simplify a proof

```lean
import Gamelib.Tactic
open Gamelib

example (f : Motion.Frame) (p : Motion.Point) (rule : Check Motion.Point) :
    (rule.validate (f.localPoint (f.world p))).isSome = rule.test p := by
  simp only [game_simps]
```

Use `decide` for closed, decidable goals. The [simp set](../Gamelib/Tactic.lean) also includes inventory capacity, template edits, rate composition, solvency, growth and reconnection.

### Check what a composition guarantees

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

## Movement and collision

### Test a doorway with different footprints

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

### Wait for a timed door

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

Use `PhasePlan.route` to find a shortest path to the target in any phase. The search distinguishes visits to the same tile in different phases. `route_sound` uses the same [result guarantees](Planning.md#find-a-reachable-goal) as `System.findRoute`. With `periodic`, `periodic_arrival` proves the final phase equals the starting phase plus the path length modulo the period.

For a pressure plate, supply a custom `PhasePlan.update` that records whether the actor stepped on the plate. It receives the prior phase, departure point, move and arrival point. Use `turn_on_path` to recover the clearance checks and phase change for any step of a successful path.

### Route past moving obstacles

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

### Check a moving body

`Motion.Frame` uses integer positions and quarter turns. `Body.sweep` returns rational bounds for positive-area overlap during a linear step from time 0 to 1. The boxes keep their axis alignment. Touching alone gives no hit. For rational times strictly between 0 and 1, `Body.sweep_interior` proves that a time falls strictly inside the returned interval exactly when the boxes overlap. `Body.sweep_iff` proves that the check returns an interval exactly when such a time exists.

Build a `SpatialIndex` with a positive cell width. A query returns each overlapping identifier once. Use `region` to explore translations against static obstacles. It rejects empty or obstructed starting boxes and checks the full path of each move. Supply boundary obstacles to enclose a map.

### Resolve contact and bound damping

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

## Sessions and interaction

### Recover a session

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

### Pause gameplay while a menu fade continues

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

### Give each press to one prompt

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

### Find an exposed input area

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

### Find a region that triggers one action

A widget can route taps to different actions by position. This control uses the first 20 columns for the previous page and the remaining 40 for the next page.

```lean
import Gamelib.Interaction.Access
open Gamelib

def pager : Panel Nat Unit Unit String := ⟨⟨0,0,60,32⟩,[
  {id := 1, frame := ⟨0,0,60,32⟩, handle := fun _ pt =>
    some (if pt.1 < 20 then "previous" else "next")}]⟩

#guard (pager.exposed () 1 (32,32)).isSome
#guard (pager.actionArea () 1 () "previous" (32,32)).isNone
#guard pager.actionArea () 1 () "next" (32,32) == some ⟨20,0,32,32⟩
```

`Panel.actionArea` takes the state, widget ID, control, expected action and requested size. It checks every integer point in the returned rectangle. A different widget that sends the same action still blocks the named widget. Invalid panels, missing or inactive widgets and zero dimensions yield `none`.

`Panel.actionArea_spec` proves that every point reaches the named widget and resolves to the expected action through the panel binding. On failure it rules out every rectangle meeting those conditions in the active widget frame. The check ends at input dispatch. Use [`Panel.checkAction`](Controls.md#find-a-button-that-stops-working) to check whether game rules accept the action and produce the expected change.

For other point tests, use `Rect.findPatch`. It tries top edges in increasing y order and picks the leftmost passing run of columns. It checks each column at most once per top edge and can revisit points in overlapping bands. For rectangular blockers alone, `Rect.findSpace` avoids scanning individual coordinates.

### Find the first failing pixel

A banner covers part of the playfield. Report the first covered pixel and its horizontal offset within the banner. The playfield clips the left edge of the banner.

```lean
import Gamelib.Space.Clearance
open Gamelib

def view : Rect := ⟨100,20,800,600⟩
def banner : Rect := ⟨80,50,160,40⟩
def check (p : Point2) : Option Nat :=
  if banner.contains p then some (p.1 - banner.x) else none

#guard view.firstRegionIssue [banner] check == some ((100,50),20)

example : Rect.RegionTest [banner] (fun p => (check p).isNone) := by
  intro p q same
  cases h : banner.contains q <;> simp [check,same banner (by simp),h]
```

`Rect.firstRegionIssue` checks the top-left point of each cell formed by the listed boundaries. `firstRegionIssue_spec` guarantees the first failure in increasing y order, then increasing x within a row. A result of `none` means every point passes, including the case of an empty view.

The guarantee requires `RegionTest`. Points with the same membership in the listed rectangles must agree on whether they fail. The reported offset can vary within a failing cell. Include any additional boundaries that change the pass condition. For [pointer targets](Controls.md#reproduce-a-blocked-button-at-a-fixed-position), `RegionPanel.diagnose_stable` supplies the proof for `inputRegions`.

## Placement and constraints

### Cover a board with multi-cell pieces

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

### Check whether a design choice is forced

Two clothing slots accept several asset IDs. In this example each ID's first digit identifies its color family. The slots must use different families. The helmet can use two files, but each valid outfit has the same color scheme.

```lean
import Gamelib.Verification.Assignment.Constraints
import Gamelib.Verification.Assignment.Optimization
open Gamelib

def family (asset : Nat) := asset / 10
def compatible (a b : Nat) := family a != family b
def slots := [[11,12,21],[22]]

#guard Assignment.support compatible id slots 0 == [11,12]
#guard Assignment.solveAt compatible slots 0 (· == 21) == none
#guard Assignment.classifyBy compatible id slots == .multiple [11,22] [12,22]
#guard Assignment.classifyBy compatible family slots == .unique [11,22]

def price (asset : Nat) := if asset == 12 then 3 else 1
#guard Assignment.classifyMinimumBy compatible id slots [] [] (.additive price) ==
  .unique [11,22]
#guard Assignment.classifyMinimumBy compatible id slots [] [] (.additive family) ==
  .multiple [11,22] [12,22]

#guard Assignment.optimalSupport compatible id slots [] [] (.additive family) ==
  some (3,[[11,12],[22]])
```

`classifyBy` compares the list of keys in row order. With `id`, every distinct file ID counts. With `family`, the two helmets count as the same choice. `classifyBy_sound` proves that a unique result fixes every key across all valid assignments. An empty problem has one solution, the empty list.

`support` checks each distinct key in the requested row and returns those that work in at least one complete assignment. It returns an empty list for a missing row. For a single condition, use `solveAt` to search once.

Use `classifyMinimumBy` to compare only the least expensive assignments. With `price`, file 11 costs less than file 12, so the minimum fixes both IDs. Charging by family gives two optimal assignments with different file IDs. The search first finds a minimum, then tries to change one key at a time under that cost cap. Other rows can change too. It stops at the first alternative and may run one extra search per row.

`classifyMinimumBy_sound` proves that both witnesses have minimum cost and different key sequences, or that every minimum has the same keys as the unique result. `classifyMinimumBy_impossible_iff` rules out every feasible assignment when the result is `.impossible`.

Use `optimalSupport` to identify every fixed row, even when several assignments tie. Here the first row can use file 11 or 12 and the second must use file 22. The search computes the minimum once. For each row it keeps the first solution’s key and checks the remaining distinct keys under that cost cap. `optimalSupport_spec` proves that each listed key occurs in a minimum-cost solution and no such key is missing. A feasible empty assignment returns its score and an empty list. Infeasible inputs give `none`.

### Explain the cost of combined requests

Two rows offer variants priced in ticks. Pinning both rows to their slower variants raises the total from two ticks to five. A third request repeats the first one.

```lean
import Gamelib.Verification.Assignment.Impact
open Gamelib

def pin (p : Nat × Nat) := Assignment.Restriction.pin id p.1 p.2
def check := Assignment.requestCost (fun _ _ => true) pin [] [] (.additive id)
  [[1,2],[1,3]]

#guard check [(0,2),(1,3),(0,2)] == some (.priced 2 [2,3] 5 [(1,3),(0,2)])
#guard check [(0,1),(0,2)] == some (.conflict [(0,1),(0,2)])
#guard check [(2,1)] == none
```

- `.priced baseline choices total core` gives the minimum before the requests, one selection satisfying them and the new minimum. The core alone forces the full new minimum. Every proper sublist admits a cheaper selection. An unchanged price gives an empty core.
- `.conflict core` means the original problem has a solution but the requests prevent one. Removing any request from the core makes that smaller set feasible.
- `.impossible` means the original problem already has no solution.
- `none` indicates an invalid row index.

Counts, hard limits and the final predicate stay fixed. The solver computes the minimum before and after applying the requests. An empty request list reuses the original result. To isolate a cause, the solver can run one extra search per request. For a conflict, each search stops at the first feasible selection. For a price increase to `n`, it stops at the first selection costing at most `n - 1`. The core is minimal under deletion. A shorter explanation may exist elsewhere in the input.

For a custom optimizer that accepts a list of limits and an objective, use `Assignment.compareWithin`. It uses the same feasibility checks as `requestCost`. If the optimizer only returns a minimum for each request list, use `Assignment.compareCosts`. The theorem `compareWithin_eq` proves that both produce the same selections, prices and cores when the optimizer finds exact minima and the cost cap admits exactly the selections within its bound.

### Isolate conflicting design requests

Three player markers must use distinct colors. Each marker can use red, blue or green. A designer asks to reserve green for the environment. Any two markers can avoid green. All three cannot.

```lean
import Gamelib.Verification.Assignment.Constraints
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

### Minimize the cost of unmet preferences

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

## Related guides

### [Checking interacting systems](Systems.md)

- <a name="check-a-complete-feedback-recording"></a>[Check a complete feedback recording](Systems.md#check-a-complete-feedback-recording)
- <a name="assign-each-cue-to-one-trigger"></a>[Assign each cue to one trigger](Systems.md#assign-each-cue-to-one-trigger)
- <a name="synchronize-ui-sound-and-effects"></a>[Synchronize UI, sound and effects](Systems.md#synchronize-ui-sound-and-effects)

### [Planning routes and AI behavior](Planning.md)

- <a name="find-a-reachable-goal"></a>[Find a reachable goal](Planning.md#find-a-reachable-goal)
- <a name="find-the-cheapest-action-sequence"></a>[Find the cheapest action sequence](Planning.md#find-the-cheapest-action-sequence)
- <a name="minimize-energy-under-a-deadline"></a>[Minimize energy under a deadline](Planning.md#minimize-energy-under-a-deadline)
- <a name="compare-time-and-energy-across-deadlines"></a>[Compare time and energy across deadlines](Planning.md#compare-time-and-energy-across-deadlines)
- <a name="resume-or-interrupt-a-running-behavior"></a>[Resume or interrupt a running behavior](Planning.md#resume-or-interrupt-a-running-behavior)
- <a name="detect-a-routine-that-keeps-running"></a>[Detect a routine that keeps running](Planning.md#detect-a-routine-that-keeps-running)
- <a name="query-a-distant-tick"></a>[Query a distant tick](Planning.md#query-a-distant-tick)
- <a name="find-the-maximum-reachable-value"></a>[Find the maximum reachable value](Planning.md#find-the-maximum-reachable-value)
- <a name="check-for-an-escape-from-every-reachable-state"></a>[Check for an escape from every reachable state](Planning.md#check-for-an-escape-from-every-reachable-state)
- <a name="find-the-longest-return-to-a-goal"></a>[Find the longest return to a goal](Planning.md#find-the-longest-return-to-a-goal)

### [Economy and production](Economy.md)

- <a name="sum-production-and-consumption-over-many-cycles"></a>[Sum production and consumption over many cycles](Economy.md#sum-production-and-consumption-over-many-cycles)
- <a name="size-a-reserve-for-repeated-production"></a>[Size a reserve for repeated production](Economy.md#size-a-reserve-for-repeated-production)
- <a name="find-the-first-inventory-shortage"></a>[Find the first inventory shortage](Economy.md#find-the-first-inventory-shortage)

### [Character assets and assembly](Assets.md)

- <a name="require-exactly-one-matching-accessory"></a>[Require exactly one matching accessory](Assets.md#require-exactly-one-matching-accessory)
- <a name="check-a-character-and-its-mounted-assets"></a>[Check a character and its mounted assets](Assets.md#check-a-character-and-its-mounted-assets)
- <a name="compare-mounted-assets"></a>[Compare mounted assets](Assets.md#compare-mounted-assets)
- <a name="select-compatible-assets-from-a-catalog"></a>[Select compatible assets from a catalog](Assets.md#select-compatible-assets-from-a-catalog)
- <a name="identify-conflicting-asset-rules"></a>[Identify conflicting asset rules](Assets.md#identify-conflicting-asset-rules)
- <a name="assemble-nested-assets"></a>[Assemble nested assets](Assets.md#assemble-nested-assets)
- <a name="check-a-supplied-assembly-against-the-plan"></a>[Check a supplied assembly against the plan](Assets.md#check-a-supplied-assembly-against-the-plan)
- <a name="rebuild-a-costume-after-a-rule-change"></a>[Rebuild a costume after a rule change](Assets.md#rebuild-a-costume-after-a-rule-change)

### [Audio and channel scheduling](Audio.md)

- <a name="limit-overlapping-sounds-and-effects"></a>[Limit overlapping sounds and effects](Audio.md#limit-overlapping-sounds-and-effects)
- <a name="simulate-voice-stealing-on-an-audio-bus"></a>[Simulate voice stealing on an audio bus](Audio.md#simulate-voice-stealing-on-an-audio-bus)
- <a name="guarantee-a-minimum-playback-time"></a>[Guarantee a minimum playback time](Audio.md#guarantee-a-minimum-playback-time)
- <a name="choose-effects-under-a-shared-budget"></a>[Choose effects under a shared budget](Audio.md#choose-effects-under-a-shared-budget)
- <a name="schedule-uninterrupted-clips-on-one-channel"></a>[Schedule uninterrupted clips on one channel](Audio.md#schedule-uninterrupted-clips-on-one-channel)
- <a name="play-every-clip-with-the-fewest-channels"></a>[Play every clip with the fewest channels](Audio.md#play-every-clip-with-the-fewest-channels)
- <a name="route-clips-to-eligible-channels"></a>[Route clips to eligible channels](Audio.md#route-clips-to-eligible-channels)
- <a name="keep-channel-changes-within-budget"></a>[Keep channel changes within budget](Audio.md#keep-channel-changes-within-budget)

### [Localization and captions](Text.md)

- <a name="check-translations-and-display-budgets"></a>[Check translations and display budgets](Text.md#check-translations-and-display-budgets)
- <a name="fit-translated-dialogue-into-a-text-box"></a>[Fit translated dialogue into a text box](Text.md#fit-translated-dialogue-into-a-text-box)
- <a name="size-one-dialogue-box-for-several-translations"></a>[Size one dialogue box for several translations](Text.md#size-one-dialogue-box-for-several-translations)
- <a name="check-captions-against-audible-playback"></a>[Check captions against audible playback](Text.md#check-captions-against-audible-playback)
- <a name="size-a-panel-for-overlapping-captions"></a>[Size a panel for overlapping captions](Text.md#size-a-panel-for-overlapping-captions)
- <a name="share-a-caption-panel-across-locales"></a>[Share a caption panel across locales](Text.md#share-a-caption-panel-across-locales)
