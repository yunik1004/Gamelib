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
#guard !(meter.explore [1,2] 2).complete
#guard (meter.explore [1,2] 3).complete
```

Use `plan` for an exact state or `routeTo` for a predicate. Breadth-first search minimizes action count and breaks ties in input order. Include all relevant history in the state. Equal states must hash equally. Use `counterexample` for checks that distinguish event histories. The order of `Reachability.violations` depends on hash table traversal.

A complete search has no unseen successors under the supplied actions. An incomplete search still includes all states within the depth limit. A missing plan then rules out only routes within that limit.

Behavior trees restart at the root each tick. A sequence stops on failure or a running action. A selector stops on success or a running action. Utility scores skip disabled choices and favor the first maximum. Check `shadowed` and `invalidActions` over the states you want to cover.

## Check a moving body

`Motion.Frame` uses integer positions and quarter turns. `Body.sweep` returns rational bounds for positive-area overlap during a linear step from time 0 to 1. The boxes keep their axis alignment. Touching alone gives no hit.

Build a `SpatialIndex` with a positive cell width. A query returns each overlapping identifier once. Use `region` to explore translations against static obstacles. It rejects empty or obstructed starting boxes and checks the full path of each move. Supply boundary obstacles to enclose a map.

## Recover a session

Pass each authenticated identity alongside its submission. `Session.orders` checks the sender, turn, roster and permissions against the same starting state. The resolver receives one choice per player in roster order. `advance_eq` proves that equal validated orders give equal results from the same snapshot.

For reconnection, supply a trusted checkpoint, the authoritative current snapshot and all intervening rounds. Recovery requires roster membership and exact replay agreement on both turn and state. The caller handles transport, authentication and storage.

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

```lean
import Gamelib.Time.Capacity
open Gamelib

def bus : Capacity Nat := { limit := 2 }
def sounds : List (Booking Unit Nat) :=
  [⟨(),8,⟨0,5,by decide⟩⟩,⟨(),4,⟨3,10,by decide⟩⟩,⟨(),3,⟨4,5,by decide⟩⟩]
#guard bus.overloads () sounds == [4]
#guard bus.select (Capacity.activeAt () sounds 4) [ascending id] == [3,4]
```

The owner identifies the resource pool. Each task costs one unit unless you supply a cost function. Windows include their start and exclude their stop. `overloads` returns each distinct boundary where the load exceeds the limit, in time order. It may include several boundaries in one continuous overload. `overloads_iff` proves that an empty result covers all ticks.

Use `select` at each scheduling decision. Equal ranks retain input order. Tasks that exceed the remaining budget leave room for later tasks. The caller decides whether a skipped effect can resume. Use `Timeline.debounce` before booking if repeated triggers should merge.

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
