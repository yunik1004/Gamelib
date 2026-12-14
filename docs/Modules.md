# Module guide

[README](../README.md) · [Verification guide](Verification.md) · [Public imports](../Gamelib.lean)

To derive an import from a file path, drop `.lean` and replace each `/` with `.`. For `Gamelib/Time/Schedule.lean`, write `import Gamelib.Time.Schedule`. Add `open Gamelib` to refer to `Gamelib.Window` as `Window`.

## Choose an API by task

| Task | API |
|---|---|
| Check requirements on an object | `Requirement`, `Specification.Valid` |
| Check properties of related objects | `Graph`, `Rule.needs`, `violations` |
| Find inputs that match multiple rows | `Decision.labels`, `Decision.audit` |
| Find the first failure in an input trace | `System.monitor`, `Failure` |
| Prove that every reachable state has a path to a goal | `Progress.faults`, `Progress.safe` |
| Prove that at least one trace exists and each trace meets its obligations | `Rulebook.Valid` |

## Module index

| Area | Module | Features |
|---|---|---|
| Core | [Foundation](../Gamelib/Core/Foundation.lean) | Distinct `Key` and `Quantity` types, properties, requirements and executable checks |
| Core | [Structure](../Gamelib/Core/Structure.lean) | Composition of entities, components and relations |
| Core | [Resources](../Gamelib/Core/Resources.lean) | Resource spending, balance conservation and distributions with integer weights |
| Core | [Scale](../Gamelib/Core/Scale.lean) | Rates with units, rounding, clamping, expected values and probabilities |
| Core | [History](../Gamelib/Core/History.lean) | First-value retention, recovery candidates, sequence numbers, threshold crossings and percentiles |
| Logic | [Basic](../Gamelib/Logic/Basic.lean) | Property and relation rules for registered nodes, with violation reports |
| Logic | [Specification](../Gamelib/Logic/Specification.lean) | Static requirements, reachability goals, invariants and obligations per trace |
| Logic | [Decision](../Gamelib/Logic/Decision.lean) | Ordered decision tables with checks for gaps, overlaps and unused rows |
| Logic | [Ranking](../Gamelib/Logic/Ranking.lean) | Comparators with ordered tie breakers |
| Logic | [Contract](../Gamelib/Logic/Contract.lean) | Checks on states before and after a transition, event checks and first-failure reports |
| Space | [Basic](../Gamelib/Space/Basic.lean) | Rectangles, grids, region selection and alignment |
| Space | [Space3](../Gamelib/Space/Space3.lean) | 3D boxes, intersections, contact, penetration and attachment points |
| Space | [Navigation](../Gamelib/Space/Navigation.lean) | Depth-limited pathfinding, stimuli, memory, unlock conditions and transition tables |
| Time | [Spacetime](../Gamelib/Time/Spacetime.lean) | Closed time intervals, timestamped events and coordinate transforms |
| Time | [Schedule](../Gamelib/Time/Schedule.lean) | Half-open windows, periods, scheduling conflicts and continuous durations |
| Physics | [Motion](../Gamelib/Physics/Motion.lean) | Box overlap on integer coordinates and axis-aligned movement between waypoints |
| Interaction | [Basic](../Gamelib/Interaction/Basic.lean) | Input mappings, responses and timing checks |
| Interaction | [Interface](../Gamelib/Interaction/Interface.lean) | Widget visibility, focus, overlapping hit areas and minimum sizes |
| Presentation | [Representation](../Gamelib/Presentation/Representation.lean) | Assets, colors, visuals, audio, animation, cameras and layout |
| Presentation | [Assembly](../Gamelib/Presentation/Assembly.lean) | Part paths, mounting slots and checks for duplicate IDs, missing parts and cycles |
| Presentation | [Sequence](../Gamelib/Presentation/Sequence.lean) | Expansion and ordering of cues with relative timing |
| Simulation | [Dynamics](../Gamelib/Simulation/Dynamics.lean) | State transitions, events, input replay and reachability |
| Simulation | [Workflow](../Gamelib/Simulation/Workflow.lean) | Route selection and atomic batches of effects |
| Simulation | [Exchange](../Gamelib/Simulation/Exchange.lean) | Transactions that combine repeated costs and check each participant's submission |
| Verification | [Progress](../Gamelib/Verification/Progress.lean) | Proofs of finite paths from reachable states to a goal |
| Verification | [Allocation](../Gamelib/Verification/Allocation.lean) | Enumeration of conflict-free assignments and backward rank calculation from a goal |
| Verification | [Inspection](../Gamelib/Verification/Inspection.lean) | Checks on image and mesh measurements |
| Verification | [Rig](../Gamelib/Verification/Rig.lean) | Skeleton, skin, animation clip and keyframe checks |

## API behavior and limits

### Units and identifiers

Use type parameters on `Key`, `Quantity` and `Rate` to distinguish values with different meanings. You can use unit types without defining `DecidableEq` or `Repr` for them. For the numeric type in `Quantity`, supply the instances your operations require.

```lean
import Gamelib.Core.Scale
open Gamelib

inductive Meter
inductive Second

def speed : Rate Meter Second := ⟨3/2⟩
def elapsed : Quantity Second Rat := ⟨3⟩
def distance : Quantity Meter Rat := speed.apply elapsed

#guard distance == ⟨9/2⟩
```

### Time, space and input

For consecutive turns, use adjacent windows such as `[0, 10)` and `[10, 20)`. At tick 10, only the second turn is active. Use `Interval` when both endpoints should count.

| API | Boundary behavior |
|---|---|
| `Interval.contains` | Includes both endpoints. |
| `Window.active` | Includes the start and excludes the end. |
| `Rect.contains` | Includes the left and top edges and excludes the right and bottom edges. |
| `Motion.overlaps` | Requires positive overlap area. Edge contact and boxes with zero half-width or half-height do not count. |
| `Walker.step` (`Gamelib.Motion`) | Keeps the previous direction if the position stays the same. Drops waypoints the walker has reached. |
| `Box3.touches` / `Box3.penetrates` | Surface contact suffices for `touches`. For `penetrates`, the boxes must overlap by a positive length on all three axes. |
| `Panel.binding` | A disabled widget blocks input to the widgets below it when it is the topmost visible widget at the input position. |

### Search and transitions

- `Network.distance` includes paths whose length equals the limit. A result of `none` rules out paths within that limit. For multiple destinations, `Network.unreachable` runs one breadth-first search and returns the destinations it missed in input order, including duplicates.
- `Transitions.network` includes every declared edge. If several rows match the same state and action, `Transitions.step` executes the first. Check `deterministic` before using graph reachability to infer which transitions can run.
- If any operation in `Effect.batch` fails, the batch discards all changes and events. If the selected route's effect fails, `Workflow.dispatch` stops without trying the next route.

### Asset checks

Read asset files in your project and pass measurements to `Inspection`. The results apply only to the values you supply.

- `Assembly.issues` reports the first cycle it finds. For `1 → 2 → 3 → 2`, the cycle is `[2, 3, 2]`.
- `ImageFacts.consistent` checks that the visible region fits inside the image and that the visible pixel count fits the region. The dominant color count must be at most the opaque pixel count, which must be at most the visible pixel count. `transparentMargin` and `color` reject inconsistent measurements. `dimensions` compares width and height alone.
- `RigFacts.skin` rejects invalid weights, empty skeletons, duplicate names, missing parents and cycles. You can list parents and children in either order.
- `RigFacts.motion` compares key times across tracks that change. Each list must contain at least two times in nondecreasing order. The final time must fall within the clip duration. Rounding to milliseconds can give two keys the same time.
