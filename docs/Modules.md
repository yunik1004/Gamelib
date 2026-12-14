# Module guide

[README](../README.md) · [Verification guide](Verification.md) · [Public imports](../Gamelib.lean) · [Modeling guide](Modeling.md) · [Finite models](Finite.md)

To derive an import from a file path, drop `.lean` and replace each `/` with `.`. For `Gamelib/Time/Schedule.lean`, write `import Gamelib.Time.Schedule`. Add `open Gamelib` to refer to `Gamelib.Window` as `Window`.

## Choose an API by task

| Task | API |
|---|---|
| Find an infinite run violating an LTL formula | `Model.countertrace` |
| Distinguish an unreachable goal from a run that postpones it forever | `Model.softlock`, `Model.avoiding` |
| Minimize asset replacements after a rule change | [`AssetPlan.prefer`, `AssetPlan.rebuild`](Modeling.md#rebuild-a-costume-after-a-rule-change) |
| Check supplied paths, links and source data against a catalog | [`AssetPlan.auditTree`](Modeling.md#check-a-supplied-assembly-against-the-plan) |
| Mount nested assets with independent children | [`AssetPlan.assembleTree`](Modeling.md#assemble-nested-assets) |
| Select compatible assets and isolate conflicting slots | [`AssetPlan.select`, `AssetPlan.viableIds`, `AssetPlan.assemble`](Modeling.md#select-compatible-assets-from-a-catalog) |
| Isolate conflicting asset requirements | [`AssetPlan.diagnose`, `AssetPlan.constrain`](Modeling.md#identify-conflicting-asset-rules) |
| Minimize the cost of unmet asset rules | [`AssetPlan.repair`, `Preference.minimize`](Modeling.md#identify-conflicting-asset-rules) |
| Compare IDs and visual properties across mounted parts | [`Assembly.auditPairs`, `MountPair.allPairs`](Modeling.md#compare-mounted-assets) |
| Check mounted assets, palettes and allowed slots | [`Assembly.audit`, `VisualRule`](Modeling.md#check-a-character-and-its-mounted-assets) |
| Assign one recorded output to one trigger | [`CuePlan.assign`](Modeling.md#assign-each-cue-to-one-trigger) |
| Synchronize UI, sound and effects | [`CuePlan.synchronize`, `CuePlan.minimumSlack`, `CuePlan.explainSync`, `Matching.solvePairs`](Modeling.md#synchronize-ui-sound-and-effects) |
| Preserve cue order while adjusting timing | [`CuePlan.OffsetBudget`, `CuePlan.minimumSlackWithin`](Modeling.md#synchronize-ui-sound-and-effects) |
| Find the fastest route or the fewest actions within a deadline | [`Exchange.leastCost`, `Exchange.planWithin`](Systems.md#compare-crafting-time-with-recipe-count) |
| Compare crafting actions with inventory grants | [`Exchange.supplyFrontier`](Systems.md#trade-off-grants-against-crafting-steps) |
| Check opaque sRGB colors | [`SRGB.contrast`](Systems.md#check-opaque-srgb-colors) |
| Repair shared theme colors with the fewest edits | [`Palette.repair`](Systems.md#repair-a-shared-ui-palette) |
| Separate palette conflicts from uncertain comparisons | [`Palette.diagnose`](Systems.md#isolate-conflicting-palette-requirements) |
| Check text over changing backgrounds | [`Contrast.passes`, `Panel.readable`](Systems.md#check-hud-contrast-over-a-changing-scene) |
| Find grants that fit an inventory budget | [`Exchange.supplies`](Systems.md#find-the-smallest-grants-that-unlock-crafting) |
| Check whether crafting can produce unlimited resources | [`Exchange.audit`](Systems.md#check-crafting-and-exchanges-across-several-resources) |
| Find the maximum cash balance or a repeatable gain | [`System.auditCash`](Systems.md#bound-cash-over-any-number-of-trades) |
| Find the first outcome when restarts are possible | `Chain.firstOutcome`, `Chain.absorb` |
| Compare successful runs with all attempts | `Chain.passage`, `Chain.hitting`, `Chain.byStep` |
| Find mixed strategy profiles and check deviations | `Contest.equilibria`, `Contest.nash` |
| Check requirements on an object | `Requirement`, `Specification.Valid` |
| Check properties of related objects | `Graph`, `Rule.needs`, `violations` |
| Find inputs that match multiple rows | `Decision.labels`, `Decision.audit` |
| Find a path that selects a row or explain why it never wins | `Decision.branch`, `Decision.blocker`, `System.findTransition` |
| Check whether an actor fits through a doorway | [`FloorPlan.route`, `FloorPlan.follow`](Modeling.md#test-a-doorway-with-different-footprints) |
| Plan around timed doors and pressure plates | [`PhasePlan.route`, `PhasePlan.follow`](Modeling.md#wait-for-a-timed-door) |
| Avoid obstacles that move during the turn | [`Traffic.route`, `Traffic.conflicts`](Modeling.md#route-past-moving-obstacles) |
| Separate a search cutoff from an unreachable goal | [`System.findRoute`](Modeling.md#find-a-reachable-goal) |
| Identify changed saves and pairs of states with identical data | [`SaveCodec.findLoss`, `SaveCodec.findCollisionIndexed`](Systems.md#check-a-save-format-for-lost-progress) |
| Detect changed gameplay after a partial save | [`SaveCodec.firstLoss`, `SaveCodec.findDrift`, `Observation.findDifference`, `Observation.diagnose`](Systems.md#check-gameplay-after-a-partial-save) |
| Find reloads that fix an observed difference | [`SaveCodec.singleRepairs`, `SaveCodec.repairRecord`](Systems.md#check-gameplay-after-a-partial-save) |
| Check save compatibility across releases | [`Migration.findFailure`, `Migration.resume`](Systems.md#check-saves-across-game-versions) |
| Locate the first rejected multiplayer turn | [`Session.replayChecked`](Modeling.md#recover-a-session) |
| Find a maximum reachable value and a shortest witness | [`System.peak`](Modeling.md#find-the-maximum-reachable-value) |
| Check maximum nesting and repeatable dialog loops | [`Panel.nesting`, `System.focusOverflow`, `Panel.findFocusGrowth`](Systems.md#detect-unbounded-dialog-nesting) |
| Restore the opening widget after nested dialogs | [`Panel.modalController`, `Panel.modalStep`](Systems.md#restore-focus-through-nested-dialogs) |
| Find a shortest replay lost after rebinding | [`Binding.findGap`](Systems.md#find-an-action-lost-after-rebinding) |
| Migrate a recorded replay between input layouts | [`Binding.remap`, `Binding.controller`](Systems.md#replay-the-same-actions-after-rebinding) |
| Minimize replay effort and forbid key transitions | [`Binding.remapCheapest`, `Assignment.cheapestPath`](Systems.md#minimize-effort-across-a-replay) |
| Find actions blocked by input restrictions | [`Binding.findPolicyGap`, `Binding.effortPolicy`](Systems.md#find-actions-blocked-by-input-restrictions) |
| Choose controls without future inputs | [`Binding.live`, `ResponseGame.synthesize`, `ResponseGame.reply`](Systems.md#choose-controls-during-live-play) |
| Explain a failed live controller | [`ResponseGame.challenges`, `ResponseGame.impossible_iff`](Systems.md#explain-why-live-controls-fail) |
| Rebind keys across contexts with minimum changes | [`Keymap.rebind`, `Keymap.missing`](Systems.md#rebind-controls-across-contexts) |
| Minimize distinct physical controls | [`Keymap.compact`, `Keymap.compact_covers`](Systems.md#reduce-the-number-of-physical-controls) |
| Check controller input across screens | [`Panel.controller`, `Panel.requiredKeys`](Systems.md#follow-controller-focus-across-screens) |
| Find the highest transition cost and a shortest input sequence | [`System.stepPeak`, `Presentation.explainLoad`](Systems.md#find-the-heaviest-reachable-transition) |
| Measure transient load in a playback log | [`Playback.peak`](Systems.md#measure-peak-load-during-playback) |
| Size an audio bus and identify overlapping clips | [`Capacity.peak`, `Capacity.overloadWindows`](Modeling.md#limit-overlapping-sounds-and-effects) |
| Size a voice pool and identify the first dropped clip | [`VoicePool.required`, `VoicePool.firstLoss`, `VoicePool.prepare`, `VoicePool.frames`](Modeling.md#simulate-voice-stealing-on-an-audio-bus) |
| Guarantee minimum playback for selected sounds | [`VoicePool.minimumFor`, `VoicePool.shortfalls`](Modeling.md#guarantee-a-minimum-playback-time) |
| Maximize total value under a shared budget | [`Capacity.allocate`, `Capacity.frontier`](Modeling.md#choose-effects-under-a-shared-budget) |
| Schedule whole clips on one channel | [`Booking.schedule`](Modeling.md#schedule-uninterrupted-clips-on-one-channel) |
| Pack every clip into the fewest channels | [`Booking.channels`](Modeling.md#play-every-clip-with-the-fewest-channels) |
| Keep fixed channels and limit the cost of reassignments | [`Booking.routePreferred`, `Booking.routeWithin`](Modeling.md#keep-channel-changes-within-budget) |
| Find the least costly preferences to relax | [`Assignment.repair`, `Assignment.repairWithin`](Modeling.md#minimize-the-cost-of-unmet-preferences) |
| Diagnose a combination of design requests | [`Assignment.diagnose`, `Booking.routePinned`](Modeling.md#isolate-conflicting-design-requests) |
| Check for forced choices or find two distinct solutions | [`Assignment.support`, `Assignment.classifyBy`](Modeling.md#check-whether-a-design-choice-is-forced) |
| Assign eligible channels or isolate a conflict | [`Booking.routeChannels`, `Booking.channelConflict`](Modeling.md#route-clips-to-eligible-channels) |
| Find focus labels that collide after substitution | [`LabelPlan.audit`, `LabelPlan.findFailure`](Systems.md#find-ambiguous-controls-after-translation) |
| Size one box for several translations | [`LineWrap.sharedWidth`](Modeling.md#size-one-dialogue-box-for-several-translations) |
| Fit dialogue into a fixed number of lines | [`LineWrap.fit`, `Localizer.substitute`](Modeling.md#fit-translated-dialogue-into-a-text-box) |
| Check translations and substituted UI text | [`Localization.audit`](Modeling.md#check-translations-and-display-budgets) |
| Find the first failure in an input trace | `System.monitor`, `Failure` |
| Reproduce the longest minimum escape | [`System.worstRecovery`, `System.recoveryPath`](Modeling.md#find-the-longest-return-to-a-goal) |
| Find a trapping input or the shortest escape keys from each reachable state | [`System.recovery`, `System.recoveryKeys`](Modeling.md#check-for-an-escape-from-every-reachable-state) |
| Prove that every reachable state has a path to a goal | `Progress.faults`, `Progress.safe` |
| Prove that at least one trace exists and each trace meets its obligations | `Rulebook.Valid` |
| Prove exact coverage of all natural numbers | `Band.partitioned_iff`, `Band.resolve` |
| Find reachable states without a route back | `Transitions.audit` |
| Check timing and repetition of feedback | `CueRule.satisfied`, `Quota.violations` |
| Compute the starting reserve for a plan | `Budget.required`, `Budget.solvent_iff` |

See [Checking interacting systems](Systems.md) for examples of replaying counterexamples and certifying progress.

## Module index

| Area | Module | Features |
|---|---|---|
| AI | [Planning](../Gamelib/AI/Planning.lean) | Behavior trees, utility scores, shadowed branches and unit-cost plans |
| Core | [Linear](../Gamelib/Core/Linear.lean) | Rational linear systems with one or more right-hand sides and residual checks |
| Core | [Pareto](../Gamelib/Core/Pareto.lean) | Incomparable choices, tie handling and coverage under a preorder |
| Core | [Probability](../Gamelib/Core/Probability.lean) | Conditional distributions, variance, weighted composition and repeated transitions |
| Core | [Checked](../Gamelib/Core/Checked.lean) | Validated values, scoped references and capacity bounds |
| Core | [Foundation](../Gamelib/Core/Foundation.lean) | Distinct `Key` and `Quantity` types, closed intervals, properties, requirements and executable checks |
| Core | [Structure](../Gamelib/Core/Structure.lean) | Composition of entities, components and relations |
| Core | [Threshold](../Gamelib/Core/Threshold.lean) | Binary search for the least passing natural number under an upward-closed condition |
| Core | [Resources](../Gamelib/Core/Resources.lean) | Resource spending, balance conservation, minimum reserves and distributions with integer weights |
| Core | [Scale](../Gamelib/Core/Scale.lean) | Rates with units, ramps, geometric growth, rounding, clamping, expected values and probabilities |
| Core | [History](../Gamelib/Core/History.lean) | First-value retention, recovery candidates, sequence numbers, threshold crossings and percentiles |
| Logic | [Unlock](../Gamelib/Logic/Unlock.lean) | Permanent prerequisites, blocked producers and unreachable facts |
| Logic | [Bands](../Gamelib/Logic/Bands.lean) | Natural-number decision tables with a proof of exact coverage |
| Logic | [Basic](../Gamelib/Logic/Basic.lean) | Property rules, source and target counts, and checks on every linked node |
| Logic | [Specification](../Gamelib/Logic/Specification.lean) | Composable specifications, reachability goals, invariants and sampled or exhaustive histories |
| Logic | [Decision](../Gamelib/Logic/Decision.lean) | Ordered decision tables with checks for gaps, overlaps and unused rows |
| Logic | [Ranking](../Gamelib/Logic/Ranking.lean) | Comparators with ordered tie breakers |
| Logic | [Contract](../Gamelib/Logic/Contract.lean) | Checks on states before and after a transition, event checks and first-failure reports |
| Space | [Clearance](../Gamelib/Space/Clearance.lean) | Find an unobstructed rectangle and prove whether one exists |
| Space | [Basic](../Gamelib/Space/Basic.lean) | Rectangles, grids, region selection and alignment |
| Space | [Space3](../Gamelib/Space/Space3.lean) | 3D boxes, intersections, contact, penetration and attachment points |
| Space | [Navigation](../Gamelib/Space/Navigation.lean) | Depth-limited pathfinding, stimuli, memory, unlock conditions and transition tables |
| Space | [Passage](../Gamelib/Space/Passage.lean) | Shortest routes for rectangular footprints with clearance checks along each move |
| Space | [PhasePlan](../Gamelib/Space/PhasePlan.lean) | Grid routes with waiting, periodic layouts and player-triggered changes |
| Space | [Traffic](../Gamelib/Space/Traffic.lean) | Linear obstacle motion, collision times and shortest safe routes |
| Time | [Capacity](../Gamelib/Time/Capacity.lean) | Load profiles, peak demand, overload windows and priority admission per resource pool |
| Time | [Allocation](../Gamelib/Time/Allocation.lean) | Optimal task selection and reusable cost and value tradeoffs |
| Time | [Playback](../Gamelib/Time/Playback.lean) | Maximum-value schedules for fixed windows on one resource |
| Time | [Channels](../Gamelib/Time/Channels.lean) | Minimum channel assignments for all fixed bookings in a pool |
| Time | [Routing](../Gamelib/Time/Routing.lean) | Eligible channels, fixed pins, conflicts and minimum-cost routing |
| Time | [Clock](../Gamelib/Time/Clock.lean) | Independent cursors, pause and resume, loop phase and fades |
| Time | [Spacetime](../Gamelib/Time/Spacetime.lean) | Timestamped events and coordinate transforms |
| Time | [Voices](../Gamelib/Time/Voices.lean) | Priority admission, interruption, playback durations and snapshots on a shared bus |
| Time | [Schedule](../Gamelib/Time/Schedule.lean) | Half-open windows, periods, scheduling conflicts, rolling quotas, cooldowns and continuous durations |
| Physics | [Drag](../Gamelib/Physics/Drag.lean) | Rational bounds and tolerance checks for exponential damping |
| Physics | [Contact](../Gamelib/Physics/Contact.lean) | 2D box normals, overlap depth and axial separation |
| Physics | [Capsule](../Gamelib/Physics/Capsule.lean) | Closest-axis direction and continuous contact for translating 3D capsules |
| Physics | [Sweep](../Gamelib/Physics/Sweep.lean) | Quarter turns, continuous box overlap, indexed queries and reachable positions |
| Physics | [Motion](../Gamelib/Physics/Motion.lean) | Box overlap on integer coordinates and axis-aligned movement between waypoints |
| Interaction | [Focus](../Gamelib/Interaction/Focus.lean) | Controller replay, modal focus scopes, required keys and focus restoration |
| Interaction | [Consumption](../Gamelib/Interaction/Consumption.lean) | Fresh presses, exclusive input ownership and quiet intervals |
| Interaction | [Labels](../Gamelib/Interaction/Labels.lean) | Localized control names, rendering failures and shortest paths to ambiguous labels |
| Interaction | [Access](../Gamelib/Interaction/Access.lean) | Input routing, exposed hit regions, focus navigation and accessible names |
| Interaction | [Contrast](../Gamelib/Interaction/Contrast.lean) | Luminance ranges, panel opacity and visible widget diagnostics |
| Interaction | [SRGB](../Gamelib/Interaction/SRGB.lean) | Byte decoding, rational luminance bounds and contrast verdicts |
| Interaction | [Palette](../Gamelib/Interaction/Palette.lean) | Shared color roles, per-pair contrast audits and minimum changes |
| Interaction | [Rebinding](../Gamelib/Interaction/Rebinding.lean) | Shared controls, conflicts, missing actions, weighted key changes and minimum distinct key cost |
| Interaction | [Remap](../Gamelib/Interaction/Remap.lean) | Replay conversion with state-dependent bindings and transition costs |
| Interaction | [Policy](../Gamelib/Interaction/Policy.lean) | Online key selection, shortest replay gaps and cumulative effort budgets |
| Interaction | [Keymap](../Gamelib/Interaction/Keymap.lean) | Rebinding, replay conversion and shortest paths to missing actions |
| Interaction | [Basic](../Gamelib/Interaction/Basic.lean) | State-dependent input controllers, responses and timing checks |
| Interaction | [Interface](../Gamelib/Interaction/Interface.lean) | Widget visibility, focus, overlapping hit areas and minimum sizes |
| Presentation | [Template](../Gamelib/Presentation/Template.lean) | Channel-specific references, inherited edits and parameter sampling |
| Presentation | [Playback](../Gamelib/Presentation/Playback.lean) | Track changes, playback log audits and peak snapshots |
| Presentation | [Lifecycle](../Gamelib/Presentation/Lifecycle.lean) | Playback, catalog checks, transition contracts and mounted appearance |
| Presentation | [Wrapping](../Gamelib/Presentation/Wrapping.lean) | Minimum line counts, token preservation and shared box widths |
| Presentation | [Localization](../Gamelib/Presentation/Localization.lean) | Translation coverage, slot counts and bounds on formatted text |
| Presentation | [Attribution](../Gamelib/Presentation/Attribution.lean) | Exclusive cue counts and relative timing across overlapping response windows |
| Presentation | [Feedback](../Gamelib/Presentation/Feedback.lean) | Asset channels, closed cue recordings, counts and delays, audio loops, animation pulses and display budgets |
| Presentation | [Representation](../Gamelib/Presentation/Representation.lean) | Assets, colors, visuals, audio, animation, cameras and layout |
| Presentation | [Hierarchy](../Gamelib/Presentation/Hierarchy.lean) | Nested selection, shared asset instances and checks against the source catalog |
| Presentation | [Selection](../Gamelib/Presentation/Selection.lean) | Catalog eligibility, directed slot rules, viable IDs, conflicts and assembly |
| Presentation | [Assembly](../Gamelib/Presentation/Assembly.lean) | Part paths, checked mounts, attachment rules, duplicate IDs, missing parts and cycles |
| Presentation | [Sequence](../Gamelib/Presentation/Sequence.lean) | Expansion and ordering of cues with relative timing |
| Simulation | [Equilibrium](../Gamelib/Simulation/Equilibrium.lean) | Best-response vertices for finite two-player games and payoff checks at equilibrium |
| Simulation | [Strategy](../Gamelib/Simulation/Strategy.lean) | Nash checks, pure equilibria, interior mixtures and private observations |
| Simulation | [Reaction](../Gamelib/Simulation/Reaction.lean) | Ordered event delivery, exclusive writes and bounded cascades |
| Simulation | [Session](../Gamelib/Simulation/Session.lean) | Packet order invariance, rejected turns, replay and checkpoint recovery |
| Simulation | [Policy](../Gamelib/Simulation/Policy.lean) | Finite-horizon optimization, clear rates and balance histories |
| Simulation | [Dynamics](../Gamelib/Simulation/Dynamics.lean) | State transitions, replay, final transition inspection and reachability |
| Simulation | [Workflow](../Gamelib/Simulation/Workflow.lean) | Route selection, retry limits and atomic batches of effects |
| Simulation | [Exchange](../Gamelib/Simulation/Exchange.lean) | Sequential exchanges, minimum opening stock and participant submission checks |
| Tactic | [Tactic](../Gamelib/Tactic.lean), [Attr](../Gamelib/Tactic/Attr.lean) | Named simplification rules for `simp only [game_simps]` |
| Verification | [LinearTime](../Gamelib/Verification/LinearTime.lean) | LTL counterexamples over finite models with optional fairness assumptions |
| Verification | [Replay](../Gamelib/Verification/Replay.lean) | Proofs that finite loop evaluation agrees with infinite runs at every time |
| Verification | [Response](../Gamelib/Verification/Response.lean) | Online controller synthesis, safe state sets and inconclusive searches |
| Verification | [Stream](../Gamelib/Verification/Stream.lean) | LTL semantics on infinite runs and consistent temporal annotations |
| Verification | [Recurrence](../Gamelib/Verification/Recurrence.lean) | Rank certificates that exclude infinite counterexamples |
| Verification | [Witness](../Gamelib/Verification/Witness.lean) | Shortest paths, closed traps and infinite goal avoidance |
| Verification | [Generation](../Gamelib/Verification/Generation.lean) | Playable starting states, rejected outcomes and conditional diversity |
| Verification | [Matching](../Gamelib/Verification/Matching.lean) | Assignments with minimum and maximum counts and proofs of infeasibility |
| Verification | [Repair](../Gamelib/Verification/Repair.lean) | Required requests, weighted preferences and a proof of minimum cost |
| Verification | [Assignment](../Gamelib/Verification/Assignment.lean) | Pairwise compatibility, conflict isolation and minimum-cost paths through rows |
| Verification | [Markov](../Gamelib/Verification/Markov.lean) | Competing outcomes, first-hit probabilities by deadline, hitting times and stationary distributions |
| Verification | [Modal](../Gamelib/Verification/Modal.lean) | Shortest nesting overflows and proofs of repeatable caller growth |
| Verification | [Model](../Gamelib/Verification/Model.lean) | CTL on finite graphs, LTL and fairness on repeating traces, inductive safety certificates |
| Verification | [Cover](../Gamelib/Verification/Cover.lean) | Exact cell coverage, rotated footprints and exhaustive placement search |
| Verification | [Observation](../Gamelib/Verification/Observation.lean) | Shortest distinguishing inputs and the first differing state, event list or rejection |
| Verification | [Save](../Gamelib/Verification/Save.lean) | Save restoration, encoding collisions and replay after conversion |
| Verification | [Migration](../Gamelib/Verification/Migration.lean) | Save conversion, progress checks, continuation replay and chained upgrades |
| Verification | [Recovery](../Gamelib/Verification/Recovery.lean) | Closed traps, minimum escape distances and recovery inputs |
| Verification | [Reachability](../Gamelib/Verification/Reachability.lean) | Shortest routes, maximum state values, depth certificates and unreachability proofs |
| Verification | [Branch](../Gamelib/Verification/Branch.lean) | Peak transition scores, shortest paths and priority checks for reachable decision rows |
| Verification | [Production](../Gamelib/Verification/Production.lean) | Minimal grants, shortest crafting plans, production cycles and inventory bounds |
| Verification | [RecipeCost](../Gamelib/Verification/RecipeCost.lean) | Sequential recipe costs, inclusive budgets and global cost bounds |
| Verification | [Economy](../Gamelib/Verification/Economy.lean) | Funded setup paths, unbounded gains and attainable balance ceilings |
| Verification | [Balance](../Gamelib/Verification/Balance.lean) | Repeatable gains, startup costs, growth limits and payoff comparisons |
| Verification | [Temporal](../Gamelib/Verification/Temporal.lean) | Response deadlines and progress on every path |
| Verification | [Search](../Gamelib/Verification/Search.lean) | Shared inputs, bounded counterexamples, state checks and contract failures |
| Verification | [Flow](../Gamelib/Verification/Flow.lean) | First-match transitions, duplicate actions, undeclared states, unreachable states and paths to goals |
| Verification | [Progress](../Gamelib/Verification/Progress.lean) | Proofs of finite paths from reachable states to a goal |
| Verification | [Allocation](../Gamelib/Verification/Allocation.lean) | Enumeration of conflict-free assignments and backward rank calculation from a goal |
| Verification | [Inspection](../Gamelib/Verification/Inspection.lean) | Checks on image and mesh measurements |
| Verification | [Rig](../Gamelib/Verification/Rig.lean) | Skeleton, skin, animation clip and keyframe checks |

## API behavior and limits

`Core.Foundation` now defines `Interval` and the shared check operations `on`, `when` and `failures`. Existing imports of `Time.Spacetime` and `Verification.Search` still expose them.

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
| `Panel.exposed` | Requires a valid panel. Returns a visible enabled hit area of the requested size after accounting for overlays. |
| `Panel.binding` | A disabled widget blocks input to the widgets below it when it is the topmost visible widget at the input position. |

### Search and transitions

- `Network.distance` includes paths whose length equals the limit. A result of `none` rules out paths within that limit. For multiple destinations, `Network.unreachable` runs one breadth-first search and returns the destinations it missed in input order, including duplicates.
- `Transitions.network` includes every declared edge. If several rows match the same state and action, `Transitions.step` executes the first. Use `Transitions.effective` to follow the first matching row for each action. The theorem `mem_effective` connects each edge to a successful `step`. In `Transitions.audit`, undeclared nodes still participate in the search. A stranded node must be reachable from the start and have no path to any goal.
- If any operation in `Effect.batch` fails, the batch discards all changes and events. If the selected route's effect fails, `Workflow.dispatch` stops without trying the next route.

### Economy and timing

- Pass signed changes to `Budget.required` in settlement order. The opening balance and every intermediate balance must stay nonnegative. The model assumes no overdraft, interest or storage cap.
- `Growth.value` starts at index zero. After the opening list, the first value is the base, followed by the base times successive powers of the factor. `Ramp.sample` uses exact rational time and holds the endpoints outside the interpolation interval.
- Start `Retry.next` at attempt one. A failure below the limit repeats the stage. Success or exhaustion advances to the next stage at attempt one, or returns `none` at the end.
- `Quota.violations` reports zero-based starts of overlapping blocks of a fixed number of observations. Use `Quota.blocks` for disjoint blocks starting at index zero. A short trace has no complete block. `Timeline.debounce` sorts by time and keeps the first event per key. The next event qualifies at the exact cooldown boundary. Suppressed events leave the boundary unchanged.

### Feedback and presentation

For a closed recording, `CuePlan.issues` reports unfinished observation windows, invalid variants, count errors and unexpected outputs. See [presentation checks](Modeling.md#check-a-complete-feedback-recording).

Use a distinct trigger ID for each occurrence. `CueRule.satisfied` counts events that match the trigger, channel, asset list and inclusive delay range. Check the full response window before interpreting a missing cue. Other events do not affect the count. Use `Catalog.issue` to catch missing IDs, duplicate IDs and unsupported channels.

`CueRule.conflicts` detects a minimum count above the cap of a rule covering the same trigger and channel, a superset of the variants and a containing delay range. The theorem `incompatible` proves that such a pair cannot share a satisfying trace. A negative result leaves other causes of inconsistency open.

Use one time unit for `Audio.loopFits` and supply an exclusive loop end. For a full clip, `Animation.fits` requires a first key at zero and strictly increasing times below the duration. `Animation.pulses` counts entries into a pose condition in frame order. For `textFits`, choose a measurement function that matches the budget. `String.length` counts Unicode code points.

### Asset checks

Use `LinkRule` to constrain the number of sources and targets and check every linked target. Use `Assembly.mount` to bind a path to a checked payload after validating the entire assembly. See [link checks](Modeling.md#require-exactly-one-matching-accessory).

Read asset files in your project and pass measurements to `Inspection`. The results apply only to the values you supply.

- `Assembly.issues` reports the first cycle it finds. For `1 → 2 → 3 → 2`, the cycle is `[2, 3, 2]`.
- `ImageFacts.consistent` checks that the visible region fits inside the image and that the visible pixel count fits the region. The dominant color count must be at most the opaque pixel count, which must be at most the visible pixel count. `transparentMargin` and `color` reject inconsistent measurements. `dimensions` compares width and height alone.
- `RigFacts.skin` rejects invalid weights, empty skeletons, duplicate names, missing parents and cycles. You can list parents and children in either order.
- `RigFacts.motion` compares key times across tracks that change. Each list must contain at least two times in nondecreasing order. The final time must fall within the clip duration. Rounding to milliseconds can give two keys the same time.
