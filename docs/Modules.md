# Module guide

[README](../README.md) · [Build the documentation](#build-the-documentation) · [Verification guide](../manual/Guide/Verification.lean) · [Choose an API](#choose-an-api-by-task) · [Module index](#module-index) · [Limits](#api-behavior-and-limits) · [Public imports](../Gamelib.lean) · [Modeling guide](../manual/Guide/Modeling.lean) · [Finite models](../manual/Guide/Finite.lean)

To derive an import from a file path, drop `.lean` and replace each `/` with `.`. For `Gamelib/Time/Schedule.lean`, write `import Gamelib.Time.Schedule`. Add `open Gamelib` to refer to `Gamelib.Window` as `Window`.

For assignment problems, `import Gamelib.Verification.Assignment` still exposes the complete API. To load a smaller set, use a submodule such as `Gamelib.Verification.Assignment.Path`. The submodules use the `Gamelib.Assignment` namespace.

For asset catalogs, `import Gamelib.Presentation.Selection.Basic` provides selection, viable IDs and direct attachments. The full `Gamelib.Presentation.Selection` import includes the count, budget and preference modules. All four use `Gamelib.AssetPlan`.

For nested assets, `import Gamelib.Presentation.Hierarchy.Paths` loads path operations without the catalog or assignment solver. Use `Gamelib.Presentation.Hierarchy.Basic` to assemble and audit instances. The full `Gamelib.Presentation.Hierarchy` import includes optimization, rebuilding and the complete selection API.

For cue recordings, choose an import by the data you have. The complete API is available through `Gamelib.Presentation.Attribution`.

| Import | Available operations |
|---|---|
| `Gamelib.Presentation.Attribution.Offsets` | Generate timing constraints from rule groups or channel pairs. |
| `Gamelib.Presentation.Attribution.Labeled` | Assign outputs with recorded cause IDs and check timing constraints. |
| `Gamelib.Presentation.Attribution.Basic` | Includes `Labeled` and adds inference for missing IDs. |
| `Gamelib.Presentation.Attribution.Adjustment` | Calculate the endpoint changes a fixed assignment needs. |
| `Gamelib.Presentation.Attribution.Diagnosis` | Identify conflicting counts or timing constraints. |
| `Gamelib.Presentation.Attribution.Slack` | Minimize the largest endpoint change. |
| `Gamelib.Presentation.Attribution.Cost` | Minimize total cost or break ties after minimizing the largest change. |

For rhythm games, `import Gamelib.Interaction.Rhythm` loads the complete API. Choose a smaller import when you only need part of it. The public names stay the same.

| Import | Available operations |
|---|---|
| `Gamelib.Interaction.Rhythm.Tempo` | Convert beats to ticks, change tempo and schedule subdivisions with `BeatGrid`. |
| `Gamelib.Interaction.Rhythm.Cues` | Add input prompts and compile presses and rests. |
| `Gamelib.Interaction.Rhythm.Playability` | Compile beat rows, plan held taps, isolate conflicts and minimize deletion costs. |
| `Gamelib.Interaction.Rhythm.Transition` | Use the tempo map to schedule cuts and minimize waiting time. |
| `Gamelib.Interaction.Rhythm.Resources` | Add shared capacity checks and compare waiting time with resource use. |

The transition and resource modules include `Rhythm.Tempo`. Import `Rhythm.Cues` as well when a transition depends on a judged input.

For tap charts, `import Gamelib.Interaction.TapPlan` loads all four modules under `Gamelib.InputCue`. The following imports let you load just the definitions or stop at a particular planner.

| Import | Available operations |
|---|---|
| `Gamelib.Interaction.TapPlan.Basic` | Describe timing rules, state feasibility conditions and build tap or hold traces. |
| `Gamelib.Interaction.TapPlan.Instant` | Add `plan` and its failure row and feasibility proofs. |
| `Gamelib.Interaction.TapPlan.Spaced` | Add `planSpaced` and `greatestGap`. |
| `Gamelib.Interaction.TapPlan.Held` | Add `planHeld`, `planHeldChecked`, `heldConflict?` and `greatestHold`. |

`Gamelib.Interaction.TimingAudit` imports only `TapPlan.Basic` from this family. Import `TapPlan` explicitly if you also need a planner.

## Build the documentation

The [API reference](../docbuild/lakefile.toml) and [manual](../manual/lakefile.toml) have separate Lake projects. Both use the local gamelib checkout. Run each command from the repository root. The first build downloads the documentation tools and needs a C compiler.

### API reference

Generate searchable HTML from Lean declarations, module comments and docstrings.

```sh
(cd docbuild && lake build Gamelib:docs)
python3 -m http.server 8000 --bind 127.0.0.1 --directory docbuild/.lake/build/doc
```

Open `http://127.0.0.1:8000/`. The first build also indexes Lean, Init, Lake and Std. Source links point to the Git commit. For a checkout with unpublished changes, use `DOCGEN_SRC=vscode lake build Gamelib:docs` inside `docbuild` to link to local files instead.

### Verso manual

Build the [manual](../manual/Guide.lean) and check its links and examples. Verso checks each block in the context of its chapter. Run the manual tests to catch dependencies on imports or definitions from elsewhere in the chapter.

```sh
(cd manual && lake test && lake exe manual)
python3 -m http.server 8001 --bind 127.0.0.1 --directory manual/.lake/build/manual/html-multi
```

The [example checker](../manual/CheckExamples.lean) runs each Lean block in a fresh process with warnings treated as errors. It uses the imports listed above the block. For a continuation, it includes the preceding example and its imports. It also checks the self-contained Lean blocks in the README and this guide.

Open `http://127.0.0.1:8001/`. The [recharge chapter](../manual/Guide/Recharge.lean) compares serial and parallel timers and tunes them against request traces. The [dash chapter](../manual/Guide/Dash.lean) checks a failed input and the timing of two HUD flashes. It includes the forecast theorem and cue validation rules directly from the library.

## Choose an API by task

Start with the [task index](../manual/Guide/Tasks.lean) to find an API by the question it answers. In the [built manual](#verso-manual), select a task to open the relevant guide section. Hover over a name in the API column to inspect its type. Verso resolves these names against the public `Gamelib` import during the build.

### Manual chapters

- [Modeling game systems](../manual/Guide/Modeling.lean)
- [Verification guide](../manual/Guide/Verification.lean)
- [Checking finite games](../manual/Guide/Finite.lean)
- [Planning routes and AI behavior](../manual/Guide/Planning.lean)
- [Economy and production](../manual/Guide/Economy.lean)
- [Recharge and cooldowns](../manual/Guide/Recharge.lean)
- [Show a dash recharge on the HUD](../manual/Guide/Dash.lean)
- [Platform jumps and moving surfaces](../manual/Guide/Platforming.lean)
- [Layout and scrolling](../manual/Guide/Layout.lean)
- [Input and focus](../manual/Guide/Controls.lean)
- [Dialogue, localization and captions](../manual/Guide/Text.lean)
- [Character assets and assembly](../manual/Guide/Assets.lean)
- [Audio and channel scheduling](../manual/Guide/Audio.lean)
- [Checking interacting systems](../manual/Guide/Systems.lean)
- [Loading and scene transitions](../manual/Guide/Transitions.lean)

## Module index

[AI](#ai-modules) · [Core](#core-modules) · [Interaction](#interaction-modules) · [Logic](#logic-modules) · [Physics](#physics-modules) · [Presentation](#presentation-modules) · [Simulation](#simulation-modules) · [Space](#space-modules) · [Tactic](#tactic-modules) · [Time](#time-modules) · [Verification](#verification-modules)

### AI modules

| Module | Features |
|---|---|
| [Planning](../Gamelib/AI/Planning.lean) | Behavior trees, utility scores, shadowed branches and unit-cost plans |
| [Routine](../Gamelib/AI/Routine.lean) | Typed behavior memory, interruption, world replay and rejected action search |

### Core modules

| Module | Features |
|---|---|
| [BudgetIndex](../Gamelib/Core/BudgetIndex.lean) | Price or input priority under an inclusive usage limit |
| [LinearLimit](../Gamelib/Core/LinearLimit.lean) | Exact rational parameter ranges and conflicting linear inequalities |
| [Slider](../Gamelib/Core/Slider.lean) | Rational increments, allowed menu positions and nearest valid settings |
| [Charge](../Gamelib/Core/Charge.lean) | Nondecreasing costs with setup fees, blocks and marginal price tiers |
| [Checked](../Gamelib/Core/Checked.lean) | Validated values, scoped references and capacity bounds |
| [Circular](../Gamelib/Core/Circular.lean) | Periodic scalar coordinates, normalization and shortest signed displacements |
| [Compensation](../Gamelib/Core/Compensation.lean) | Minimize the largest unpaid loss under a fixed budget and prove the minimum cost for a given limit and each one-unit reduction |
| [CompletionCost](../Gamelib/Core/CompletionCost.lean) | Independent reward schedules, completion costs and minimum budgets |
| [ConditionalModifier](../Gamelib/Core/ConditionalModifier.lean) | Stat-dependent choices, transition tests and minimum reachable targets |
| [Deck](../Gamelib/Core/Deck.lean) | Uniform match counts, ordered draws, ticket recovery and invalid logs |
| [FirstHit](../Gamelib/Core/FirstHit.lean) | First success times and states, reset schedules, carried misses, reward counts, inventory-dependent drops, deadlines, guarantees, minimum budgets and actual spending in weighted trials |
| [FloorSum](../Gamelib/Core/FloorSum.lean) | Sum a sequence of integer quotients by Euclidean division |
| [Foundation](../Gamelib/Core/Foundation.lean) | Distinct `Key` and `Quantity` types, closed intervals, properties, requirements and executable checks |
| [Frontier](../Gamelib/Core/Frontier.lean) | Indexed selection of incomparable pairs with input order and tie guarantees |
| [Grouping](../Gamelib/Core/Grouping.lean) | Stable key grouping, first representatives under mapping and key filtering, [prepared lookups](../manual/Guide/Text.lean), first conflicting values and [duplicate removal in input order](../manual/Guide/Transitions.lean) |
| [History](../Gamelib/Core/History.lean) | First-value retention, recovery candidates, sequence numbers, threshold crossings, percentiles and the first unequal trace events |
| [Lineup](../Gamelib/Core/Lineup.lean) | One positional pick per group, shuffled into ticket order with exact replay |
| [Linear](../Gamelib/Core/Linear.lean) | Rational linear systems with one or more right-hand sides and residual checks |
| [Modifier](../Gamelib/Core/Modifier.lean) | Ordered stat changes, state-dependent choices, shared budgets and attainable extremes |
| [ModifierFrontier](../Gamelib/Core/ModifierFrontier.lean) | Shared choice traces, secondary stats and Pareto frontiers |
| [Pareto](../Gamelib/Core/Pareto.lean) | Incomparable choices, tie handling and coverage under a preorder |
| [Variation](../Gamelib/Core/Variation.lean) | Total variation distance, outcomes with increased probability and bounds across random draws |
| [Probability](../Gamelib/Core/Probability.lean) | Conditional distributions, variance, independent draws, weighted composition and repeated transitions |
| [Quadratic](../Gamelib/Core/Quadratic.lean) | Exact minimum times on closed intervals starting at zero and first integer deadlines with a nonpositive value |
| [Resources](../Gamelib/Core/Resources.lean) | Resource spending, balance conservation, minimum reserves and distributions with integer weights |
| [Scale](../Gamelib/Core/Scale.lean) | Rates with units, ramps, geometric growth, rounding, clamping, expected values and probabilities |
| [Structure](../Gamelib/Core/Structure.lean) | Composition of entities, components and relations |
| [SublistCost](../Gamelib/Core/SublistCost.lean) | Minimum-cost accepted subsequence within an inclusive budget, with optional pruning for coverage and capacity constraints |
| [Threshold](../Gamelib/Core/Threshold.lean) | Least and greatest passing inputs, local boundaries, witnesses and changes across constant intervals |
| [TicketSource.Wide](../Gamelib/Core/TicketSource/Wide.lean) | Fixed and automatic block widths with original word counts |
| [TicketSource](../Gamelib/Core/TicketSource.lean) | Bounded rejection sampling, generator state and replay differences |
| [Tickets](../Gamelib/Core/Tickets.lean) | Look up recorded tickets, locate ranked matches and prove event reachability |

### Interaction modules

| Module | Features |
|---|---|
| [Access](../Gamelib/Interaction/Access.lean) | Input routing, action-specific hit regions, game responses and shortest failing replays, focus navigation and accessible names |
| [Analog](../Gamelib/Interaction/Analog.lean) | Axis calibration, dead zones, hysteresis and button changes from device samples |
| [Basic](../Gamelib/Interaction/Basic.lean) | State-dependent controllers, feedback on rejected inputs, presentation controls that preserve gameplay, and timing checks |
| [Buffer](../Gamelib/Interaction/Buffer.lean) | Bounded action queues, inclusive deadlines, cancellation and replay of executed actions |
| [BufferTuning](../Gamelib/Interaction/BufferTuning.lean) | Lifetime and capacity ranges, nearest settings and conflicting recordings |
| [Consumption](../Gamelib/Interaction/Consumption.lean) | Fresh presses, exclusive input ownership and partial rest judgments |
| [Contrast](../Gamelib/Interaction/Contrast.lean) | Luminance ranges, minimum ink opacity, fades, panels and visible widget diagnostics |
| [DoubleTap](../Gamelib/Interaction/DoubleTap.lean) | Pair short releases by key, defer singles and preserve hold events |
| [DoubleTapTracks](../Gamelib/Interaction/DoubleTapTracks.lean) | Multi-key recordings, per-key forecasts and event order across keys |
| [DoubleTapTuning](../Gamelib/Interaction/DoubleTapTuning.lean) | Closest per-key tap timing and conflicting trial pairs |
| [DragArea](../Gamelib/Interaction/DragArea.lean) | Press and release rectangles for a game action, with pixel and region searches |
| [DragDrop](../Gamelib/Interaction/DragDrop.lean) | Pointer ownership, drag previews, cancellation and accepted drop actions |
| [DragRoute](../Gamelib/Interaction/DragRoute.lean) | Shortest paths to infeasible drag requirements and concrete pointer recordings |
| [EditPreview](../Gamelib/Interaction/EditPreview.lean) | Timed draft previews, rollback, dialog IDs and save confirmation |
| [EditSession](../Gamelib/Interaction/EditSession.lean) | Tabbed drafts, discard confirmation, pending writes, save acknowledgements and first-error diagnostics |
| [Focus](../Gamelib/Interaction/Focus.lean) | Mixed key and click replay, removal of reserved boundary presses, modal focus scopes, movement-only keys at boundaries, first failing required key and focus restoration |
| [FocusScroll](../Gamelib/Interaction/FocusScroll.lean) | Shortest focus replays that expose scroll failures and their causes |
| [HeldReplay](../Gamelib/Interaction/HeldReplay.lean) | Fresh presses, rest exclusions and complete replay proofs for held inputs |
| [Hold](../Gamelib/Interaction/Hold.lean) | Timed taps, holds, repeat schedules and cancellation across simultaneous keys |
| [HoldConfirm](../Gamelib/Interaction/HoldConfirm.lean) | Single-owner confirmation, focus loss, live panel checks and progress |
| [HoldTuning](../Gamelib/Interaction/HoldTuning.lean) | Per-key timing ranges, shared repeating rules and conflicting press requirements |
| [Interface](../Gamelib/Interaction/Interface.lean) | Widget visibility, focus, overlapping hit areas and minimum sizes |
| [Keymap](../Gamelib/Interaction/Keymap.lean) | Rebinding, replay conversion and shortest paths to missing actions |
| [Labels](../Gamelib/Interaction/Labels.lean) | Localized control names, rendering failures and shortest paths to ambiguous labels |
| [Layout](../Gamelib/Interaction/Layout.lean) | Safe areas, timed and moving notices, aligned frames, minimum viewport sizes and spacing for rows and columns |
| [LightLayer](../Gamelib/Interaction/LightLayer.lean) | Linear-light compositing, threshold crossings and low-contrast intervals for fading layers |
| [Loop](../Gamelib/Interaction/Loop.lean) | Coordinate sustained channels, order commands around game events and compare recordings |
| [Pagination](../Gamelib/Interaction/Pagination.lean) | Page capacity, cyclic navigation, preferred slots, stable ID lookup and list partition proofs |
| [Palette](../Gamelib/Interaction/Palette.lean) | Shared color roles, per-pair contrast audits and minimum edit count or cost |
| [Pointer](../Gamelib/Interaction/Pointer.lean) | Viewport scans, exact click responses, shortest click sequences with the failing screen and binding diagnostic, shared hit areas across layouts, replay preservation and shortest paths to failed action probes |
| [PointerArea](../Gamelib/Interaction/PointerArea.lean) | Fixed hit rectangles, shortest pointer replays and unreachable handler regions |
| [Policy](../Gamelib/Interaction/Policy.lean) | Online key selection, shortest replay gaps and cumulative effort budgets |
| [Rebinding](../Gamelib/Interaction/Rebinding.lean) | Shared controls, conflicts, missing actions, weighted key changes and minimum distinct key cost |
| [Remap](../Gamelib/Interaction/Remap.lean) | Replay conversion with state-dependent bindings and transition costs |
| [Rhythm](../Gamelib/Interaction/Rhythm.lean) | All rhythm modules |
| [Rhythm.Cues](../Gamelib/Interaction/Rhythm/Cues.lean) | Beat-based input prompts and mixed cue charts |
| [Rhythm.Playability](../Gamelib/Interaction/Rhythm/Playability.lean) | Beat chart validation, conflicts, deletion costs and replay guarantees |
| [Rhythm.Resources](../Gamelib/Interaction/Rhythm/Resources.lean) | Shared capacity and waiting time for musical cuts |
| [Rhythm.Tempo](../Gamelib/Interaction/Rhythm/Tempo.lean) | Tempo changes, fractional BPM, signed origins and beat grids |
| [Rhythm.Transition](../Gamelib/Interaction/Rhythm/Transition.lean) | Scene preparation and cut timing across tempo changes |
| [Scroll](../Gamelib/Interaction/Scroll.lean) | Minimum scroll distances, viewport clipping and pointer coordinates |
| [ScrollClear](../Gamelib/Interaction/ScrollClear.lean) | Minimum scroll distance for multiple targets and fixed overlays |
| [ScrollMotion](../Gamelib/Interaction/ScrollMotion.lean) | Bounded scroll paths, earliest arrival and minimum speed for a focus deadline |
| [ScrollReplay](../Gamelib/Interaction/ScrollReplay.lean) | Interrupted focus motion, first failed input and shortest deadline misses |
| [ScrollTuning](../Gamelib/Interaction/ScrollTuning.lean) | Least common speed across recordings with interrupted focus changes |
| [SRGB](../Gamelib/Interaction/SRGB.lean) | Byte decoding, rational luminance bounds and contrast over fixed or transitioning backgrounds |
| [SpatialFocus](../Gamelib/Interaction/SpatialFocus.lean) | Eight-way focus by nearest center in a cone or cyclic moves along exact center lines with controller round-trip proofs |
| [Stick](../Gamelib/Interaction/Stick.lean) | Radial calibration and exclusive direction selection for two-axis controls |
| [StickTuning](../Gamelib/Interaction/StickTuning.lean) | Exact direction margins, nearest valid settings and conflicting transitions |
| [TapPlan](../Gamelib/Interaction/TapPlan.lean) | All tap planning modules |
| [TapPlan.Basic](../Gamelib/Interaction/TapPlan/Basic.lean) | Timing parameters, trace construction and feasibility conditions |
| [TapPlan.Held](../Gamelib/Interaction/TapPlan/Held.lean) | Hold and recovery planning, maximum minimum hold |
| [TapPlan.Instant](../Gamelib/Interaction/TapPlan/Instant.lean) | Earliest available taps and failing row indices |
| [TapPlan.Spaced](../Gamelib/Interaction/TapPlan/Spaced.lean) | Per-key separation and maximum feasible gap |
| [TapReplay](../Gamelib/Interaction/TapReplay.lean) | Replay proofs for planned taps, closed rests and press consumption |
| [TextFade](../Gamelib/Interaction/TextFade.lean) | Readable intervals, missed ticks and panel diagnostics for scheduled text |
| [TimingAudit](../Gamelib/Interaction/TimingAudit.lean) | Per-key hold, release and press spacing checks for recordings |

### Logic modules

| Module | Features |
|---|---|
| [BandImpact](../Gamelib/Logic/BandImpact.lean) | Weight changed ranges by an input distribution and compare overall and conditional means. Recover payout totals and recipient counts from exact means and shares. |
| [Bands](../Gamelib/Logic/Bands.lean) | Natural-number ranges, cached nearest settings by key, conflicting pairs and exact decision table coverage |
| [Basic](../Gamelib/Logic/Basic.lean) | Property rules, source and target counts, and checks on every linked node |
| [Contract](../Gamelib/Logic/Contract.lean) | Checks on states before and after a transition, event checks and first-failure reports |
| [Decision](../Gamelib/Logic/Decision.lean) | Ordered decision tables with checks for gaps, overlaps and unused rows |
| [Leaderboard](../Gamelib/Logic/Leaderboard.lean) | Per-player minima or maxima, competition ranks, inclusive rank ranges, batch updates, personal lookup and pages around tied players |
| [Ranking](../Gamelib/Logic/Ranking.lean) | Comparators with ordered tie breakers |
| [RankRewards](../Gamelib/Logic/RankRewards.lean) | Personal rewards, grant lists and indexed reward budgets for rank bands with ties and overlapping bonuses |
| [Specification](../Gamelib/Logic/Specification.lean) | Composable specifications, reachability goals, invariants and sampled or exhaustive histories |
| [Unlock](../Gamelib/Logic/Unlock.lean) | Permanent prerequisites, blocked producers and unreachable facts |

### Physics modules

| Module | Features |
|---|---|
| [Capsule](../Gamelib/Physics/Capsule.lean) | Closest-axis direction and continuous contact for translating 3D capsules |
| [Contact](../Gamelib/Physics/Contact.lean) | 2D box normals, overlap depth and axial separation |
| [Drag](../Gamelib/Physics/Drag.lean) | Rational bounds and tolerance checks for exponential damping |
| [Flight](../Gamelib/Physics/Flight.lean) | Solid obstacles along a jump path and clearance before touchdown |
| [Friction](../Gamelib/Physics/Friction.lean) | Tangential impulses, moving surfaces and simultaneous face limits |
| [Impact](../Gamelib/Physics/Impact.lean) | Frictionless response against a translating box and separation after impact |
| [JointImpact](../Gamelib/Physics/JointImpact.lean) | Joint velocity bounds for simultaneous contacts and incompatible constraints |
| [Jump](../Gamelib/Physics/Jump.lean) | Discrete jump height, ceiling clearance and landing speeds |
| [Landing](../Gamelib/Physics/Landing.lean) | Horizontal steering, end-of-tick and interpolated landings |
| [Motion](../Gamelib/Physics/Motion.lean) | Box overlap on integer coordinates and axis-aligned movement between waypoints |
| [MovingPlatform](../Gamelib/Physics/MovingPlatform.lean) | Relative crossings and first touchdown on translating spans |
| [Ride](../Gamelib/Physics/Ride.lean) | Exact contact coordinates, carried positions and walking limits |
| [RideCollision](../Gamelib/Physics/RideCollision.lean) | Solid overlap from fractional touchdown through the edge or deadline |
| [Sweep](../Gamelib/Physics/Sweep.lean) | Quarter turns, continuous box overlap, indexed queries and reachable positions |
| [TickMotion](../Gamelib/Physics/TickMotion.lean) | Bounded collision sequences, exact remaining time and resumable motion |
| [Trajectory](../Gamelib/Physics/Trajectory.lean) | First overlap between moving boxes, including ties and changes of direction |

### Presentation modules

| Module | Features |
|---|---|
| [Animation](../Gamelib/Presentation/Animation.lean) | Validated keyframes, interpolation, looping, masked offsets and overrides |
| [Assembly](../Gamelib/Presentation/Assembly.lean) | Part paths, checked mounts, attachment rules, duplicate IDs, missing parts and cycles |
| [Attribution](../Gamelib/Presentation/Attribution.lean) | Exclusive cue counts and relative timing across overlapping response windows |
| [Attribution.Adjustment](../Gamelib/Presentation/Attribution/Adjustment.lean) | Early and late changes required by a fixed assignment |
| [Attribution.Basic](../Gamelib/Presentation/Attribution/Basic.lean) | Assignment and synchronization with known or missing cause IDs |
| [Attribution.Cost](../Gamelib/Presentation/Attribution/Cost.lean) | Minimum total changes and directional prices with optional endpoint limits |
| [Attribution.Diagnosis](../Gamelib/Presentation/Attribution/Diagnosis.lean) | Count conflicts for partial cause IDs, conflicting timing constraints, witness assignments and local repairs |
| [Attribution.Labeled](../Gamelib/Presentation/Attribution/Labeled.lean) | Exclusive rule counts and synchronization for recorded cause IDs |
| [Attribution.Offsets](../Gamelib/Presentation/Attribution/Offsets.lean) | Group and channel timing bounds generated from cue rules |
| [Attribution.Slack](../Gamelib/Presentation/Attribution/Slack.lean) | Minimum worst-case timing changes under early and late limits |
| [CaptionAlpha](../Gamelib/Presentation/CaptionAlpha.lean) | Convert 8-bit coverage to ordered patches, prove strip order and recover exact pixel values |
| [CaptionDucking](../Gamelib/Presentation/CaptionDucking.lean) | First missing caption per voice across fades, interruptions and ducking intervals |
| [CaptionFade](../Gamelib/Presentation/CaptionFade.lean) | Readable ticks, fade shortfalls and scheduling with uncut ramps |
| [CaptionGain](../Gamelib/Presentation/CaptionGain.lean) | Playback minimums, caption coverage, lead and linger after per-voice volume and fades |
| [CaptionLayers](../Gamelib/Presentation/CaptionLayers.lean) | Reading time over layered backgrounds, rectangular effects, glyph masks, pixel diagnostics and scheduling rules |
| [CaptionLocaleRepair](../Gamelib/Presentation/CaptionLocaleRepair.lean) | Shared caption choices across translations, reading times and panel widths |
| [CaptionLocale](../Gamelib/Presentation/CaptionLocale.lean) | Translation with per-occurrence substitutions and preserved timing |
| [CaptionMotion](../Gamelib/Presentation/CaptionMotion.lean) | Reading intervals and first contrast or mask failure across timestamped scene changes |
| [CaptionPanel](../Gamelib/Presentation/CaptionPanel.lean) | Minimum panel width, line breaks, overlapping rows and per-caption reading time |
| [Captions](../Gamelib/Presentation/Captions.lean) | Caption timing against audible intervals with lead and linger allowances |
| [CaptionRepair](../Gamelib/Presentation/CaptionRepair.lean) | Least-cost caption bundles for playback, panel limits or custom durations |
| [CaptionSchedule](../Gamelib/Presentation/CaptionSchedule.lean) | Joint timing, reading time and panel line limits |
| [CaptionSync](../Gamelib/Presentation/CaptionSync.lean) | Translation errors by occurrence and minimum width for a common schedule with optional fades |
| [CaptionTiming](../Gamelib/Presentation/CaptionTiming.lean) | Reading windows, minimum deficits and automatic timing from playback |
| [ContentRepair](../Gamelib/Presentation/ContentRepair.lean) | Select replacements that pass every mount rule for each shared ID |
| [CueIndex](../Gamelib/Presentation/CueIndex.lean) | Reusable asset and occurrence indexes for live and closed cue checks |
| [Feedback](../Gamelib/Presentation/Feedback.lean) | Asset channels, closed cue recordings, counts and delays, audio loops, animation pulses and display budgets |
| [CueCompletion](../Gamelib/Presentation/CueCompletion.lean) | Synthesize a shortest accepted recording or complete a fixed one under overlapping count rules |
| [CuePool](../Gamelib/Presentation/CuePool.lean) | Check simultaneous cue demand and choose a shortest feasible subsequence of proposed outputs |
| [CuePricing](../Gamelib/Presentation/CuePricing.lean) | Minimize upgrade charges across pools while preserving hard limits |
| [CueConflict](../Gamelib/Presentation/CueConflict.lean) | Diagnose failed completions and produce shortest witnesses after dropping individual rules |
| [Hierarchy](../Gamelib/Presentation/Hierarchy.lean) | All hierarchy and asset selection submodules |
| [Hierarchy.Basic](../Gamelib/Presentation/Hierarchy/Basic.lean) | Instance assembly, catalog feasibility and audits |
| [Hierarchy.Diagnosis](../Gamelib/Presentation/Hierarchy/Diagnosis.lean) | Audit nested rules across layouts, compare admitted assemblies before and after label changes, preview matching assemblies for each named case, find minimum-cost explanations and additions that preserve selected loadouts, diagnose conflicting protected cases and minimize penalties across labeled groups, counts and budgets |
| [Hierarchy.Groups](../Gamelib/Presentation/Hierarchy/Groups.lean) | Screen relative mount rules and minimize tree cost under group constraints |
| [Hierarchy.Optimization](../Gamelib/Presentation/Hierarchy/Optimization.lean) | Minimum cost across layouts under count and resource limits |
| [Hierarchy.Paths](../Gamelib/Presentation/Hierarchy/Paths.lean) | Missing parents, path completion and optional branches under limits |
| [Hierarchy.Rebuild](../Gamelib/Presentation/Hierarchy/Rebuild.lean) | Minimum cost of changing an existing assembly |
| [Hierarchy.Repair](../Gamelib/Presentation/Hierarchy/Repair.lean) | Minimize preference penalties across layouts before pricing edits or other costs |
| [Lifecycle](../Gamelib/Presentation/Lifecycle.lean) | Playback, reusable catalog indexes, one-shot channel gaps, transition contracts, first differing commands and mounted appearance |
| [TimerCue](../Gamelib/Presentation/TimerCue.lean) | Countdown threshold crossings, starting cues and simultaneous event order |
| [Timer](../Gamelib/Presentation/Timer.lean) | Elapsed and remaining time, countdown changes across pauses and character counts |
| [ProbabilityText](../Gamelib/Presentation/ProbabilityText.lean) | Reward label audits and exact character limits for fractions in translated text |
| [Counter](../Gamelib/Presentation/Counter.lean) | Grouped integers, scientific notation, rounding error and character budgets |
| [LiveTimer](../Gamelib/Presentation/LiveTimer.lean) | Incremental countdown cues, restoration and agreement with a recorded pause plan |
| [Localization](../Gamelib/Presentation/Localization.lean) | Translation coverage, slot counts and bounds on formatted text |
| [LoopMix](../Gamelib/Presentation/LoopMix.lean) | Linear gains and peak voice counts for scene crossfades |
| [LoopPlayback](../Gamelib/Presentation/LoopPlayback.lean) | Local playback positions, pause state and global marker times across interrupted scene fades |
| [Markers](../Gamelib/Presentation/Markers.lean) | Local clip events, crossfade selection, stable playback order and adjacent update windows |
| [Merge](../Gamelib/Presentation/Merge.lean) | Three-way assembly merge, conflicting fields and final mount checks |
| [Particles](../Gamelib/Presentation/Particles.lean) | Marker triggers, cancellation, bursts and fractional emission, particle lifetimes, weighted peak demand and the first budget overrun |
| [ParticleBudget](../Gamelib/Presentation/ParticleBudget.lean) | Priority allocation of initial bursts with fixed streams and protected minimums |
| [ParticlePlayback](../Gamelib/Presentation/ParticlePlayback.lean) | Sample weighted particle demand from looping markers with an optional emission cut |
| [ParticleBounds](../Gamelib/Presentation/ParticleBounds.lean) | Live particle bounds for one emitter and periodic copies |
| [ParticlePeak](../Gamelib/Presentation/ParticlePeak.lean) | All-time peaks, earliest peaks in a window and interval bounds for looping effects |
| [ParticleReport](../Gamelib/Presentation/ParticleReport.lean) | Copy limits, peak alignment, earliest overloads and per-emitter load before and after emission cutoffs |
| [Placement](../Gamelib/Presentation/Placement.lean) | World poses, joint diagnostics, sampled contact ranges, crossings between ticks and closest approach during linear slides |
| [Playback](../Gamelib/Presentation/Playback.lean) | Track changes, playback log audits and peak snapshots |
| [RemoteView](../Gamelib/Presentation/RemoteView.lean) | Loading generations, live and cached results, offline fallback and duplicate callbacks |
| [Representation](../Gamelib/Presentation/Representation.lean) | Assets, colors, visuals, audio, animation, cameras and layout |
| [Revision](../Gamelib/Presentation/Revision.lean) | Batch content edits, reversible part and mount changes, shared asset conflicts and final checks |
| [Selection](../Gamelib/Presentation/Selection.lean) | All asset selection submodules |
| [Selection.Basic](../Gamelib/Presentation/Selection/Basic.lean) | Catalog eligibility, directed slot rules, viable IDs and direct attachments |
| [Selection.Budgets](../Gamelib/Presentation/Selection/Budgets.lean) | Cost objectives, hard limits, flexible budget increases and per-unit count penalties |
| [Selection.Counts](../Gamelib/Presentation/Selection/Counts.lean) | Whole-assembly checks, rule audits with passing and failing witnesses, required counts and conflicting quotas |
| [Selection.Preferences](../Gamelib/Presentation/Selection/Preferences.lean) | Slot preferences, named requests and minimum penalties for missed rules or quotas |
| [Sequence](../Gamelib/Presentation/Sequence.lean) | Expansion and ordering of cues with relative timing |
| [SpatialAudio](../Gamelib/Presentation/SpatialAudio.lean) | Mounted sources and listeners, distance gain, barriers, stereo panning, stationary and moving listener arrivals and gain windows |
| [Template](../Gamelib/Presentation/Template.lean) | Channel-specific references, inherited edits and parameter sampling |
| [Wrapping](../Gamelib/Presentation/Wrapping.lean) | Minimum line counts, token preservation and shared box widths |

### Simulation modules

| Module | Features |
|---|---|
| [AttemptEfficiency](../Gamelib/Simulation/AttemptEfficiency.lean) | Optimal success with minimum mean spending |
| [AttemptMenu](../Gamelib/Simulation/AttemptMenu.lean) | Optimal draws after each result and least budget across policies |
| [AttemptReplay](../Gamelib/Simulation/AttemptReplay.lean) | Seeded policy runs, unpaid draws, generator state and reachability in the weighted model |
| [AttemptPlan](../Gamelib/Simulation/AttemptPlan.lean) | State-dependent draws, budget-dependent choices, spending and completion costs |
| [Bulletin](../Gamelib/Simulation/Bulletin.lean) | Ordered public notices, game signals with one display batch per input, first batch mismatch and view reconstruction |
| [Checkpoint](../Gamelib/Simulation/Checkpoint.lean) | Selective restoration after accepted inputs, saved state origins and cumulative retry costs |
| [Claims](../Gamelib/Simulation/Claims.lean) | Eligibility, atomic reward bundles, blocked inventory grants, retries and payment receipts |
| [Dialogue](../Gamelib/Simulation/Dialogue.lean) | Typed speakers, message keys, guarded replies, effects and endings |
| [ClockCues](../Gamelib/Simulation/ClockCues.lean) | Countdown, serial and parallel recharge, and bounded resource signals with composable forecasts |
| [Checked](../Gamelib/Simulation/Checked.lean) | Typed refusals, conditional mode changes and replay policies |
| [Recording](../Gamelib/Simulation/Recording.lean) | Timed gameplay inputs, emitted signals, state queries, branching and first failure positions |
| [Dynamics](../Gamelib/Simulation/Dynamics.lean) | State transitions, replay, system composition, projections, event summaries, trace audits, records computed from inputs, final transition inspection and reachability |
| [Equilibrium](../Gamelib/Simulation/Equilibrium.lean) | Best-response vertices for finite two-player games and payoff checks at equilibrium |
| [Exchange](../Gamelib/Simulation/Exchange.lean) | Sequential exchanges, missing ingredients, minimum opening stock and participant submission checks |
| [Milestone](../Gamelib/Simulation/Milestone.lean) | First rewards, re-entry and loss of access at action boundaries |
| [Outbox](../Gamelib/Simulation/Outbox.lean) | FIFO requests, duplicate keys, timeouts and acknowledgements for saved jobs |
| [Policy](../Gamelib/Simulation/Policy.lean) | Finite-horizon optimization, clear rates and balance histories |
| [Reaction](../Gamelib/Simulation/Reaction.lean) | Ordered event delivery, exclusive writes and bounded cascades |
| [ReceiptBook](../Gamelib/Simulation/ReceiptBook.lean) | First accepted results by key, ordered replies, retry handling and merge conflicts |
| [Season](../Gamelib/Simulation/Season.lean) | Play and receipt windows, first valid submissions, grace periods, incremental processing and settlement |
| [Session](../Gamelib/Simulation/Session.lean) | Packet order invariance, rejected turns, replay and checkpoint recovery |
| [SlotBag](../Gamelib/Simulation/SlotBag.lean) | Named slots, per-slot limits, moves, swaps and item conservation across replay |
| [SlotCraft](../Gamelib/Simulation/SlotCraft.lean) | Exact search for legal layouts after crafting, with protected cells and failure diagnostics |
| [StackBag](../Gamelib/Simulation/StackBag.lean) | Slot allocation, per-kind stack limits and capacity after crafting |
| [Standing](../Gamelib/Simulation/Standing.lean) | Relationship axes, per-scene limits, cause history and change reports |
| [StandingIndex](../Gamelib/Simulation/StandingIndex.lean) | Indexed relationship updates, save validation and replay equivalence |
| [StockAttempt](../Gamelib/Simulation/StockAttempt.lean) | Success probabilities, minimum opening stock and grants with fixed refunds, final balances and ticket replay with outcome-specific payouts |
| [Strategy](../Gamelib/Simulation/Strategy.lean) | Nash checks, pure equilibria, interior mixtures and private observations |
| [Workflow](../Gamelib/Simulation/Workflow.lean) | Route selection, retry limits and atomic batches of effects |

### Space modules

| Module | Features |
|---|---|
| [Basic](../Gamelib/Space/Basic.lean) | Rectangle subtraction, grid points, region selection and alignment |
| [CameraRoute](../Gamelib/Space/CameraRoute.lean) | Selected shots, full grids and shortest camera paths with pan, zoom and visibility constraints |
| [CameraShake](../Gamelib/Space/CameraShake.lean) | Signed screen offsets, fixed layers, peak displacement and first radius violation |
| [ShakeTransition](../Gamelib/Space/ShakeTransition.lean) | Panel overlaps, subject windows and map coverage during camera moves with shake |
| [ShakeReview](../Gamelib/Space/ShakeReview.lean) | Movement limits, endpoint errors and continuous visibility with shake on and off |
| [Clearance](../Gamelib/Space/Clearance.lean) | Search for a rectangle that avoids blockers or passes a point test |
| [Framing](../Gamelib/Space/Framing.lean) | Fixed-size camera placement, projection and conflicting screen windows |
| [PixelPath](../Gamelib/Space/PixelPath.lean) | Strictly timed pixel keys, endpoint holds and sparse updates across turns |
| [PixelSlide](../Gamelib/Space/PixelSlide.lean) | Integer positions and sparse absolute-time updates along a straight path |
| [Interpolation](../Gamelib/Space/Interpolation.lean) | Exact overlap intervals for moving and resizing screen rectangles |
| [Navigation](../Gamelib/Space/Navigation.lean) | Finite paths, depth-limited pathfinding, search completeness on closed networks, stimuli, memory, unlock conditions and transition tables |
| [Occlusion](../Gamelib/Space/Occlusion.lean) | Nearest camera origins that keep required subjects clear of screen overlays |
| [Passage](../Gamelib/Space/Passage.lean) | Shortest routes for rectangular footprints with clearance checks along each move |
| [PhasePlan](../Gamelib/Space/PhasePlan.lean) | Grid routes with waiting, periodic layouts and player-triggered changes |
| [Rigid](../Gamelib/Space/Rigid.lean) | Rigid transforms, socket alignment, relative poses, distance preservation, interpolation bounds, closest points and segment clipping against closed boxes |
| [Rotation](../Gamelib/Space/Rotation.lean) | Rational quaternion rotations, composition, inversion and sign-aligned interpolation |
| [Space3](../Gamelib/Space/Space3.lean) | 3D boxes, intersections, contact, penetration and attachment points |
| [Traffic](../Gamelib/Space/Traffic.lean) | Linear obstacle motion, collision times and shortest safe routes |
| [Zoom](../Gamelib/Space/Zoom.lean) | Rational scales, HUD clearance and minimum camera movement across zoom changes |

### Tactic modules

| Module | Features |
|---|---|
| [Tactic](../Gamelib/Tactic.lean), [Attr](../Gamelib/Tactic/Attr.lean) | Named simplification rules for `simp only [game_simps]` |

### Time modules

| Module | Features |
|---|---|
| [Acquisition](../Gamelib/Time/Acquisition.lean) | Loads, releases, initial resources and rolling load budgets |
| [Admission](../Gamelib/Time/Admission.lean) | Maximum number of complete windows in a shared pool, with deadline guarantees |
| [Agenda](../Gamelib/Time/Agenda.lean) | Frozen appointments, directed travel times, priority choices and conflict reports |
| [AgendaPlan](../Gamelib/Time/AgendaPlan.lean) | Mandatory and optional appointments, global cost minimization and minimal conflicts |
| [Allocation](../Gamelib/Time/Allocation.lean) | Optimal task selection and reusable cost and value tradeoffs |
| [BookingIndex](../Gamelib/Time/BookingIndex.lean) | Repeated point queries in booking order and distinct endpoints per pool |
| [BoundedRate](../Gamelib/Time/BoundedRate.lean) | Bounded resource levels under signed rates and resumable updates |
| [Cadence](../Gamelib/Time/Cadence.lean) | Exact delay and period ranges for indexed event deadlines |
| [Capacity](../Gamelib/Time/Capacity.lean) | Load profiles, signed rate totals, peak demand, overload windows and priority admission per resource pool |
| [Channels](../Gamelib/Time/Channels.lean) | Minimum channel assignments for all fixed bookings in a pool |
| [Clock](../Gamelib/Time/Clock.lean) | Independent cursors, pause and resume, loop phase and fades |
| [Coverage](../Gamelib/Time/Coverage.lean) | First uncovered tick across a list of half-open windows |
| [CycleIntersection](../Gamelib/Time/CycleIntersection.lean) | First simultaneous start and recurrence of multiple cycles |
| [Ducking](../Gamelib/Time/Ducking.lean) | Peak attenuation across playback requests and the first tick outside a required range |
| [Fade](../Gamelib/Time/Fade.lean) | Linear gain ramps, matched crossfades and surviving voice levels |
| [GainMix](../Gamelib/Time/GainMix.lean) | Peak combined gain, first budget violation and master volume limits, and slider ranges with per-voice duration requirements |
| [LiveMix](../Gamelib/Time/LiveMix.lean) | Peak gain, first excess and uninterrupted playback under changing volume settings |
| [LoadIndex](../Gamelib/Time/LoadIndex.lean) | Persistent weighted reservations, peak queries and first overloads within a fixed horizon |
| [MixBalance](../Gamelib/Time/MixBalance.lean) | Foreground gain requirements relative to background gain across fades and settings |
| [ParallelRecharge](../Gamelib/Time/ParallelRecharge.lean) | Independent recharge timers, earliest reuse and peak outstanding uses |
| [PausePlan](../Gamelib/Time/PausePlan.lean) | Shared pause windows and indexed lookups for elapsed playback and marker deadlines |
| [Playback](../Gamelib/Time/Playback.lean) | Maximum-value schedules for fixed windows on one resource |
| [PlaybackRate](../Gamelib/Time/PlaybackRate.lean) | Fixed and changing playback speeds, fractional progress and event windows |
| [Preparation](../Gamelib/Time/Preparation.lean) | Shared memory limits during preparation, waiting and playback |
| [Pulse](../Gamelib/Time/Pulse.lean) | First common active tick and simultaneous counts for recurring half-open windows |
| [RateTarget](../Gamelib/Time/RateTarget.lean) | First state matches, inclusive deadlines and cumulative targets under signed rates |
| [Recharge](../Gamelib/Time/Recharge.lean) | Serial recharge, exact wait times, rejected requests and minimum capacity |
| [RechargePeriod](../Gamelib/Time/RechargePeriod.lean) | Exact range of feasible serial and parallel periods for a fixed capacity |
| [RechargeRegions](../Gamelib/Time/RechargeRegions.lean) | Joint feasibility and least-cost changes to period and capacity |
| [RechargeTuning](../Gamelib/Time/RechargeTuning.lean) | Shared periods and capacities for required successes, rejections and first failures |
| [Routing](../Gamelib/Time/Routing.lean) | Eligible channels, stable placement across gaps, fixed pins, conflicts and minimum-cost routing |
| [Runs](../Gamelib/Time/Runs.lean) | Adaptive sampling, interval intersection, coverage gaps, longest runs, onset ticks and rolling counts across layers |
| [SnapshotLog](../Gamelib/Time/SnapshotLog.lean) | Timestamped states, same-tick replacement and event queries across state changes |
| [Schedule](../Gamelib/Time/Schedule.lean) | Half-open windows, periods, scheduling conflicts, rolling quotas, cooldowns and continuous durations |
| [Partition](../Gamelib/Time/Partition.lean) | Half-open windows split at unsorted or repeated cuts |
| [Settings](../Gamelib/Time/Settings.lean) | Combining and compacting timed assignments, absolute-time interval selection and filtering sustained tasks while their clocks advance |
| [Segments](../Gamelib/Time/Segments.lean) | Local booking windows, exit rules and global indices across segments |
| [Spacetime](../Gamelib/Time/Spacetime.lean) | Timestamped events, filtered chronological merges and coordinate transforms |
| [TimedModifier](../Gamelib/Time/TimedModifier.lean) | Overlapping effects, admission logs, replacement, stack limits and first stat violations |
| [TrackBookings](../Gamelib/Time/TrackBookings.lean) | Clip recurring playback to a window and count simultaneous occurrences per bus |
| [TrackPeak](../Gamelib/Time/TrackPeak.lean) | Peak channel demand and first overload for tracks with shared or independent periods |
| [TimeTrial](../Gamelib/Time/TimeTrial.lean) | Ordered gates, lap splits, frozen finish times and personal records |
| [Tracks](../Gamelib/Time/Tracks.lean) | Shared periods, independent first ticks, track conflicts and timed events in a window |
| [Transition](../Gamelib/Time/Transition.lean) | Scene cuts across rolling budgets, cue windows, recurring beats and bounded delays |
| [TrialClock](../Gamelib/Time/TrialClock.lean) | Wall timestamps, overlapping pauses, rewind detection, finish times and snapshot checks against replay |
| [VoiceLimits](../Gamelib/Time/VoiceLimits.lean) | Capacity checks for priority and replacement policies, shared settings and guarantees for larger pools |
| [VoicePlan](../Gamelib/Time/VoicePlan.lean) | Mandatory playback and weighted priority selection across scenes |
| [VoiceStealing](../Gamelib/Time/VoiceStealing.lean) | Sequential arrivals, protected voices, oldest-first replacement within a priority and playback snapshots |
| [Voices](../Gamelib/Time/Voices.lean) | Priority admission, interruption, playback durations and snapshots on a shared bus |
| [WeightedAdmission](../Gamelib/Time/WeightedAdmission.lean) | Maximum total booking score under a fixed channel limit |

### Verification modules

| Module | Features |
|---|---|
| [Activation](../Gamelib/Verification/Activation.lean) | Shortest key sequences, expected actions, state changes, ordered signals, focus destinations, intentional rejections and device coverage across screens |
| [Allocation](../Gamelib/Verification/Allocation.lean) | Conflict-free assignments, backward ranks and exact goal reachability in the last layer of a closed finite network |
| [Ambiguity](../Gamelib/Verification/Ambiguity.lean) | Shortest indistinguishable input lists and uniqueness of successful recordings |
| [AttemptPatch](../Gamelib/Verification/AttemptPatch.lean) | Shortest paths and exact probabilities for changed offers, seeded replay and save compatibility |
| [Assignment](../Gamelib/Verification/Assignment.lean) | All assignment submodules |
| [Assignment.Basic](../Gamelib/Verification/Assignment/Basic.lean) | Pairwise compatibility, row selection and conflict isolation |
| [Assignment.Components](../Gamelib/Verification/Assignment/Components.lean) | Additive optimization across independent groups with a final compatibility check |
| [Assignment.Constraints](../Gamelib/Verification/Assignment/Constraints.lean) | Forced choices, distinct solutions, named restrictions and diagnosis |
| [Assignment.CountAudit](../Gamelib/Verification/Assignment/CountAudit.lean) | Enumerate reachable counts, prune partial selections against required bounds during independent and pairwise audits, or audit a final selection predicate with forbidden counts |
| [Assignment.Impact](../Gamelib/Verification/Assignment/Impact.lean) | Baseline and constrained costs, requests forcing a price increase and conflicts |
| [Assignment.Limits](../Gamelib/Verification/Assignment/Limits.lean) | Budget conflicts and least-cost increases to flexible limits |
| [Assignment.Optimization](../Gamelib/Verification/Assignment/Optimization.lean) | Final predicates, required and forbidden count intervals, count implications from candidate rows, other counts and their complements, cost objectives and hard limits |
| [Assignment.Path](../Gamelib/Verification/Assignment/Path.lean) | Minimum-cost paths through rows with forbidden transitions |
| [Assignment.Shared](../Gamelib/Verification/Assignment/Shared.lean) | Shared resource costs, distinct key limits and keys forced by candidate rows |
| [Balance](../Gamelib/Verification/Balance.lean) | Repeatable gains, startup costs, growth limits and payoff comparisons |
| [Branch](../Gamelib/Verification/Branch.lean) | Peak transition scores, indexed issues through the first rejection, shortest traces to step issues and priority checks for reachable decision rows |
| [CostRoute](../Gamelib/Verification/CostRoute.lean) | Dijkstra search, replay costs and checked lower bounds |
| [Checkpoint](../Gamelib/Verification/Checkpoint.lean) | Shortest retry traces with incorrect saved or retained fields and retained records over searched inputs |
| [Cover](../Gamelib/Verification/Cover.lean) | Rotated footprints, exact covers and inventory packing with optional spare cells |
| [Cues](../Gamelib/Verification/Cues.lean) | Signal positions, feedback diagnostics, live cue windows and recording consistency across inputs |
| [CueWindow](../Gamelib/Verification/CueWindow.lean) | Relative feedback deadlines, ID reuse and bounded window counts |
| [Dialogue](../Gamelib/Verification/Dialogue.lean) | Shortest paths to empty menus, ambiguous replies and missing inputs |
| [DialogueEndings](../Gamelib/Verification/DialogueEndings.lean) | Ending reachability, repeatable choices and shortest and longest conversations |
| [DialogueText](../Gamelib/Verification/DialogueText.lean) | Visible lines, reply labels and state-dependent text budgets |
| [Disclosure](../Gamelib/Verification/Disclosure.lean) | Early reveals, remaining alternatives and conditional probabilities after clues |
| [Economy](../Gamelib/Verification/Economy.lean) | Funded setup paths, unbounded gains and attainable balance ceilings |
| [Flow](../Gamelib/Verification/Flow.lean) | First-match replay, reachable states, duplicate actions, undeclared states and proofs that accepted traces can reach a goal when the stranded list is empty |
| [FlowRepair](../Gamelib/Verification/FlowRepair.lean) | Least-cost additional transitions that preserve accepted traces and restore a route to a goal from every reachable state |
| [FlowRoute](../Gamelib/Verification/FlowRoute.lean) | Shortest destination and trap traces, button availability via `Gamelib.Verification.Observation` and minimal button changes across reachable screens |
| [Generation](../Gamelib/Verification/Generation.lean) | Playable starting states, rejected outcomes and conditional diversity |
| [InputParity](../Gamelib/Verification/InputParity.lean) | Shortest mixed key and click sequences exposing input disagreements, exposed button pixels and substitution of matching inputs |
| [Inquiry](../Gamelib/Verification/Inquiry.lean) | Adaptive question trees with minimum worst-case depth or cost |
| [Inspection](../Gamelib/Verification/Inspection.lean) | Checks on image and mesh measurements |
| [Ledger](../Gamelib/Verification/Ledger.lean) | Ordered exchanges, unexplained item counts and replay balances |
| [LinearTime](../Gamelib/Verification/LinearTime.lean) | LTL counterexamples over finite models with optional fairness assumptions |
| [LoopRoute](../Gamelib/Verification/LoopRoute.lean) | Shortest repeatable input loops and longest consecutive runs of qualifying steps |
| [Markov](../Gamelib/Verification/Markov.lean) | Competing outcomes, first-hit probabilities by deadline, hitting times and stationary distributions |
| [Matching](../Gamelib/Verification/Matching.lean) | Count bounds, pair constraints, minimum-cost assignments and proofs of infeasibility |
| [Migration](../Gamelib/Verification/Migration.lean) | Save conversion, progress checks, continuation replay and chained upgrades |
| [Modal](../Gamelib/Verification/Modal.lean) | Focus paths, opposite key checks, shortest nesting overflows and proofs of repeatable caller growth |
| [Model](../Gamelib/Verification/Model.lean) | CTL on finite graphs, LTL and fairness on repeating traces, inductive safety certificates |
| [VariantBudget](../Gamelib/Verification/VariantBudget.lean) | Live variant strategies with cumulative visit and transition costs |
| [VariantCost](../Gamelib/Verification/VariantCost.lean) | Minimum-cost sequences of variants with required endings |
| [VariantStrategy](../Gamelib/Verification/VariantStrategy.lean) | Opening variants and live responses to every playable branch |
| [VariantPlan](../Gamelib/Verification/VariantPlan.lean) | Allowed variant sequences, surviving choices and shortest conflicting recordings |
| [Mounts](../Gamelib/Verification/Mounts.lean) | State-specific assembly rules, complete reports and shortest failing mount transitions |
| [MountWaivers](../Gamelib/Verification/MountWaivers.lean) | Shared exceptions across listed or reachable states and transition reports |
| [Observation](../Gamelib/Verification/Observation.lean) | Shortest input failures with fixed or state-dependent attempts, preceding states and final responses, search equivalence across diagnostic types, button availability and differences in states or events |
| [Orbit](../Gamelib/Verification/Orbit.lean) | First repeat, stop reason and periodicity for deterministic transitions |
| [Production](../Gamelib/Verification/Production.lean) | Minimal grants, shortest crafting plans, production cycles and inventory bounds |
| [Progress](../Gamelib/Verification/Progress.lean) | Proofs of finite paths from reachable states to a goal |
| [Reachability](../Gamelib/Verification/Reachability.lean) | Input covers, shortest routes and endpoint diagnostics with fixed or state-dependent choices, maximum state values, depth certificates and witness exclusion by path length |
| [RecipeCost](../Gamelib/Verification/RecipeCost.lean) | Sequential recipe costs, inclusive budgets and global cost bounds |
| [Recovery](../Gamelib/Verification/Recovery.lean) | Closed traps, conditional recovery, minimum escape distances and recovery inputs |
| [Recurrence](../Gamelib/Verification/Recurrence.lean) | Rank certificates that exclude infinite counterexamples |
| [Relocation](../Gamelib/Verification/Relocation.lean) | Ordered subtree moves, grants, consumption, roster changes and item balances |
| [Repair](../Gamelib/Verification/Repair.lean) | Required requests, weighted preferences and a proof of minimum cost |
| [Replay](../Gamelib/Verification/Replay.lean) | Proofs that finite loop evaluation agrees with infinite runs at every time |
| [ReplayAudit](../Gamelib/Verification/ReplayAudit.lean) | Opening conditions, ordered transition errors, shortest matching failures and list and hash comparisons of snapshot errors by key with original records |
| [Residency](../Gamelib/Verification/Residency.lean) | Peak memory, cumulative usage, loading costs, transition conflicts and weighted preferences |
| [Response](../Gamelib/Verification/Response.lean) | Online controller synthesis, safe state sets and inconclusive searches |
| [Rig](../Gamelib/Verification/Rig.lean) | Skeleton, skin, animation clip and keyframe checks |
| [Save](../Gamelib/Verification/Save.lean) | Save restoration, encoding collisions and replay after conversion |
| [Search](../Gamelib/Verification/Search.lean) | Shared inputs, bounded counterexamples, state checks and contract failures |
| [SignalRoute](../Gamelib/Verification/SignalRoute.lean) | Shortest inputs matching an exact signal sequence and final state condition |
| [StateSet](../Gamelib/Verification/StateSet.lean) | State membership and minimum input counts for bounded and exhaustive searches |
| [Stream](../Gamelib/Verification/Stream.lean) | LTL semantics on infinite runs and consistent temporal annotations |
| [TableAudit](../Gamelib/Verification/TableAudit.lean) | Exact table comparison and evidence for the first rejected row or a missing key |
| [Temporal](../Gamelib/Verification/Temporal.lean) | Response deadlines and progress on every path |
| [Tradeoffs](../Gamelib/Verification/Tradeoffs.lean) | Pareto frontiers of replayable paths and optimal choices under changing budgets |
| [Witness](../Gamelib/Verification/Witness.lean) | Shortest paths, closed traps and infinite goal avoidance |

## API behavior and limits

`Gamelib.Space.Navigation` now defines `PathTo` and `PathTo.stays`. The existing `Gamelib.Verification.Progress` import still exposes both. For a network closed over a finite list of nodes containing the start, `Network.mem_unreachable` characterizes missing targets at a search limit equal to the list length. For a first-match transition table, `Transitions.stranded_eq_nil_iff` proves that every reachable state has a path to some goal exactly when the audit reports no stranded states. See the [cave example](../manual/Guide/Planning.lean).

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

Use `Panel.diagnoseMixedMismatch` with `Panel.pointerInputs` or `RegionPanel.pointerInputs` to search all viewport clicks and the listed keys. The setup can alternate devices. The destination checks use only the specified key and click pairs. See the [mixed dialog example](../manual/Guide/Controls.lean).

Use `Panel.firstHitIssue` with `System.findStateIssue` to check every exposed pixel of the focused widget. Supply a hit cover for the destination controls and another for setup. A required key with no exposed click produces `.noHit`. An exposed but unbound pixel produces `.mismatch`. See the [button edge example](../manual/Guide/Controls.lean).

For other state diagnostics, combine `PanelInput.choices` with `System.findStateIssue`. Apply `Panel.HitCover.mixed` to obtain a `System.InputCover` for the mixed controller. Its `replay` theorem preserves length, rejection, final state and signals. Its `findStateIssue_sound` theorem extends shortest routes and exclusion bounds to the covered inputs. A `Panel.PointerCover` alone need only preserve action bindings. Mixed replay also depends on which widget receives the click.

- `Network.distance` includes paths whose length equals the limit. A result of `none` rules out paths within that limit. For multiple destinations, `Network.unreachable` runs one breadth-first search and returns the destinations it missed in input order, including duplicates.
- `Transitions.network` includes every declared edge. If several rows match the same state and action, `Transitions.step` executes the first. Use `Transitions.effective` to follow the first matching row for each action. The theorem `mem_effective` connects each edge to a successful `step`. In `Transitions.audit`, undeclared nodes still participate in the search. A stranded node must be reachable from the start and have no path to any goal.
- If any operation in `Effect.batch` fails, the batch discards all changes and events. If the selected route's effect fails, `Workflow.dispatch` stops without trying the next route.

### Economy and timing

`Gamelib.Core.FirstHit` imports `Gamelib.Core.Threshold` for minimum draw counts. Use `FirstHit.Streak` for a schedule that resets after each reward and forces a hit on the draw after the last miss. See the [repeated reward example](../manual/Guide/Finite.lean). `FirstHit.draw` stops at the first hit or exhaustion. Use `FirstHit.Streak.rewards` to record each item, including misses, and `Guaranteed.check` to validate the weighted table used after the miss limit. The [inventory example](../manual/Guide/Finite.lean) distinguishes a guaranteed reward class from a specific item.

Use `FirstHit.runUntil` to retain elapsed steps and the state at first success or timeout. The goal test includes step zero and the deadline. `FirstHit.minimumDeadline` searches through a supplied cap for the earliest step meeting a probability threshold. Compiled `FirstHit.reached` and `FirstHit.minimumDeadline` merge completed runs into one outcome. The deadline search reuses the remaining states at each step. Lean checks both implementations against the definitions based on `runUntil`. `Gamelib.Verification.Markov` imports `Gamelib.Core.FirstHit` for `Chain.within_eq_reached`, which relates the two deadline calculations.

Use `FirstHit.Streak.RewardPolicy` when inventory changes the ordinary or guaranteed table. The miss limit stays fixed. `RewardPolicy.chance_one` bounds the draws needed for a hit count. Use `RewardPolicy.preserves` for collection rules such as receiving a particular item at most once.

- Pass signed changes to `Budget.required` in settlement order. The opening balance and every intermediate balance must stay nonnegative. The model assumes no overdraft, interest or storage cap.
- `Growth.value` starts at index zero. After the opening list, the first value is the base, followed by the base times successive powers of the factor. `Ramp.sample` uses exact rational time and holds the endpoints outside the interpolation interval.
- Start `Retry.next` at attempt one. A failure below the limit repeats the stage. Success or exhaustion advances to the next stage at attempt one, or returns `none` at the end.
- `Quota.violations` reports zero-based starts of overlapping blocks of a fixed number of observations. Use `Quota.blocks` for disjoint blocks starting at index zero. A short trace has no complete block. `Timeline.debounce` sorts by time and keeps the first event per key. The next event qualifies at the exact cooldown boundary. Suppressed events leave the boundary unchanged.

### Feedback and presentation

Use `Panel.diagnoseKeyMismatchBy` to compare a controller activation with the expected game response. The callback receives the action and the change for that press. Include the action to catch swapped bindings and the ordered signal list to catch missing or reordered cues. The search depth counts setup keys. See the [sound preview example](../manual/Guide/Controls.lean).

`Gamelib.Presentation.Lifecycle` imports `Gamelib.Presentation.CueIndex` for the asset index. Use `Presentation.prepare` once per design to share it across transitions. The direct checks still work without an order on asset IDs.

Use `Panel.diagnoseClickMismatch` for expectations at specific pointer coordinates. It compares widget IDs and actions even when they produce identical game changes. A pointer cover extends the shortest setup guarantee to all viewport coordinates for the chosen controls. Destination checks cover only the listed inputs. See the [chest example](../manual/Guide/Controls.lean).

For a closed recording, `CuePlan.issues` reports unfinished observation windows, invalid variants, count errors and unexpected outputs. See [presentation checks](../manual/Guide/Systems.lean).

Use a distinct trigger ID for each occurrence. `CueRule.satisfied` counts events that match the trigger, channel, asset list and inclusive delay range. Check the full response window before interpreting a missing cue. Other events do not affect the count. Use `Catalog.issue` to catch missing IDs, duplicate IDs and unsupported channels.

`CueRule.conflicts` detects a minimum count above the cap of a rule covering the same trigger and channel, a superset of the variants and a containing delay range. The theorem `incompatible` proves that such a pair cannot share a satisfying trace. A negative result leaves other causes of inconsistency open.

Use `Audio.spatial` to scale clip gain by distance. `DistanceGain` interpolates in squared distance between two radii. `SpatialAudio.peak` returns the peak multiplier and a time that attains it for a linear joint slide. The [tram example](../manual/Guide/Audio.lean) applies the multiplier to the clip before mixing.

`Gamelib.Presentation.SpatialAudio` imports `Gamelib.Time.Schedule` for `SpatialAudio.gainWindow`. The result uses playback ticks with an exclusive stop. Compare the distance multiplier against a level before applying clip gain. Use strict comparison at zero to exclude silence. See the [tram cue example](../manual/Guide/Audio.lean).

`Gamelib.Space.Rigid` imports `Gamelib.Core.LinearLimit` for `Box3.clipSegment`. `SpatialAudio.through` multiplies distance gain by the transmission of each world-space box that intersects the direct path. A single touching point counts. Repeated entries stack. See the [door example](../manual/Guide/Audio.lean).

`SpatialAudio.stereo` splits the attenuated multiplier along the listener’s local X axis. Positive offsets pan right. The channels sum to the mono multiplier. Set `StereoPan.width` to the lateral distance at which a single channel receives the full signal. See the [listener rotation example](../manual/Guide/Audio.lean).

`Gamelib.Presentation.SpatialAudio` uses `Gamelib.Core.Threshold` for `SoundTravel.delay`. Supply distance per tick and a nonnegative offset from the listening point to each ear. `SpatialAudio.arrivals` returns absolute ticks for the direct path with both poses fixed at emission, independently of attenuation. See the [chime example](../manual/Guide/Audio.lean).

`Gamelib.Space.Rigid` and `Gamelib.Presentation.SpatialAudio` import `Gamelib.Core.Quadratic` for closest points and wave arrival times. `SoundTravel.movingDelay` returns an elapsed tick and a rational time in range. `SpatialAudio.movingArrivals` takes a world-space listener velocity and returns absolute ticks for each ear through an inclusive elapsed deadline. See the [moving listener example](../manual/Guide/Audio.lean).

Use one time unit for `Audio.loopFits` and supply an exclusive loop end. For a full clip, `Animation.fits` requires a first key at zero and strictly increasing times below the duration. `Animation.pulses` counts entries into a pose condition in frame order. For `textFits`, choose a measurement function that matches the budget. `String.length` counts Unicode code points.

### Asset checks

Use `LinkRule` to constrain the number of sources and targets and check every linked target. Use `Assembly.mount` to bind a path to a checked payload after validating the entire assembly. See [link checks](../manual/Guide/Assets.lean).

Use `MountContact` to constrain the gap between two model points under one root. `Assembly.firstContactIssue` reports the first failing sample in list order. The maximum gap includes equality. Separation reports use squared distance. Changing the root pose preserves the result. See the [crate example](../manual/Guide/Assets.lean).

For fixed local orientations and linearly moving sockets and pivots, `Assembly.slideContact_iff` reduces the contact check to the two endpoints. Every `JointSlide` uses the same rational fraction between zero and one. A rotating joint can violate the gap between passing endpoints. See the [rail example](../manual/Guide/Assets.lean).

Use `Assembly.closestSlide` to find the minimum squared gap and its fraction of the segment. The measurement ignores `MountContact.maxGap`. `Assembly.closestSlide_contact_iff` checks whether the points come within that limit at least once. See the [sensor example](../manual/Guide/Assets.lean).

`Gamelib.Presentation.Placement` imports `Gamelib.Core.Threshold` for `Assembly.slideContactTicks`. Two binary searches find the inclusive range of matching ticks. A zero-duration slide tests only its start. A valid slide can touch between ticks and return `.ok none`. See the [beacon example](../manual/Guide/Assets.lean).

`Assembly.slideDistanceTicks` accepts a test on squared distance and a proof that smaller distances also pass. It uses the mount paths and local points and ignores the contact limit. The returned tick range includes both endpoints.

Use `Assembly.firstSlideContact` to trigger once on the earliest tick that includes contact, even if the points separate before the tick ends. The returned fraction gives a time in contact within that tick. Initial contact belongs to tick zero. Later ticks exclude their starting boundary. See the [gate example](../manual/Guide/Assets.lean).

Read asset files in your project and pass measurements to `Inspection`. The results apply only to the values you supply.

- `Assembly.issues` reports the first cycle it finds. For `1 → 2 → 3 → 2`, the cycle is `[2, 3, 2]`.
- `ImageFacts.consistent` checks that the visible region fits inside the image and that the visible pixel count fits the region. The dominant color count must be at most the opaque pixel count, which must be at most the visible pixel count. `transparentMargin` and `color` reject inconsistent measurements. `dimensions` compares width and height alone.
- `RigFacts.skin` rejects invalid weights, empty skeletons, duplicate names, missing parents and cycles. You can list parents and children in either order.
- `RigFacts.motion` compares key times across tracks that change. Each list must contain at least two times in nondecreasing order. The final time must fall within the clip duration. Rounding to milliseconds can give two keys the same time.
