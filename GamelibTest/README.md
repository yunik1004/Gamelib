# Gamelib regression tests

Run `lake test` from the Gamelib repository root to build the library and run the suite. Use `lake build` to build the library alone. Both commands treat Lean warnings as errors.

The `GamelibTest.+` pattern in the [Lake configuration](../lakefile.toml) includes Lean files in subdirectories. Lake reuses cached builds for unchanged modules.

To check just the navigation tests, specify the module name.

```sh
lake build GamelibTest.Navigation
```

| Coverage | Test module |
|---|---|
| Multi-stat choices, tied and dominated outcomes, three criteria, exact spending, 1,792 exhaustive comparisons, 4,096 incomparable pairs and a 500-stage budget | [ModifierFrontier](ModifierFrontier.lean) |
| Conditional bonuses, unreachable targets, before and after checks, 625 comparisons with exhaustive budgeted paths and a 500-stage capped stat | [ConditionalModifier](ConditionalModifier.lean) |
| Recovery, depletion, equal limits, 5,103 interval totals and 5,832 first crossings against per-tick clipping | [BoundedRate](BoundedRate.lean) |
| Cumulative targets, signed rates, fractional thresholds, long waits and 8,748 comparisons with tick sums | [RateTarget](RateTarget.lean) |
| Shared appointments, fixed history, directed travel, duplicate IDs and 2,430 comparisons with the nearest legal start | [Agenda](Agenda.lean) |
| Empty rows, interleaved groups, indirect conflicts and 1,536 comparisons with asymmetric compatibility tables | [AssignmentComponents](AssignmentComponents.lean) |
| Required visits, frozen history, cancellation prices, conflict isolation 100 interleaved bookings and both optimizers against 4,096 enumerated timetables | [AgendaPlan](AgendaPlan.lean) |
| Temporary effects, replacement, stack limits, rate totals, uptime, distant expiries, 972 tick simulations, 1,024 mixed admission logs and plan comparisons, 2,048 stack limits with peak request indices, 20,001 ordered bookings and queries across 5,000 staggered effects | [TimedModifier](TimedModifier.lean) |
| Modifier order, signed rounding, caps, invalid tables, 512 independent and 3,584 budgeted comparisons with exhaustive enumeration, gated bonuses, final conditions and 1,000 binary choices | [Modifier](Modifier.lean) |
| Shared periods and track conflicts across 2,401 plans, 3,456 playback windows, 1,568 channel allocations with overlapping clips, peak and first demand thresholds on 980 shared-period and 2,304 mixed-period schedules, 4,096 cycle intersections, 6,125 recurring window pairs, 384 partial overlap schedules, duplicate keys, ties and late playback | [Cadence](Cadence.lean) |
| Axis calibration across 7,200 samples, 19,200 radial checks, 103,424 direction checks, margin ranges, conflicting recordings, ties, switches and repeat timing, 6,561 direction sequences, release order, duplicate keys, cancellation, held repeats and double taps | [Analog](Analog.lean) |
| Action deadlines, overflow, cancellation, duplicate requests, blocked actions and 3,750 buffer comparisons across capacities and retry times, 20,736 comparisons of tuning ranges against per-input snapshots and 576 pairs of labeled profiles checked against replay | [Buffer](Buffer.lean) |
| Single and double taps, pending deadlines, overlapping keys, hold ordering, cancellation, 100,000 consecutive ticks, 7,776 compacted replays, 12,288 key projections with pending deadlines, 3,072 four-tap sequences with and without extra ticks, 2,400 timing fits and 1,728 three-group recordings checked against replay for exact timestamps and final state, plus 15,625 press duration and gap combinations | [DoubleTap](DoubleTap.lean) |
| Overlapping keys, tied deadlines, missing and extra signals, invalid tracks, conflicting deadlines and 1,024 two-key recordings in both orders, 64 staggered tracks with 2,048 groups and 4,096 repeated lookups | [DoubleTapTracks](DoubleTapTracks.lean) |
| Tap and hold boundaries, simultaneous keys, duplicate edges, cancellation, late updates, menu rejection, 3,888 key projections across 1,296 recordings, 1,225 deadline pairs checked by exhaustive search, 26,880 timing constraints checked against replay and 2,400 comparisons between per-tick and batched input | [Hold](Hold.lean) |
| All 32,768 line acceptance patterns on five tokens, 6,144 width comparisons and shared box limits | [Wrapping](Wrapping.lean) |
| Conditional dialogue, repeated visits, hidden replies, rollback and missing menu inputs | [Dialogue](Dialogue.lean) |
| Ending reachability, optional cycles, 4,096 single-ending graphs and 256 graphs with two endings | [DialogueEndings](DialogueEndings.lean) |
| Hidden labels, conflicting replies, missing translations, variable substitution and display limits on revisits | [DialogueText](DialogueText.lean) |
| Translation coverage on 81 tables, reordered slots, empty samples, substitution and display limits | [Localization](Localization.lean) |
| Shared tools, setup recipes, 1,024 production audits, 4,096 crafting goals, 16,384 grant budgets and 49,152 budget and step limit combinations, and 64 price tables checked across seven deadlines | [Production](Production.lean) |
| Settlement order, unlock fees, maximum balances and 1,875 two-state cash audits | [Economy](Economy.lean) |
| Entry and exit routes across 64 focus tables, finite and unbounded nesting, shortest overflows, stack-clearing and balanced loops, and 100 repetitions of a growing loop | [Modal](Modal.lean) |
| Conditional dialogue replies, missing keys, focus restoration, direct shortcuts, shortest action sequences and 625 two-key bindings | [Activation](Activation.lean) |
| Conflicts, locks and minimum changes on 1,728 slot combinations, plus 6,912 restricted key sets | [Rebinding](Rebinding.lean) |
| Context changes, unmapped inputs, replay extension, 4,096 transition and eligibility combinations and a 10,000-step translation | [Remap](Remap.lean) |
| 10,000-step replay migration and shortest lost actions across 81 games and 16 layouts | [Keymap](Keymap.lean) |
| Shortest blocked recordings, online responses and forcing inputs over 729 policies, 2,916 controller synthesis cases, repeated presses and cumulative budgets | [InputPolicy](InputPolicy.lean) |
| Scheduled text, 784 comparisons with tick sampling, overlapping ramps, a trillion-tick endpoint and per-widget failures | [TextFade](TextFade.lean) |
| Layer order, occlusion, 3,750 comparisons with tick sampling and a trillion-tick fade | [LightLayer](LightLayer.lean) |
| All 256 sRGB channel codes, contrast thresholds, opacity choices, 2,916 opaque and 2,500 translucent grid cases, fade boundaries and a state-dependent HUD failure | [Contrast](Contrast.lean) |
| Shared roles, self-comparisons, missing choices, unresolved colors and 1,728 themes with per-color prices, weighted repairs, edit counts and conflict diagnoses checked by enumeration | [Palette](Palette.lean) |
| Fixed overlays across screen edges, companion frames, large offsets and 11,025 comparisons with exhaustive two-axis searches | [ScrollClear](ScrollClear.lean) |
| Preview expiry, cancellation, failed saves, retries, 3,630 timing cases and 150 queued replies across dialog IDs | [EditPreview](EditPreview.lean) |
| Cross-tab editing, validation, discard prompts, retries, stale acknowledgements and the first rejected event at every split of 4,096 four-event logs | [EditSession](EditSession.lean) |
| Focus restoration behind a footer, missing targets, companion overflow, initial failures, restricted keys and depth cutoffs | [FocusScroll](FocusScroll.lean) |
| Bounded scroll motion, clamped starts, zero speed and 5,760 comparisons with tick-by-tick reachability | [ScrollMotion](ScrollMotion.lean) |
| Interrupted scrolls, rejected keys, deadline recovery, shortest misses and 3,125 comparisons with prefix replays | [ScrollReplay](ScrollReplay.lean) |
| Nonmonotone scroll deadlines, incompatible recordings, quadrillion-pixel trips, repeated interruptions, resizing, fixed overlays and 13,320 comparisons with exhaustive speed searches | [ScrollTuning](ScrollTuning.lean) |
| Focus scrolling, clipping, disabled overlays, translated clicks and 15,120 comparisons with all legal vertical offsets | [Scroll](Scroll.lean) |
| Page boundaries, wraparound, short final pages, duplicate rows, 6,000 comparisons with direct stack placement and 5,832 ID lookups against page scans | [Pagination](Pagination.lean) |
| Asymmetric insets, offset viewports, alignment, exact minimum dimensions, visible controls outside safe margins and 23,232 comparisons against all permitted stack gaps | [Layout](Layout.lean) |
| Controller replay, nested dialogs, caller restoration, blocked moves, lost focus and required keys | [Focus](Focus.lean) |
| Missing roots and parents, optional branches, a 24-endpoint chain and 48 independent paths under a slot limit | [HierarchyPaths](HierarchyPaths.lean) |
| Nested asset instances, mixed group, count and budget conflicts across 32 label sets in both orders, 729 comparisons of assembly repairs against all shade pairs, 972 rebuilds ranked by preference penalty then edit cost, shared catalog IDs and per-instance details, 1,896 comparisons of early and final group checks including different paths to the same instance, changed source data, incorrect links, 48 optional paths under compatibility limits, three-way color conflicts, layout ties and fallback, 672 nested selections and rebuilds with shared budgets, counts and final checks, 128 subsets of a binary tree, a reversed chain of depth 32, 100 weighted rebuilds and 512 replacement versus removal comparisons | [Hierarchy](Hierarchy.lean) |
| Fixed fees, block boundaries and 2,000 comparisons with per-unit tier prices | [Charge](Charge.lean) |
| Price changes and minimal request sets against full optimization in 640 cases, early exit for conflicts and price increases across 40 slots, optimal binding uniqueness, all optimal IDs per slot, per-ID costs, ties and complete assemblies for three slots across 2,048 selections, repeated keys, missing slots, first minimum in candidate order across 6,561 cost tables, linear and nonlinear budget repairs across 729 combinations of fixed, flexible and omitted limits, budget conflicts across 320 combinations of labels and required counts, simultaneous limits, combined slot prices, shared resource costs, per-unit penalties and ties across 2,048 cases, minimum penalty across 729 combinations of required, optional and omitted counts, count conflicts across 64 rule sets, 2,048 quota searches with and without pruning against ordered triples, forced counts and distinct resource bounds across 64 slots, weighted rule repair across 8,192 cases, conflicts across 64 request sets in both slot orders, catalog feasibility, directed relations, viable IDs, conflicts, least-cost choices and mounted paths across all 512 three-slot eligibility masks | [Selection](Selection.lean) |
| Link counts, checked mounts, shared parts, slot restrictions, visual rules and ordered comparisons across paths | [Relations](Relations.lean) |
| 1,008 full timelines, simultaneous errors, 1,280 filtered searches, first stops across 2,032 recordings and checks, opening errors, rejection, priority on ties and shortest combined failures across 256 check pairs | [ReplayAudit](ReplayAudit.lean) |
| Repeatable loops, longest consecutive runs, a 40-step run at discovery depth one, cycles beside infinite branches and 324 comparisons at each of two discovery depths and 972 consecutive input cap checks | [LoopRoute](LoopRoute.lean) |
| Item count mismatches, ordered grants and costs, rejected actions, 1,280 transfers and 1,024 signed balance comparisons | [Ledger](Ledger.lean) |
| 576 loadout order pairs, joins, departures, ordered grants, consumption, nonempty containers, handoffs, nested moves, missing parents, occupied slots, recursive moves and lost contents | [Relocation](Relocation.lean) |
| Shared exceptions across explicit and reachable states, summary comparisons across 648 inputs per plan, 8,192 states with 256 copies of one exception, a blocked review after 8,192 repeated states, limited input coverage, preserved transition comparisons and shortest audit differences across 64 pairs of exception lists | [MountWaivers](MountWaivers.lean) |
| Incorrect destination slots, silent handoffs, incorrect recipients, missing owners, nested duplicates, shared attachments, invalid snapshots and 216 tint and slot combinations | [Mounts](Mounts.lean) |
| Composed requirements, empty history samples and coverage proofs | [Specification](Specification.lean) |
| Camera anchors, map edges, screen windows, projection, conflicting subjects and 8,100 placements compared with every legal origin, all 512 HUD masks at nine preferred origins and a large map | [Framing](Framing.lean) |
| Fractional camera origins, partial pixel occlusion, scale ties, empty choices, 336 horizontal placements, 8,192 tracking cases and 1,728 movement limits checked against exhaustive search | [Zoom](Zoom.lean) |
| HUD crossings, zoom changes, grazing edges, brief overlaps and 5,103 interior samples compared with integer rectangles | [Interpolation](Interpolation.lean) |
| Camera detours, invalid endpoints, pan and zoom limits, depth cutoffs, fractional steps across zoom grids, local searches on a billion-unit screen, valid grid origins and shortest paths for all 512 HUD masks on a 3×3 screen | [CameraRoute](CameraRoute.lean) |
| First failing pixels for 512 masks, clipped and repeated boundaries, empty views, fixed and maximum-scale point and region searches against all origins in 12,800 cases each, partially hidden controls and all 512 unit-blocker arrangements on a three-by-three grid | [Clearance](Clearance.lean) |
| Doorway clearance, long moves and four footprints across 512 wall layouts | [Passage](Passage.lean) |
| Door timing, pressure plates and all 512 three-turn layouts of a three-cell corridor | [PhasePlan](PhasePlan.lean) |
| Mid-turn crossings, safe detours and 6,561 pairs of linear translations | [Traffic](Traffic.lean) |
| Shared memory, reloads, releases, rolling budgets and earliest peaks. Compare 512 assignment masks, 560 scene splits, 1,170 single-budget transitions, 676 joint searches and 845 weighted choices and their time and cost tradeoffs with exhaustive scans, including removal of each reported conflict item | [Residency](Residency.lean) |
| First failed cuts, delay tolerance and longest passing windows across every eight-tick pattern. Beat alignment against 256 cycle pairs over seven search ranges and 4,032 preparation plans against exhaustive enumeration. Minimum waits and five waiting limits across 1,024 variable-duration cases. Storage and waiting constraints in 4,096 exhaustive comparisons. Shared memory across three phases against direct simulation in 3,840 cases and minimum budgets in 768 cases. Earliest peak ticks across all allowed durations, ties and duplicate keys | [Transition](Transition.lean) |
| Overlapping and adjacent effects, simultaneous starts, trillion-tick gaps and 729 schedules across seven widths and four limits | [Runs](Runs.lean) |
| Signed rate totals across 441 intervals, indexed tasks, boundary order and load profiles on 256 calendars, peak ties, split window reports and weighted admission | [Capacity](Capacity.lean) |
| Ducking after voice stealing, 392 fixed attack cases, overlapping ramps, 22,680 tick scans for both minimum and maximum attenuation and a two-trillion-tick window | [Ducking](Ducking.lean) |
| Matched crossfades, interrupted playback, adjacent windows, 800 ramp combinations, 2,688 inclusive and strict threshold cases and minimum voice counts | [Fade](Fade.lean) |
| Playback through scene transitions, invalid start indices and 800 combinations of local windows, offsets and exit rules | [Segments](Segments.lean) |
| Priority selection across scenes, impossible minimums, zero frequency and 400 combinations of requirements and frequencies in both scene orders | [VoicePlan](VoicePlan.lean) |
| Simultaneous starts, repeated clips, playback durations, first loss, peak demand, 4,096 reverse-ordered bookings, 6,912 tick-by-tick checks, 6,912 weighted priority comparisons and 13,824 minimum playback scenarios | [Voices](Voices.lean) |
| Gain thresholds, interrupted speech, 2,160 timing comparisons and 1,120 joint playback and caption searches | [CaptionGain](CaptionGain.lean) |
| Reading time during fades, full-slot line demand, shared language schedules, 135 fixed and minimum width comparisons for clipped fades, 864 endpoint rule comparisons, all six input orders on a crowded panel with billion-tick margins and 6,000 comparisons of ramp budgets with tick sampling | [CaptionFade](CaptionFade.lean) |
| Generated caption timing, reading deficits, panel collisions, 400-row prefixes, overlapping reading windows across locales, billion-tick timing ranges, unsorted cues, 2,560 single-window comparisons, 720 joint timing searches, 288 shared width searches and 180 synchronized timing searches across locales | [CaptionTiming](CaptionTiming.lean) |
| Caption gaps, early and lingering rows, rejected requests, repeated clips and 20,250 window coverage checks and 4,096 reverse-ordered captions | [Captions](Captions.lean) |
| Localized caption timing, missing messages, unbound slots, font metrics, shared panel width, repeated locales, substitutions at original times and translated fades at adjusted times | [CaptionLocale](CaptionLocale.lean) |
| Reading times, illegal line breaks, simultaneous captions and 250 panel width comparisons | [CaptionPanel](CaptionPanel.lean) |
| Optimal selections, lower budgets and exact ties across 9,072 exhaustive comparisons | [Allocation](Allocation.lean) |
| Fixed slot limits, finish ties, duplicate requests, 6,480 exhaustive comparisons and 10,000 staggered windows | [Admission](Admission.lean) |
| Chronological playback, adjacent clips and exhaustive subsets on 1,296 schedules | [Playback](Playback.lean) |
| Weighted channel pools, signed scores, duplicate windows, adjacent bursts and 5,184 comparisons against exhaustive subsets | [WeightedAdmission](WeightedAdmission.lean) |
| Minimum channel counts, duplicate bookings, dense overlaps and channel reuse | [Channels](Channels.lean) |
| Required and weighted requests, 1,280 exhaustive comparisons at four budgets each, 512 repeated preferences against one conflicting request and 10,000 compatible preferences | [Repair](Repair.lean) |
| Forced choices, uniqueness by key and 12,288 pin combinations plus 12,288 weighted requests with budgets across 768 routing cases | [Routing](Routing.lean) |
| Lower and upper counts, alternating paths and exhaustive comparison on 2,304 instances and 36,864 cases comparing feasibility, minimum costs and tie order with and without prefix bounds | [Matching](Matching.lean) |
| Simultaneous triggers with separate timing groups and excluded rules. Signed channel offsets in both directions across 576 cases. Group timing against the earliest and latest of three starts in 1,296 cases. Minimizing the largest timing change, total ticks and directional costs with linear, fixed and block prices across six owner orders for 4,096 budget cases and 256 offset sets, least-cost assignments among ties for the smallest maximum change, itemized costs and repaired timings under endpoint limits, repairs and one-tick reductions after removing each conflicting offset, endpoint changes against all cue pairs in 5,184 cases, pruning with 48 independently assignable cues, timing conflicts, signed offsets, alternate owners, incomplete recordings, late duplicates, overlapping windows, forbidden cues and invalid bindings | [CuePlan](CuePlan.lean) |
| Pivoting, multiple right-hand sides, malformed matrices and singular systems | [Linear](Linear.lean) |
| Unequal supports, three-way cycles and 4,096 binary-payoff games | [Equilibrium](Equilibrium.lean) |
| Shortest trap paths, invalid witnesses and goal avoidance on 512 graphs | [Witness](Witness.lean) |
| Fairness, rank certificates, budgets, all three-state graphs and replay against CTL at every loop position | [LinearTime](LinearTime.lean) |
| Hidden appointments, notice order, stale values, rejected inputs and public view reconstruction across 19,683 two-step runs | [Bulletin](Bulletin.lean) |
| Locked, blocked and duplicate claims, retained eligibility and 3,125 five-action inventory traces | [Claims](Claims.lean) |
| First rewards, saved keys, re-entry, simultaneous changes, rejection and original events across 3,125 five-action traces | [Milestone](Milestone.lean) |
| Directed relationships, independent axes, one report per changed key and 24,576 combinations of scene, history and initial level | [Standing](Standing.lean) |
| Missing, extra, duplicate and changed rows in 3,906 lists, plus restoration from reordered relationship saves | [TableAudit](TableAudit.lean) |
| Invalid relationship saves, silent changes, every save point in 1,296 four-scene traces and a 20,000-scene replay | [StandingIndex](StandingIndex.lean) |
| Cascades, write conflicts, rollback, repeated completion and event limits | [Reaction](Reaction.lean) |
| CTL against forward expansion on 512 graphs, infinite traces, fairness and safety | [Model](Model.lean) |
| Pure and mixed equilibria, payoff gaps and observation-dependent choices | [Strategy](Strategy.lean) |
| Competing outcomes on 343 chains, deadline probabilities, conditional times, traps and periodic chains | [Markov](Markov.lean) |
| Softlocks, rejection reasons and diversity with repeated signatures | [Generation](Generation.lean) |
| Selective pause, loop wraparound, resume, fades, 4,096 pause schedules and 10,001 indexed queries over 50,000 windows | [Clocks](Clocks.lean) |
| First rejection diagnostics for 7,056 period and capacity pairs, 128 cost comparisons, 6,400 capacity checks against first rejections, period limits for 480 input combinations, divergent rejections, 7,200 comparisons per mode with reference timers and 100,000-request traces | [Recharge](Recharge.lean) |
| Mixed charts, invalid row indices, fractional BPM, signed origins, unsampled targets, press boundaries, 7,200 constant-tempo checks and 5,001 ticks across two tempo changes | [Rhythm](Rhythm.lean) |
| Tap planning, closed rest boundaries, overlapping prompts, reversed chains with trillion-tick gaps, replay comparisons on 972 charts, 2,916 spacing checks, 3,456 hold and recovery checks against exhaustive tap choices, 2,000 presses grouped by key with a failure at row 4,000, a blocked tick in a 10,000-press chart, 256 interleaved charts and a conflict after 100 independent keys | [TapPlan](TapPlan.lean) |
| Replay of simultaneous and out-of-order taps, original press IDs, rest endpoints, early cutoff and initially held keys | [TapReplay](TapReplay.lean) |
| Recording diagnostics, repeated state reports, missing releases and 4,096 combinations of durations and timing rules | [TimingAudit](TimingAudit.lean) |
| Held replay across 256 two-key charts, same-tick release and press, overlapping holds, rest boundaries, late releases and unused presses after the chart | [HeldReplay](HeldReplay.lean) |
| Equal timestamps, key repeats, early and late presses, held keys, single use, partial rests, 10,240 indexed rest comparisons, 7,168 press assignments and a 4,096-prompt chart | [Consumption](Consumption.lean) |
| Box separation, translating capsules, grazing contact and damping tolerances | [Contact](Contact.lean) |
| Rebound, sliding, moving walls, corner impacts and initial penetration | [Impact](Impact.lean) |
| Simultaneous floor and wall contacts, squeeze conflicts and order independence | [JointImpact](JointImpact.lean) |
| Repeated reflections, moving corridors, response budgets and resumption | [TickMotion](TickMotion.lean) |
| Friction against moving belts, resting walls, tied contacts and resumed motion | [Friction](Friction.lean) |
| Rotated pieces, duplicate cells, illegal placements and incomplete boards | [Cover](Cover.lean) |
| Route ranking, frame anchors, payment, timing, contact and assignment limits | [Composition](Composition.lean) |
| State-dependent choices on all 512 directed graphs with three vertices at four depth limits, alternative routes, shared actions, blocked prerequisites, 1,296 comparisons of contract searches, summaries before failed inputs, chunk boundaries and 200,000 ordered events | [Search](Search.lean) |
| Deadlines, pending responses, dead ends and optional loops | [Temporal](Temporal.lean) |
| Decision priority, multiple blockers, final-step inspection over 10,000 inputs, shortest triggers and peak scores at four limits on 512 graphs | [Branch](Branch.lean) |
| Profit after setup, liquidity, dominance and growth | [Balance](Balance.lean) |
| Material paths, missing cues, multi-turn replay, same-state overloads and peak snapshots | [Lifecycle](Lifecycle.lean) |
| Track transitions and weighted peaks on 31,104 five-command cases | [Tracks](Tracks.lean) |
| Localized control names, substitution errors, hidden controls, collisions and 10,000 distinct names | [Labels](Labels.lean) |
| Reachable sets, shortest paths and completeness at depths zero through two for all 4,096 partial transition tables with three states and two actions, 16,384 distance table checks against single-input replays, failure diagnostics and a 4,096-step chain | [StateSet](StateSet.lean) |
| Fixed target failures and shortest replays, coordinates and reasons against 15,360 pixel scans, reachable button sizes across changing overlays, restricted controls and unreachable screens. Shared targets against full pixel scans on 4,096 pairs of overlay masks, largest usable button sizes with occlusion and million-pixel frames, 6,144 hit-area checks and replay searches against full scans on 3,072 layouts, representative inputs against all coordinates on 4,096 panels, changing overlays, missing bindings and one-pixel targets | [Pointer](Pointer.lean) |
| Shortest pointer replays across 4,096 transition tables, game rejections, unexpected events, position-dependent actions, overlapping widgets with the same action, disabled controls, focus routes and labels | [Access](Access.lean) |
| Two-resource attempts, refunds and minimum grants across 125 schedules, 16 inventories and 16 grants, outcome-specific payouts, shortfalls, merged paths, replay errors, all 12 ticket pairs across eight inventories, 10,000 paid draws and 10,000 exchanges before a new resource appears | [StockAttempt](StockAttempt.lean) |
| Budget and attempt caps up to a trillion, exponential search across 4,355 cap and threshold pairs, paid entry with free retries, minimal resource pairs across 512 subsets of a 3-by-3 grid and four lower bounds | [AttemptMenu](AttemptMenu.lean) |
| Cached and direct decisions against 27 policies for each of 81 menus and four budgets, five probability thresholds, nine continuations per opening action, minimum mean spending across success ties, free openings with costly follow-ups, unavailable choices, stopping, zero weights, queries outside the cache and exact success and spending over 256 draws | [AttemptMenu](AttemptMenu.lean) |
| 256 policies with four balances, two attempts and five probability thresholds, nonmonotone success rates, state-dependent costs and outcomes against 16,384 ticket replays across 256 transition tables and four budgets, free retries and competing stop reasons | [AttemptPlan](AttemptPlan.lean) |
| Two independent rewards across 1,296 schedules, 16 ticket combinations, 11 budgets and six thresholds per schedule, empty stages, free attempts and 64 resets | [CompletionCost](CompletionCost.lean) |
| First success and exhaustion, deadlines, guarantees and expected attempts against all ticket tuples in 625 schedules, 18,750 inclusive and strict threshold checks, 1,875 priced schedules with free and unaffordable attempts, and exact thresholds at attempt 1,000 | [FirstHit](FirstHit.lean) |
| Empty hands, overdraws, duplicate cards, 255 decks checked by positional masks, a 50-card hand from 100 cards and 19,530 replay checks | [Deck](Deck.lean) |
| Units, stable key grouping, conflicting values, Pareto ties, rounding, weights, history, reserves, ramps, growth, 484 ranges with threshold resets and 4,290 cases each for least, greatest and result-preserving threshold searches | [Core](Core.lean) |
| Natural-number range intersections, closest values by key, conflicting pairs, duplicate row names, decision priority and specification validity | [Logic](Logic.lean) |
| Retries, repeated costs, participant order, batch failures and the first contract violation | [Contracts](Contracts.lean) |
| Minimum elapsed time, input budgets, single-pass timing against full diagnostic reports, filters for simultaneous failures and time ties on the replay frontier, pause caps and repeatable stalls with pending windows, multi-tick inputs, rolling cue deadlines, duplicate and expired IDs, repeated input loops and closed trace comparisons | [CueWindow](CueWindow.lean) |
| Dynamic trigger IDs, overlapping windows, repeated sounds, signal mismatches, clock rollback and shortest missing responses | [Cues](Cues.lean) |
| Local marker validation, simultaneous cues, trillion-tick seeks, 68,590 comparisons with per-tick playback, 1,568 crossfade schedules, simultaneous markers on up to 16 tracks, 200 windows at five speeds 144 schedules with two speed changes and marker order across pauses | [Markers](Markers.lean) |
| Invalid animation keys, indexed sampling across 256 key layouts, stacked playback, interpolation, masks, loop boundaries and 1,120 schedules with cuts and fades, 1,681 angle pairs and multi-turn offsets | [Animation](Animation.lean) |
| Asset channels, clip and loop boundaries, text limits, cue conflicts, rolling quotas and cooldowns | [Feedback](Feedback.lean) |
| Time boundaries, overlapping widgets, disabled controls, repeated warnings, missing hints and event order | [Interaction](Interaction.lean) |
| Shared parts on different sockets, batch results with repeated paths and changing poses, missing joints, invalid assemblies and 64 combinations of parent, socket and pivot transforms | [Placement](Placement.lean) |
| Quaternion keys, half turns, composition order and 396 interpolation cases on four vectors | [Rotation](Rotation.lean) |
| Grid spacing, 3D boxes and attachment points | [Space](Space.lean) |
| Fractional boarding, carriage through reversals and walking off either edge | [Ride](Ride.lean) |
| Ceiling and wall clearance between boarding and the platform edge | [RideCollision](RideCollision.lean) |
| Rising lifts, repeated crossings, platform-relative motion and obstructions | [MovingPlatform](MovingPlatform.lean) |
| Moving boxes, reversals, relative speeds and moving gates at touchdown | [Trajectory](Trajectory.lean) |
| Wall and ceiling sweeps, simultaneous obstacles and exact touchdown boundaries | [Flight](Flight.lean) |
| Midair steering, end-of-tick and interpolated contacts, simultaneous landings | [Landing](Landing.lean) |
| Jump apex ties, ceiling contact, descending platform crossings and signed landing speeds | [Jump](Jump.lean) |
| Collision area, waypoints and direction at rest | [Motion](Motion.lean) |
| Active, satisfied and stale exceptions across 512 subsets with duplicate entries, blocked reviews and ordered audit preservation | [ContentRepair](ContentRepair.lean) |
| Shared payload repair, conflict sizes and minimal exceptions across 1,024 pairs of palettes, exceptions scoped to a path and ID, replaced mounts and stale exceptions, multiple conflicting IDs, duplicate rules, candidate order, unchanged assets, one edit per shared ID, incompatible rules and invalid paths | [ContentRepair](ContentRepair.lean) |
| 19,683 triples each for visual and audio field merges, custom resolver inputs and limits, 5,832 combinations of two mount slots and a content value across three assemblies, concurrent additions, deletion against edits, ordering, conflicts, invalid inputs, cycles, dangling links and failed requirements | [Merge](Merge.lean) |
| 16,384 combinations of base, target and current assemblies for patch replay, 4,096 assembly pairs for structural patches and payload counts, shared content edits across direct and nested paths, 729 replacement batches in original, reversed and doubled order with reapplication, replay and undo on success, rejected edits, missing targets, cycles, 512 variant and requirement combinations, 4,096 comparisons of required details and priced preferences, 512 quota cases, 512 comparisons of relative and full mount paths, and cue order at equal timestamps | [Presentation](Presentation.lean) |
| Image and mesh measurements, skeletons and keyframes | [Inspection](Inspection.lean) |
| Search limits, shortest distances, shadowed transitions and stranded states | [Navigation](Navigation.lean) |
| Progress ranks, missing states and allocation constraints | [Progress](Progress.lean) |
| Invalid declarations, content generation and named simplification rules | [Checked](Checked.lean) |
| Ticket lookup, ranks and event probabilities for 255 tables and eight predicates, plus weights up to 10^80 | [Tickets](Tickets.lean) |
| Merged weights, ticket order, independent draws, unequal branch weights, variance, conditional scores, zero-mass filters and repeated draws | [Probability](Probability.lean) |
| Crossing, tangency, reachable positions and indexed queries against a full scan | [Sweep](Sweep.lean) |
| Shortest escapes, worst return paths, escape keys and traps across 512 graphs and eight goal sets, plus 12,288 checks of state-dependent budgets, conditional distances and worst return paths under eight trigger sets and worst returns under eight rules per graph, event order across both legs, modal controllers and incomplete searches | [Recovery](Recovery.lean) |
| Two-cost selection, last occurrence on ties, large integers, signed fractions, 6,561 comparisons per cost type and 8,192 incomparable choices | [Frontier](Frontier.lean) |
| Stable ties, empty lists, large budgets, 26,244 comparisons with linear selection and 8,192 indexed choices | [BudgetIndex](BudgetIndex.lean) |
| Weighted routes, zero-cost cycles, cutoff bounds, invalid certificates, 12,288 minimum-cost comparisons, 20,480 deadline checks and 4,096 route frontiers with fixed and state-dependent choices, 6,561 shared-state comparisons, 1,024 incomparable arrivals, stale queue entries and 1,024 expansion limit checks with an unbounded clock | [CostRoute](CostRoute.lean) |
| Behavior priority, rejected distance certificates, 10,001 states, shortest routes and peak values at three limits on 512 graphs | [Planning](Planning.lean) |
| AI memory, preemption, terminal resets, external actions, rejected ticks and reactive behavior equivalence | [Routine](Routine.lean) |
| Stops, cycle boundaries, 20,000 distinct transitions, 15,000 scans, 135,000 cached queries, 32,500 cumulative totals, 15,000 reserve checks and 75,000 shortage queries across all four-state partial functions | [Orbit](Orbit.lean) |
| Horizon and discount changes, missing targets, difficulty bands and 10,000 settlements with two cash flows each | [Policy](Policy.lean) |
| Event order and first differences on 31 paths for each of 6,561 game pairs, 1,215 reconstruction and uniqueness checks, 1,134 alternative route checks, 1,296 input checks and missing cues after acceptance or rejection | [Observation](Observation.lean) |
| Shortest ambiguous recordings under three observation formats across 625 systems | [Ambiguity](Ambiguity.lean) |
| Event projections, exact sequences, longest prefixes, final state failures and 1,555 input sequences through depth four | [SignalRoute](SignalRoute.lean) |
| First restoration failures across 17,496 cases, single reload corrections across 7,290 cases, repeated reloads, delayed rewards, save conversion, two collision searches on 4,096 graph and encoder pairs at five limits, and a 10,001-state chain | [Save](Save.lean) |
| Save conversion, dropped progress, event ordering, chained upgrades and 6,561 pairs of game versions | [Migration](Migration.lean) |
| 5,184 packet pairs, rejection diagnostics, checkpoint recovery and divergent histories | [Session](Session.lean) |

The navigation tests enumerate all 512 directed graphs on three nodes, including graphs with self-loops. For each starting node and each search limit from 0 through 3, the tests enumerate walks that may revisit nodes. They compare shortest distances and lists of unreachable destinations against those walks. They also compare the `progressTo` fault list for each goal. For each start and goal, they also compare unreachable and stranded states against the walks. These exhaustive checks cover three-node graphs.
