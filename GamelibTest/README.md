# Gamelib regression tests

Run `lake test` from the Gamelib repository root to build the library and run the suite. Use `lake build` to build the library alone. Both commands treat Lean warnings as errors.

The `GamelibTest.+` pattern in the [Lake configuration](../lakefile.toml) includes Lean files in subdirectories. Lake reuses cached builds for unchanged modules.

To check just the navigation tests, specify the module name.

```sh
lake build GamelibTest.Navigation
```

| Coverage | Test module |
|---|---|
| All 32,768 line acceptance patterns on five tokens, 6,144 width comparisons and shared box limits | [Wrapping](Wrapping.lean) |
| Translation coverage on 81 tables, reordered slots, empty samples, substitution and display limits | [Localization](Localization.lean) |
| Shared tools, setup recipes, 1,024 production audits, 4,096 crafting goals, 16,384 grant budgets and 49,152 budget and step limit combinations, and 64 price tables checked across seven deadlines | [Production](Production.lean) |
| Settlement order, unlock fees, maximum balances and 1,875 two-state cash audits | [Economy](Economy.lean) |
| Finite and unbounded nesting, shortest overflows, stack-clearing and balanced loops, and 100 repetitions of a growing loop | [Modal](Modal.lean) |
| Conflicts, locks and minimum changes on 1,728 slot combinations, plus 6,912 restricted key sets | [Rebinding](Rebinding.lean) |
| Context changes, unmapped inputs, replay extension, 4,096 transition and eligibility combinations and a 10,000-step translation | [Remap](Remap.lean) |
| 10,000-step replay migration and shortest lost actions across 81 games and 16 layouts | [Keymap](Keymap.lean) |
| Shortest blocked recordings, online responses and forcing inputs over 729 policies, 2,916 controller synthesis cases, repeated presses and cumulative budgets | [InputPolicy](InputPolicy.lean) |
| All 256 sRGB channel codes, contrast thresholds, opacity choices, 2,916 luminance grid cases and a state-dependent HUD failure | [Contrast](Contrast.lean) |
| Shared roles, self-comparisons, missing choices, unresolved colors and 1,728 theme repairs and conflict diagnoses checked by enumeration | [Palette](Palette.lean) |
| Controller replay, nested dialogs, caller restoration, blocked moves, lost focus and required keys | [Focus](Focus.lean) |
| Nested asset instances, changed source data, incorrect links, 128 subsets of a binary tree, a reversed chain of depth 32 and 100 weighted rebuilds | [Hierarchy](Hierarchy.lean) |
| Weighted rule repair across 8,192 cases, conflicts across 64 request sets in both slot orders, catalog selection, directed relations, viable IDs, conflicts, least-cost choices and mounted paths across all 512 three-slot eligibility masks | [Selection](Selection.lean) |
| Link counts, checked mounts, shared parts, slot restrictions, visual rules and ordered comparisons across paths | [Relations](Relations.lean) |
| Composed requirements, empty history samples and coverage proofs | [Specification](Specification.lean) |
| Partially hidden controls and all 512 unit-blocker arrangements on a three-by-three grid | [Clearance](Clearance.lean) |
| Doorway clearance, long moves and four footprints across 512 wall layouts | [Passage](Passage.lean) |
| Door timing, pressure plates and all 512 three-turn layouts of a three-cell corridor | [PhasePlan](PhasePlan.lean) |
| Mid-turn crossings, safe detours and 6,561 pairs of linear translations | [Traffic](Traffic.lean) |
| Load profiles on 256 calendars, peak ties, split window reports and weighted admission | [Capacity](Capacity.lean) |
| Simultaneous starts, repeated clips, playback durations, first loss, peak demand, 4,096 reverse-ordered bookings, 6,912 tick-by-tick checks and 13,824 minimum playback scenarios | [Voices](Voices.lean) |
| Optimal selections, lower budgets and exact ties across 9,072 exhaustive comparisons | [Allocation](Allocation.lean) |
| Chronological playback, adjacent clips and exhaustive subsets on 1,296 schedules | [Playback](Playback.lean) |
| Minimum channel counts, duplicate bookings, dense overlaps and channel reuse | [Channels](Channels.lean) |
| Required and weighted requests, 1,280 exhaustive comparisons at four budgets each, 512 repeated preferences against one conflicting request and 10,000 compatible preferences | [Repair](Repair.lean) |
| Forced choices, uniqueness by key and 12,288 pin combinations plus 12,288 weighted requests with budgets across 768 routing cases | [Routing](Routing.lean) |
| Lower and upper counts, alternating paths and exhaustive comparison on 2,304 instances and 36,864 cases with pair constraints | [Matching](Matching.lean) |
| 4,096 early and late budget cases, timing conflicts and minimum slack across 256 offset sets and six owner orders, signed offsets, alternate owners, incomplete recordings, late duplicates, overlapping windows, forbidden cues and invalid bindings | [CuePlan](CuePlan.lean) |
| Pivoting, multiple right-hand sides, malformed matrices and singular systems | [Linear](Linear.lean) |
| Unequal supports, three-way cycles and 4,096 binary-payoff games | [Equilibrium](Equilibrium.lean) |
| Shortest trap paths, invalid witnesses and goal avoidance on 512 graphs | [Witness](Witness.lean) |
| Fairness, rank certificates, budgets, all three-state graphs and replay against CTL at every loop position | [LinearTime](LinearTime.lean) |
| Cascades, write conflicts, rollback, repeated completion and event limits | [Reaction](Reaction.lean) |
| CTL against forward expansion on 512 graphs, infinite traces, fairness and safety | [Model](Model.lean) |
| Pure and mixed equilibria, payoff gaps and observation-dependent choices | [Strategy](Strategy.lean) |
| Competing outcomes on 343 chains, deadline probabilities, conditional times, traps and periodic chains | [Markov](Markov.lean) |
| Softlocks, rejection reasons and diversity with repeated signatures | [Generation](Generation.lean) |
| Selective pause, loop wraparound, resume and fade timing | [Clocks](Clocks.lean) |
| Equal timestamps, key repeats, early and late presses, held keys and single use | [Consumption](Consumption.lean) |
| Box separation, translating capsules, grazing contact and damping tolerances | [Contact](Contact.lean) |
| Rotated pieces, duplicate cells, illegal placements and incomplete boards | [Cover](Cover.lean) |
| Route ranking, frame anchors, payment, timing, contact and assignment limits | [Composition](Composition.lean) |
| Shared actions, blocked prerequisites, replay order and conflicting checks | [Search](Search.lean) |
| Deadlines, pending responses, dead ends and optional loops | [Temporal](Temporal.lean) |
| Decision priority, multiple blockers, final-step inspection over 10,000 inputs, shortest triggers and peak scores at four limits on 512 graphs | [Branch](Branch.lean) |
| Profit after setup, liquidity, dominance and growth | [Balance](Balance.lean) |
| Material paths, missing cues, multi-turn replay, same-state overloads and peak snapshots | [Lifecycle](Lifecycle.lean) |
| Track transitions and weighted peaks on 31,104 five-command cases | [Tracks](Tracks.lean) |
| Localized control names, substitution errors, hidden controls, collisions and 10,000 distinct names | [Labels](Labels.lean) |
| Occlusion, disabled controls, focus routes and labels | [Access](Access.lean) |
| Units, Pareto ties, rounding, weights, history, reserves, ramps, growth and 4,290 threshold searches | [Core](Core.lean) |
| Natural-number ranges, duplicate row names, decision priority and specification validity | [Logic](Logic.lean) |
| Retries, repeated costs, participant order, batch failures and the first contract violation | [Contracts](Contracts.lean) |
| Asset channels, clip and loop boundaries, text limits, cue conflicts, rolling quotas and cooldowns | [Feedback](Feedback.lean) |
| Time boundaries, overlapping widgets and disabled controls | [Interaction](Interaction.lean) |
| Grid spacing, 3D boxes and attachment points | [Space](Space.lean) |
| Collision area, waypoints and direction at rest | [Motion](Motion.lean) |
| Shared parts, cycles and cue order at equal timestamps | [Presentation](Presentation.lean) |
| Image and mesh measurements, skeletons and keyframes | [Inspection](Inspection.lean) |
| Search limits, shortest distances, shadowed transitions and stranded states | [Navigation](Navigation.lean) |
| Progress ranks, missing states and allocation constraints | [Progress](Progress.lean) |
| Invalid declarations, content generation and named simplification rules | [Checked](Checked.lean) |
| Unequal branch weights, variance, conditioning and repeated draws | [Probability](Probability.lean) |
| Crossing, tangency, reachable positions and indexed queries against a full scan | [Sweep](Sweep.lean) |
| Shortest escapes, worst return paths, escape keys and traps across 512 graphs and eight goal sets, plus modal controllers and incomplete searches | [Recovery](Recovery.lean) |
| Behavior priority, rejected distance certificates, 10,001 states, shortest routes and peak values at three limits on 512 graphs | [Planning](Planning.lean) |
| Horizon and discount changes, missing targets, difficulty bands and 10,000 settlements with two cash flows each | [Policy](Policy.lean) |
| Event order, rejection, shortest witnesses and first differences on 31 paths for each of 6,561 game pairs | [Observation](Observation.lean) |
| First restoration failures across 17,496 cases, single reload corrections across 7,290 cases, repeated reloads, delayed rewards, save conversion, two collision searches on 4,096 graph and encoder pairs at five limits, and a 10,001-state chain | [Save](Save.lean) |
| Save conversion, dropped progress, event ordering, chained upgrades and 6,561 pairs of game versions | [Migration](Migration.lean) |
| 5,184 packet pairs, rejection diagnostics, checkpoint recovery and divergent histories | [Session](Session.lean) |

The navigation tests enumerate all 512 directed graphs on three nodes, including graphs with self-loops. For each starting node and each search limit from 0 through 3, the tests enumerate walks that may revisit nodes. They compare shortest distances and lists of unreachable destinations against those walks. They also compare the `progressTo` fault list for each goal. For each start and goal, they also compare unreachable and stranded states against the walks. These exhaustive checks cover three-node graphs.
