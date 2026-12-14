# Gamelib regression tests

Run `lake test` from the Gamelib repository root to build the library and run the suite. Use `lake build` to build the library alone. Both commands treat Lean warnings as errors.

The `GamelibTest.+` pattern in the [Lake configuration](../lakefile.toml) includes Lean files in subdirectories. Lake reuses cached builds for unchanged modules.

To check just the navigation tests, specify the module name.

```sh
lake build GamelibTest.Navigation
```

| Coverage | Test module |
|---|---|
| Link counts, universal target checks and checked mounts in malformed assemblies | [Relations](Relations.lean) |
| Composed requirements, empty history samples and coverage proofs | [Specification](Specification.lean) |
| Partially hidden controls and all 512 unit-blocker arrangements on a three-by-three grid | [Clearance](Clearance.lean) |
| Simultaneous bookings, boundary changes, priority ties and weighted admission | [Capacity](Capacity.lean) |
| Incomplete recordings, late duplicates and invalid cue bindings | [CuePlan](CuePlan.lean) |
| Pivoting, multiple right-hand sides, malformed matrices and singular systems | [Linear](Linear.lean) |
| Unequal supports, three-way cycles and 4,096 binary-payoff games | [Equilibrium](Equilibrium.lean) |
| Shortest trap paths, invalid witnesses and goal avoidance on 512 graphs | [Witness](Witness.lean) |
| Fairness, invalid rank certificates, budgets, nested formulas, all three-state graphs and deterministic paths | [LinearTime](LinearTime.lean) |
| Cascades, write conflicts, rollback, repeated completion and event limits | [Reaction](Reaction.lean) |
| CTL against forward expansion on 512 graphs, infinite traces, fairness and safety | [Model](Model.lean) |
| Pure and mixed equilibria, payoff gaps and observation-dependent choices | [Strategy](Strategy.lean) |
| Deadline probabilities, conditional times, absorbing traps, invalid successors and periodic chains | [Markov](Markov.lean) |
| Softlocks, rejection reasons and diversity with repeated signatures | [Generation](Generation.lean) |
| Selective pause, loop wraparound, resume and fade timing | [Clocks](Clocks.lean) |
| Equal timestamps, key repeats, early and late presses, held keys and single use | [Consumption](Consumption.lean) |
| Box separation, translating capsules, grazing contact and damping tolerances | [Contact](Contact.lean) |
| Rotated pieces, duplicate cells, illegal placements and incomplete boards | [Cover](Cover.lean) |
| Route ranking, frame anchors, payment, timing, contact and assignment limits | [Composition](Composition.lean) |
| Shared actions, blocked prerequisites, replay order and conflicting checks | [Search](Search.lean) |
| Deadlines, pending responses, dead ends and optional loops | [Temporal](Temporal.lean) |
| Profit after setup, liquidity, dominance and growth | [Balance](Balance.lean) |
| Material paths, track changes and missing animation cues | [Lifecycle](Lifecycle.lean) |
| Occlusion, disabled controls, focus routes and labels | [Access](Access.lean) |
| Units, rounding, weights, history, reserves, ramps and growth | [Core](Core.lean) |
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
| Behavior priority, duplicate paths, 10,001 states and comparison with trace search on 512 graphs | [Planning](Planning.lean) |
| Horizon and discount changes, missing targets, difficulty bands and 10,000 settlements with two cash flows each | [Policy](Policy.lean) |
| Reordered, unauthorized, duplicate and stale orders, checkpoint recovery and divergent histories | [Session](Session.lean) |

The navigation tests enumerate all 512 directed graphs on three nodes, including graphs with self-loops. For each starting node and each search limit from 0 through 3, the tests enumerate walks that may revisit nodes. They compare shortest distances and lists of unreachable destinations against those walks. They also compare the `progressTo` fault list for each goal. For each start and goal, they also compare unreachable and stranded states against the walks. These exhaustive checks cover three-node graphs.
