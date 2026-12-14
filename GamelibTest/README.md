# Gamelib regression tests

Run `lake test` from the Gamelib repository root to build the library and run the suite. Use `lake build` to build the library alone. Both commands treat Lean warnings as errors.

The `GamelibTest.+` pattern in the [Lake configuration](../lakefile.toml) includes Lean files in subdirectories. Lake reuses cached builds for unchanged modules.

To check just the navigation tests, specify the module name.

```sh
lake build GamelibTest.Navigation
```

| Coverage | Test module |
|---|---|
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

The navigation tests enumerate all 512 directed graphs on three nodes, including graphs with self-loops. For each starting node and each search limit from 0 through 3, the tests enumerate walks that may revisit nodes. They compare shortest distances and lists of unreachable destinations against those walks. They also compare the `progressTo` fault list for each goal. For each start and goal, they also compare unreachable and stranded states against the walks. These exhaustive checks cover three-node graphs.
