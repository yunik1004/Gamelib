# Verification guide

[README](../README.md) · [Module guide](Modules.md)

Build the package, then save one example at a time as `Check.lean` and run `lake env lean Check.lean`. Each example stands on its own.

## 1. Find overlapping rules

The input 10 satisfies both `≤ 10` and `≥ 10`. In a [decision table](../Gamelib/Logic/Decision.lean), `explain` returns the first match, `low`. Use `audit` to find both matches, then change the first condition to `< 10`.

```lean
import Gamelib.Logic.Decision
open Gamelib

def rules : Decision Nat Bool := [
  onValue "low" (· ≤ 10) false,
  onValue "high" (· ≥ 10) true
]

#guard rules.explain 10 == some ("low", false)
#guard (rules.audit [9, 10, 11]).overlaps == [(10, ["low", "high"])]

def disjoint : Decision Nat Bool := [
  onValue "low" (· < 10) false,
  onValue "high" (· ≥ 10) true
]

#guard (disjoint.audit [9, 10, 11]).unique
```

A result of `unique = true` means each input in the sample matches exactly one row and all row names are distinct. This example covers 9, 10 and 11. Check `unused` for rows the sample never selects.

## 2. Find the first violation in a trace

Add 1, 2 and 3 to a counter that may increase by at most 2 per step. [System.monitor](../Gamelib/Logic/Contract.lean) reports that the third input violates the `step` contract. The counter held 3 before that input.

```lean
import Gamelib.Logic.Contract
open Gamelib

def counter : Gamelib.System Nat Nat Unit :=
  ⟨0, fun s n => some ⟨s + n, []⟩⟩

def limit : Contract Nat Nat Unit :=
  Contract.increasesByAtMost "step" id 2

#guard (counter.monitor [limit] [1, 2]).isOk
#guard match counter.monitor [limit] [1, 2, 3] with
  | .error f => f.index == 3 && f.before == 3 && f.violations == ["step"]
  | .ok _ => false
```

`Failure.index` counts from 1. Use `outcome` and `violations` to identify the cause.

| Cause | `outcome` | `violations` |
|---|---|---|
| The system rejected the transition | `none` | Empty list |
| The transition broke a contract | `some` with the transition result | Names of the contracts it broke |

To prove a condition holds in every reachable state, use [System.invariant](../Gamelib/Simulation/Dynamics.lean). Prove the condition holds in the initial state. Then prove that every successful transition from a state satisfying the condition preserves it.

## 3. Prove that a goal remains reachable

Start a counter at 2. At each step, keep its value or subtract 1. To prove that a path leads to 0, use the counter itself as the [progress rank](../Gamelib/Verification/Progress.lean). The steps from 2 to 1 and from 1 to 0 each decrease the rank.

```lean
import Gamelib.Verification.Progress
open Gamelib

def countdown : Progress Nat where
  states := [0, 1, 2]
  next := fun n => [n, n - 1]
  goal := (· == 0)
  rank := id

#guard countdown.faults.isEmpty

theorem canFinish : countdown.SoftlockFree 2 :=
  countdown.safe (countdown.checked (by decide)) (by decide)

def stuck : Progress Nat := { countdown with next := fun n => [n] }
#guard stuck.faults == [1, 2]
```

`Progress.faults_iff` proves that the fault list is empty if and only if `Progress.valid` holds. Use `checked` to derive validity from an empty list. Pass that proof to `safe` along with a proof that the starting state belongs to `states`.

`canFinish` guarantees a finite path to 0 from every state reachable from 2. A player can still choose to stay at 2 forever.

In `stuck`, each state can only transition to itself. Starting at 2, you cannot reach 1. Both 1 and 2 appear in `faults` because the check covers every entry in `states`.

### Diagnose a failed progress check

1. Check that `states` includes every successor of each listed state.
2. For each state outside the goal, find a successor with a lower rank. A poor choice of rank can fail this check even when a path exists. Use [progressTo](../Gamelib/Verification/Allocation.lean) to compute ranks by following edges backward from the goal.

## Regression tests

Run `lake test` from the repository root. The `GamelibTest.+` pattern in the [Lake configuration](../lakefile.toml) includes Lean files in subdirectories. Lake reuses cached builds for unchanged modules.

To check just the navigation tests, specify the module name.

```sh
lake build GamelibTest.Navigation
```

| Coverage | Test module |
|---|---|
| Unit tags, rounding negative values, weights and history | [Core](../GamelibTest/Core.lean) |
| Duplicate row names, decision priority and specification validity | [Logic](../GamelibTest/Logic.lean) |
| Repeated costs, participant order, batch failures and the first contract violation | [Contracts](../GamelibTest/Contracts.lean) |
| Time boundaries, overlapping widgets and disabled controls | [Interaction](../GamelibTest/Interaction.lean) |
| Grid spacing, 3D boxes and attachment points | [Space](../GamelibTest/Space.lean) |
| Collision area, waypoints and direction at rest | [Motion](../GamelibTest/Motion.lean) |
| Shared parts, cycles and cue order at equal timestamps | [Presentation](../GamelibTest/Presentation.lean) |
| Image and mesh measurements, skeletons and keyframes | [Inspection](../GamelibTest/Inspection.lean) |
| Search limits, duplicate destinations and shortest distances | [Navigation](../GamelibTest/Navigation.lean) |
| Progress ranks, missing states and allocation constraints | [Progress](../GamelibTest/Progress.lean) |

The navigation tests enumerate all 512 directed graphs on three nodes, including graphs with self-loops. For each starting node and each search limit from 0 through 3, the tests enumerate walks that may revisit nodes. They compare shortest distances and lists of unreachable destinations against those walks. They also compare the `progressTo` fault list for each goal. This exhaustive check covers three-node graphs.

## Document model assumptions

If you model a successful chase as a single transition, state in the proof that you assume the player can complete the chase. To verify that the player can reach the exit, include movement speed and collision rules in the model.
