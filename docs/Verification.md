# Verification guide

[README](../README.md) · [Module guide](Modules.md) · [Checking interacting systems](Systems.md) · [Modeling guide](Modeling.md) · [Finite models](Finite.md)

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

### Find a playable route to a choice

Use [`Decision.branch`](../Gamelib/Verification/Branch.lean) to check a row from the initial state. Pass the allowed inputs, the maximum number of inputs and the zero-based row index. Labels may repeat.

```lean
import Gamelib.Verification.Branch
open Gamelib

def dialogue : Decision (Nat × String) (Change Nat String) := [
  onValue "read" (· == (0,"read")) ⟨1,["clue"]⟩,
  onValue "ask" (· == (1,"ask")) ⟨1,["answer"]⟩,
  onValue "ask" (· == (1,"ask")) ⟨2,["secret"]⟩,
  onValue "leave" (· == (2,"leave")) ⟨3,["exit"]⟩
]

def inputs := ["read","ask","leave"]
#guard dialogue.branch 0 inputs 1 1 == .cutoff
#guard dialogue.branch 0 inputs 2 1 == .selected ["read","ask"]
#guard dialogue.branch 0 inputs 2 2 == .shadowed ["read","ask"]
#guard dialogue.branch 0 inputs 2 3 == .disabled
#guard dialogue.blocker 0 2 ["read","ask"] == some 1
#guard (dialogue.system 0).findTransition (dialogue.blocks 2 1) inputs 2 ==
  .found ["read","ask"]
```

After `read`, both `ask` rows accept the same input. Row 1 wins. Row 2 can never win, so the player cannot enter state 2 to leave.

Use `blocker start i path` to identify the earlier row that won over row `i` on the last input. Both rows here have the label `ask`. The index identifies the winner even when labels repeat. You get `none` for an empty or rejected path, a missing row, a false guard or a win by row `i`.

One loss can coexist with a win on another path. Use `branch` to check whether the row ever wins. For a `shadowed` result, `shadowed_blocker` proves that an earlier row won on the returned path. Different rows may win elsewhere. Search with `rows.blocks i j` to find a shortest path where row `j` takes priority over row `i` while both accept.

`branch_sound` proves that `selected` gives a shortest winning path and `shadowed` gives a shortest path satisfying the guard while ruling out a win at any depth. Both paths include the final input. For `disabled`, `disabled_guard` proves the guard stays false after every playable sequence. All guarantees use the supplied inputs. A `cutoff` rules out wins only through the bound. Check the index for `unknownRow`. Treat `invalidCertificate` as inconclusive.

For any `System`, use `findTransition` with a predicate on the prior state, input and resulting change. It can find a signal even when the action leaves the state unchanged. Rejected actions never trigger the predicate.

### Check every natural number

For rules with constant outputs on half-open ranges, use [Band](../Gamelib/Logic/Bands.lean). Membership can change at a start or an exclusive stop. `Band.representative` proves that every input has the same matching labels as one of those boundaries or zero.

```lean
import Gamelib.Logic.Bands
open Gamelib

def prices : List (Band Nat) :=
  [⟨"free", 0, some 5, 0⟩, ⟨"paid", 5, none, 10⟩]

def charge := Band.resolve prices (by decide)
#guard charge 4 == 0 && charge 5 == 10

def gap := [Band.mk "free" 0 (some 4) 0, Band.mk "paid" 5 none 10]
#guard (Band.audit gap).gaps == [4]
```

`Band.partitioned_iff` covers the unbounded tail as well. Each input must match exactly one row. Check `Band.audit` separately for duplicate labels or unused rows, including empty ranges.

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

### Find a shortest contract violation

A menu should emit one click for every accepted press. The second press closes the menu silently. The third key in the input list is unbound.

```lean
import Gamelib.Verification.Search
open Gamelib

def menu (fixed : Bool) : Gamelib.System Bool String String where
  initial := false
  step shown key :=
    if !shown && key == "open" then some ⟨true,["click"]⟩
    else if shown && key == "close" then some ⟨false,if fixed then ["click"] else []⟩
    else none

def keys := ["open","close","extra"]
def click : Contract Bool String String := .emits "one click" (· == "click") 1

#guard (menu false).findBreach keys 1 [click] == .cutoff
#guard (menu false).findBreach keys 2 [click] == .found ["open","close"]
#guard (menu true).findBreach keys 1 [click] == .unreachable
#guard match (menu false).monitor [click] ["open","close"] with
  | .error f => f.index == 2 && f.violations == ["one click"]
  | _ => false
```

`findBreach` checks contracts on accepted actions. A rejected input ends that branch. To check rejection feedback as well, use [`findInputIssue`](Audio.md#check-feedback-on-accepted-and-rejected-inputs).

The search keeps one shortest path per state and checks each outgoing action, including actions that lead to the same destination. Include any history needed by a rule in the state. Use `breach` for bounded trace enumeration when the state lacks a hash function or decidable equality.

`findBreach_sound` proves that a found path is a shortest accepted replay that fails monitoring. By `findBreach_last`, the failure index equals the path length and the report lists all failed labels in rule order. A cutoff rules out failures through the inclusive limit. An unreachable result rules them out at every depth for the listed inputs. With a proof that these inputs cover all enabled actions, `findBreach_unreachable` establishes the contracts on every reachable transition. An invalid certificate gives no verdict.

### Summarize a long replay

Each room grants two rewards. Sum the rewards as the player collects them and carry the room number and total into the next chunk.

```lean
import Gamelib.Simulation.Dynamics
open Gamelib

def rooms : Gamelib.System Nat Nat Nat :=
  ⟨0,fun next room =>
    if room == next then some ⟨next+1,[10,room]⟩ else none⟩

def firstChunk := rooms.foldSignals (· + ·) rooms.initial 0 [0,1]
#guard firstChunk == some (2,21)
#guard firstChunk.bind (fun (s,total) => rooms.foldSignals (· + ·) s total [2]) ==
  some (3,33)
#guard rooms.foldSignals (· + ·) rooms.initial 0 [0,1,2] == some (3,33)
#guard rooms.foldSignals (· + ·) rooms.initial 0 [0,1,3] == none
```

Use `System.endpoint` for the final state, `foldSignals` for a running summary, and `replay` for the complete event list from the initial state. All three return `none` on a rejected input. An empty chunk leaves the state and accumulator unchanged.

`foldSignals_eq` proves that the summary equals a left fold over the ordered events of `runFrom`. The update function can depend on event order. `foldSignals_append` proves that splitting a log at any input boundary gives the same result. Compiled replay uses a tail-recursive loop. The summary keeps only the current state, accumulator and current step's events in addition to the input list. An accumulator that stores every event still grows with the recording.

### Keep the total before a failed input

A reward grant may add at most 10 coins. After two valid grants the player has earned 12 coins. The third grant would add 11 more. Keep the total at 12 and inspect the proposed grant in the failure report.

```lean
import Gamelib.Logic.Contract
open Gamelib

def grants : Gamelib.System Nat Nat Nat :=
  ⟨0,fun balance n => some ⟨balance+n,[n]⟩⟩

def cap : Contract Nat Nat Nat := .increasesByAtMost "grant" id 10

#guard match grants.monitorFold [cap] (· + ·) 0 [5,7,11,2] with
  | .error (f,total) => f.index == 3 && f.before == 12 && total == 12 &&
      f.violations == ["grant"] && f.outcome.any (·.signals == [11])
  | _ => false

def first := grants.monitorFold [cap] (· + ·) 0 [5,7]
#guard match first with
  | .ok (state,total) =>
    match grants.monitorFoldFrom [cap] (· + ·) 3 state total [11,2] with
    | .error (f,earned) => f.index == 3 && earned == 12
    | _ => false
  | _ => false
```

`monitorFold` returns the final state and summary on success. It stops at the first rejection or contract violation. The failure includes every violated label in rule order. The summary includes only earlier steps that passed all checks.

Start `monitorFoldFrom` with the next input index, current state and summary. The first input in a fresh recording has index 1. After a successful chunk, advance the index by the number of inputs in that chunk. `monitorFoldFrom_append` proves this agrees with checking the combined recording. `monitorFoldFrom_eq` proves agreement with `monitorFrom` on the failure or final result. `monitorFoldFrom_error` identifies the successful prefix and proves that its events account for the reported summary.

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

## Document model assumptions

If you model a successful chase as a single transition, state in the proof that you assume the player can complete the chase. To verify that the player can reach the exit, include movement speed and collision rules in the model.

## Compose design requirements

```lean
import Gamelib.Tactic
open Gamelib

def stock : Specification Nat :=
  .ofChecks "stock" [⟨"positive",fun n => 0 < n⟩] ["review opening quantity"]
def price : Specification Nat := .ofChecks "price" [⟨"cap",fun n => n ≤ 10⟩]
def offer : Specification (Nat × Nat) :=
  (stock.on Prod.fst).combine (price.on Prod.snd)

example : offer.Valid (1,10) := by
  simp only [offer,stock,price,game_simps]
  decide
```

Use `Specification.on` to read a subsystem from shared state. `combine` keeps the requirements and review notes of both components. A validity proof covers formal requirements only. `Specification.ofChecks_iff` connects executable checks to the proof through `Check.failures`. The default diagnostic labels for `objective` and `invariant` are now `reachable objective` and `state invariant`.

## Distinguish sampled histories from exhaustive checks

```lean
import Gamelib.Logic.Specification
open Gamelib

def allowed (limit spent : Nat) := decide (spent ≤ limit)
def checks : List (Check (Nat × Nat)) := [⟨"reserve",fun x => x.2 < x.1⟩]
#guard (Rulebook.audit allowed checks 1 [0,2]).passed
#guard (Rulebook.audit allowed checks 1 [0,1,2]).violations == [(1,["reserve"])]

example : ¬(Rulebook.ofChecks allowed checks).Valid 1 := by
  rw [← Rulebook.exhaustive_iff allowed checks 1 [0,1] [] (by
    intro n h
    simp [allowed] at h
    simp
    omega)]
  decide
```

The first sample omits the only failing history. Spending two units is impossible, so it contributes neither a violation nor a witness. An audit passes only if at least one sampled history is possible and every possible sampled history satisfies every check. To conclude `Rulebook.Valid`, supply evidence that the sample includes every possible history for this design.
