import VersoManual
import Gamelib.Physics.BallisticLanding
import Gamelib.Space.Itinerary
import Gamelib.Tactic.DesignTrace
import Gamelib.Tactic.RuleSuite
import Gamelib.Verification.DialogueKnowledge
import Gamelib.Verification.Markov.Power
import Gamelib.Core.CheckTable
import Gamelib.Core.Foundation.Checks
import Gamelib.Logic.BandImpact
import Gamelib.Logic.Bands
import Gamelib.Logic.Contract
import Gamelib.Logic.Decision
import Gamelib.Logic.Specification
import Gamelib.Simulation.Checked
import Gamelib.Simulation.Clock
import Gamelib.Simulation.ClockCues
import Gamelib.Simulation.Dynamics
import Gamelib.Simulation.Recording
import Gamelib.Simulation.Recording.Basic
import Gamelib.Tactic.Logic
import Gamelib.Verification.Ambiguity
import Gamelib.Verification.Branch
import Gamelib.Verification.Disclosure
import Gamelib.Verification.Inquiry
import Gamelib.Verification.Observation
import Gamelib.Verification.Model
import Gamelib.Verification.ReplayAudit
import Gamelib.Verification.Search
import Gamelib.Verification.SignalRoute

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Verification guide" =>
%%%
tag := "verification"
%%%

# Find overlapping rules
%%%
tag := "verification-1-find-overlapping-rules"
%%%

The input 10 satisfies both `≤ 10` and `≥ 10`. In a [decision table](https://github.com/yunik1004/gamelib/blob/main/Gamelib/Logic/Decision.lean), `explain` returns the first match, `low`. Use `audit` to find both matches, then change the first condition to `< 10`.

Import `Gamelib.Logic.Decision`.

```lean
namespace VerificationExamples.FindOverlappingRules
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
end VerificationExamples.FindOverlappingRules
```

A result of `unique = true` means each input in the sample matches exactly one row and all row names are distinct. This example covers 9, 10 and 11. Check `unused` for rows the sample never selects.

## Find a playable route to a choice
%%%
tag := "verification-find-a-playable-route-to-a-choice"
%%%

Use {name Gamelib.Decision.branch}`Decision.branch` to check a row from the initial state. Pass the allowed inputs, the maximum number of inputs and the zero-based row index. Labels may repeat.

Import `Gamelib.Verification.Branch.Decision`.

```lean
namespace VerificationExamples.FindAPlayableRouteToAChoice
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
end VerificationExamples.FindAPlayableRouteToAChoice
```

After `read`, both `ask` rows accept the same input. Row 1 wins. Row 2 can never win, so the player cannot enter state 2 to leave.

Use `blocker start i path` to identify the earlier row that won over row `i` on the last input. Both rows here have the label `ask`. The index identifies the winner even when labels repeat. You get `none` for an empty or rejected path, a missing row, a false guard or a win by row `i`.

One loss can coexist with a win on another path. Use `branch` to check whether the row ever wins. For a `shadowed` result, `shadowed_blocker` proves that an earlier row won on the returned path. Different rows may win elsewhere. Search with `rows.blocks i j` to find a shortest path where row `j` takes priority over row `i` while both accept.

`branch_sound` proves that `selected` gives a shortest winning path and `shadowed` gives a shortest path satisfying the guard while ruling out a win at any depth. Both paths include the final input. For `disabled`, `disabled_guard` proves the guard stays false after every playable sequence. All guarantees use the supplied inputs. A `cutoff` rules out wins only through the bound. Check the index for `unknownRow`. Treat `invalidCertificate` as inconclusive.

For any `System`, use `findTransition` with a predicate on the prior state, input and resulting change. It can find a signal even when the action leaves the state unchanged. Rejected actions never trigger the predicate.

## Check every natural number
%%%
tag := "verification-check-every-natural-number"
%%%

Use {name Gamelib.Band}`Band` for rules with constant outputs on half-open ranges. Membership can change at a start or an exclusive stop. `Band.representative` proves that every input has the same matching labels as one of those boundaries or zero.

Import `Gamelib.Logic.Bands.Table`.

```lean
namespace VerificationExamples.CheckEveryNaturalNumber
open Gamelib

def prices : List (Band Nat) :=
  [⟨"free", 0, some 5, 0⟩, ⟨"paid", 5, none, 10⟩]

example (level : Nat) : ((Band.table prices).labels level).length = 1 :=
  (Band.partitioned_iff prices).mp (by decide) level

def charge := Band.resolve prices (by decide)
#guard charge 4 == 0 && charge 5 == 10

def gap := [Band.mk "free" 0 (some 4) 0, Band.mk "paid" 5 none 10]
#guard (Band.audit gap).gaps == [4]
end VerificationExamples.CheckEveryNaturalNumber
```

`Band.partitioned_iff` covers the unbounded tail as well. Each input must match exactly one row. Check `Band.audit` separately for duplicate labels or unused rows, including empty ranges.

## Compare two versions of a range table
%%%
tag := "verification-compare-two-versions-of-a-range-table"
%%%

A daily reward used to pay 10 coins through level 9, then 20 coins. A revision pays 15 coins at levels 5 through 11 and removes rewards from level 30 onward. The designer split the 15-coin rule at level 8. Players see no change at that split.

Import `Gamelib.Logic.Bands.Diff`.

```lean
namespace VerificationExamples.CompareTwoVersionsOfARangeTable
open Gamelib

def original : List (Band Nat) :=
  [⟨"starter",0,some 10,10⟩,⟨"regular",10,none,20⟩]
def revised : List (Band Nat) :=
  [⟨"intro",0,some 5,10⟩,⟨"early",5,some 8,15⟩,⟨"middle",8,some 12,15⟩,
   ⟨"regular",12,some 30,20⟩]

def changes := Band.diff original revised
#guard changes.map (fun r => (r.first,r.stop,r.output)) ==
  [(5,some 10,some 10,some 15),(10,some 12,some 20,some 15),(30,none,some 20,none)]
#guard (Band.table changes).run 8 == some (some 10,some 15)
#guard (Band.table changes).run 12 == none
#guard (Band.table changes).run (10^40) == some (some 20,none)

-- Compare only whether a matching rule grants at least 15 coins.
def qualifies := Band.mapOutput (fun amount : Nat => decide (15 ≤ amount))
#guard (Band.diff (original.map qualifies) (revised.map qualifies)).map
    (fun r => (r.first,r.stop)) == [(5,some 10),(30,none)]
end VerificationExamples.CompareTwoVersionsOfARangeTable
```

:::table +header
*
  * Level
  * Previous reward
  * Revised reward
*
  * 5–9
  * 10
  * 15
*
  * 10–11
  * 20
  * 15
*
  * 30 or more
  * 20
  * No matching rule
:::

`Band.diff` compares the first matching output in each table. A label change alone leaves the result unchanged. A missing match differs from a match that pays zero. With overlapping rules, reordering can change the selected output. Use `Band.audit` to inspect overlaps separately.

`diff_spec` proves that every input with different results matches exactly one change row and every other input matches none. `diff_endpoints` proves that each reported interval is nonempty and its finite edges mark actual changes. `diff_empty` characterizes agreement over all natural numbers. The comparison tests rule boundaries and their predecessors, so a large level cap does not require scanning every level.

## Measure the impact of a reward change
%%%
tag := "verification-measure-the-impact-of-a-reward-change"
%%%

Suppose the same seven players claim one daily reward each under both {ref "verification-compare-two-versions-of-a-range-table"}[versions of the level table]. Three players gain five coins each, one loses five and one loses twenty. The other two keep their rewards.

:::table +header
*
  * Level
  * Players
  * Change per player
  * Total change
*
  * 2
  * 2
  * 0
  * 0
*
  * 5
  * 3
  * +5
  * +15
*
  * 10
  * 1
  * −5
  * −5
*
  * 30
  * 1
  * −20
  * −20
:::

Import `Gamelib.Logic.BandImpact`.

```lean
namespace VerificationExamples.MeasureTheImpactOfARewardChange
open Gamelib

def old : List (Band Nat) :=
  [⟨"starter",0,some 10,10⟩,⟨"regular",10,none,20⟩]
def new : List (Band Nat) :=
  [⟨"intro",0,some 5,10⟩,⟨"middle",5,some 12,15⟩,⟨"regular",12,some 30,20⟩]
def levels : Distribution Nat := ⟨[(2,2),(5,3),(10,1),(30,1)],by decide⟩
def changes := Band.impact old new levels
def coins (reward : Option Nat) : Rat := reward.getD 0
def loss (a b : Option Nat) := decide (coins b < coins a)

#guard changes.map (·.share) == [3/7,1/7,1/7]
#guard Band.affectedShare changes == 5/7
#guard Band.affectedShare changes loss == 2/7
#guard Band.affectedShare changes (fun _ b => b.isNone) == 1/7
#guard Band.meanChange changes coins == -10/7
#guard Band.meanAmong? changes coins == some (-2)
#guard Band.meanAmong? changes coins loss == some (-25/2)
end VerificationExamples.MeasureTheImpactOfARewardChange
```

`impact` keeps each changed range and its exact share of the supplied population, including ranges with zero weight. `affectedShare` uses the entire population as the denominator even when a test selects only losses. The example treats a missing reward as zero coins. Removing a rule that pays zero still changes coverage.

`meanChange` averages the signed change over all players. `meanAmong?` considers only players whose selected output changes and passes the optional test. It returns `none` when that group has zero weight. Use `weightedImpact` to supply a custom score for each changed pair.

`meanChange_eq` proves that the range totals give the difference between the new and old means. `meanAmong_eq` proves agreement with conditioning the input distribution. Both versions use the same level distribution. To compare independent reward distributions, see {ref "finite-compare-two-versions-of-a-reward-table"}[total variation].

## Budget compensation for a reward change
%%%
tag := "verification-budget-compensation-for-a-reward-change"
%%%

The seven players lose 10 coins in total after gains and losses cancel out. Restoring each player's previous reward takes 25 coins. The level 10 player needs 5 coins and the level 30 player needs 20. The three level 5 players keep their gains.

Use actual player counts for each level. Doubling every count preserves the shares but doubles the cost of full compensation. Choose a value in whole units for each reward, including missing rewards.

Import `Gamelib.Logic.BandImpact`.

```lean
namespace VerificationExamples.BudgetCompensationForARewardChange
open Gamelib

def old : List (Band Nat) :=
  [⟨"starter",0,some 10,10⟩,⟨"regular",10,none,20⟩]
def new : List (Band Nat) :=
  [⟨"intro",0,some 5,10⟩,⟨"middle",5,some 12,15⟩,⟨"regular",12,some 30,20⟩]
def levels : Distribution Nat := ⟨[(2,2),(5,3),(10,1),(30,1)],by decide⟩
def report := Band.impact old new levels
def plan := Band.compensation old new (·.getD 0) levels.entries
#guard Band.recipientShare report (·.getD 0) == 2/7
#guard Band.meanPayment report (·.getD 0) == 25/7
#guard plan.cost (plan.payment 0) == 25
#guard plan.minimumLoss 24 == 1
#guard plan.minimumLoss 25 == 0

def limit := plan.minimumLoss 16
#guard limit == 5
#guard plan.payment limit 10 == 0
#guard plan.payment limit 30 == 15
#guard plan.cost (plan.payment limit) == 15
#guard Band.meanPayment report (·.getD 0) limit == 15/7
#guard Band.recipientShare report (·.getD 0) limit == 1/7
#guard plan.recipients limit == 1
#guard plan.recipients 4 == 2
#guard plan.minimumLoss 17 == 4
end VerificationExamples.BudgetCompensationForARewardChange
```

Both fractions use all seven players as the denominator. Multiply by the original headcount to recover the payout and the number of recipients. `meanPayment_total` and `recipientShare_total` prove these identities for every loss limit. Keep the original counts when planning payments. Compacting a distribution can reduce its total weight.

With a budget of 16 coins, paying 15 to the level 30 player leaves both players short by 5. Reducing both losses to 4 requires one more coin per player, for a total of 17. By `cost_step`, each one-unit reduction costs exactly the number of recipients at the tighter limit. At a positive optimum, `remaining_lt_recipients` proves the remaining budget falls short of that amount.

`minimumLoss_spec` proves that the plan meets the budget and minimizes the largest unpaid loss. `payment_minimal` proves that no plan meeting the same limit costs less. Repeated entries add to the player count. Empty groups do not affect the limit.

# Find the first violation in a trace
%%%
tag := "verification-2-find-the-first-violation-in-a-trace"
%%%

Add 1, 2 and 3 to a counter that may increase by at most 2 per step. [System.monitor](https://github.com/yunik1004/gamelib/blob/main/Gamelib/Logic/Contract.lean) reports that the third input violates the `step` contract. The counter held 3 before that input.

Import `Gamelib.Logic.Contract`.

```lean
namespace VerificationExamples.FindTheFirstViolationInATrace
open Gamelib

def counter : Gamelib.System Nat Nat Unit :=
  ⟨0, fun s n => some ⟨s + n, []⟩⟩

def limit : Contract Nat Nat Unit :=
  Contract.increasesByAtMost "step" id 2

#guard (counter.monitor [limit] [1, 2]).isOk
private def checkResult1 : Bool :=
  match counter.monitor [limit] [1, 2, 3] with
    | .error f => f.index == 3 && f.before == 3 && f.violations == ["step"]
    | .ok _ => false
#guard checkResult1
end VerificationExamples.FindTheFirstViolationInATrace
```

`Failure.index` counts from 1. Use `outcome` and `violations` to identify the cause.

:::table +header
*
  * Cause
  * `outcome`
  * `violations`
*
  * The system rejected the transition
  * `none`
  * Empty list
*
  * The transition broke a contract
  * `some` with the transition result
  * Names of the contracts it broke
:::

Use {name Gamelib.System.invariant}`System.invariant` to prove a condition holds in every reachable state. Show that it holds in the initial state and that each successful transition preserves it.

## Prove that the pickup log matches every successful replay
%%%
tag := "verification-replay-projection"
%%%

The player starts with item 7 in the pickup log. Each pickup emits the item ID and a sound cue. Only item IDs belong in the log. The game rejects a second pickup of the same item.

Import `Gamelib.Simulation.Dynamics.Reachability`.

```lean
namespace VerificationExamples.PickupLog
open Gamelib

inductive Event where
  | pickup (item : Nat)
  | chime

def items : Event → List Nat
  | .pickup item => [item]
  | .chime => []

def game : Gamelib.System (List Nat) Nat Event where
  initial := [7]
  step log item :=
    if item ∈ log then none
    else some ⟨log ++ [item], [.pickup item, .chime]⟩

theorem logMatches {path : List Nat} {out : Change (List Nat) Event}
    (ok : game.replay path = some out) :
    out.state = [7] ++ out.signals.flatMap items := by
  apply game.replay_projection id items _ ok
  intro log _ item next step
  simp only [game] at step
  split at step
  · contradiction
  · cases step
    rfl

#guard (game.replay []).map Change.state == some [7]
#guard (game.replay [4,2]).map Change.state == some [7,4,2]
#guard (game.replay [4,4]).isNone
end VerificationExamples.PickupLog
```

The proof checks how each accepted action extends the log. `System.replay_projection` then covers every successful path, without a depth limit. A rejected action leaves no successful replay result to which the theorem applies.

Use `System.runFrom_induct` when the claim also depends on the actions themselves. Prove the empty case and the step from a reachable state, given the result for the remaining path. Use `System.runFrom_cons_iff` to split a successful nonempty run at its first action from any starting state.

## Find a shortest contract violation
%%%
tag := "verification-find-a-shortest-contract-violation"
%%%

A menu should emit one click for every accepted press. The second press closes the menu silently. The third key in the input list is unbound.

Import `Gamelib.Verification.Search`.

```lean
namespace VerificationExamples.FindAShortestContractViolation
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
private def checkResult1 : Bool :=
  match (menu false).monitor [click] ["open","close"] with
    | .error f => f.index == 2 && f.violations == ["one click"]
    | _ => false
#guard checkResult1
end VerificationExamples.FindAShortestContractViolation
```

`findBreach` checks contracts on accepted actions. A rejected input ends that branch. To check rejection feedback as well, use {ref "audio-check-feedback-on-accepted-and-rejected-inputs"}[`findInputIssue`].

The search keeps one shortest path per state and checks each outgoing action, including actions that lead to the same destination. Include any history needed by a rule in the state. Use `breach` for bounded trace enumeration when the state lacks a hash function or decidable equality.

`findBreach_sound` proves that a found path is a shortest accepted replay that fails monitoring. By `findBreach_last`, the failure index equals the path length and the report lists all failed labels in rule order. A cutoff rules out failures through the inclusive limit. An unreachable result rules them out at every depth for the listed inputs. With a proof that these inputs cover all enabled actions, `findBreach_unreachable` establishes the contracts on every reachable transition. An invalid certificate gives no verdict.

## Search several checks in one pass
%%%
tag := "verification-search-several-checks-in-one-pass"
%%%

Use `ReplayAudit` to check the opening state and accepted transitions. This example tracks inventory capacity and a missing pickup sound. The missing sound occurs first, so the combined search reports it even though capacity has priority on ties.

Import `Gamelib.Verification.ReplayAudit.Basic`.

```lean
namespace VerificationExamples.SearchSeveralChecksInOnePass
open Gamelib

def pickup : System Nat Unit String :=
  ⟨0,fun n _ => some ⟨n+1,[]⟩⟩

def capacity : ReplayAudit Nat Unit String Nat where
  initial n := if n > 1 then some n else none
  step _ _ out := if out.state > 1 then some out.state else none

def sound : ReplayAudit Nat Unit String String where
  step _ _ out := if out.signals.contains "pickup" then none else some "pickup"

def checks := capacity.combine sound
#guard checks.findIssue pickup [()] 2 == .found [()]
#guard checks.diagnose pickup [(),()] == some (.inr "pickup")
#guard checks.diagnose {pickup with initial := 1} [()] == some (.inl 2)
#guard checks.findIssue {pickup with initial := 2} [] 0 == .found []
end VerificationExamples.SearchSeveralChecksInOnePass
```

`.inl` carries the first check's diagnostic and `.inr` carries the second's. The search checks the opening once at depth zero. At each accepted input, it runs the second check only if the first passes. A rejected input stops that branch. Use `System.findInputIssue` when the rejection itself matters.

`combine_findIssue_spec` proves that a found path is shortest across the checks. `findIssue_last` identifies the failing transition or opening state. A cutoff excludes failures through the limit. If the listed inputs cover every enabled action, `findIssue_unreachable` establishes `Valid` for the opening and every reachable transition. Apply `combine_valid` to recover each component's guarantee.

## Check button availability against game rules
%%%
tag := "verification-button-availability"
%%%

A player can collect one reward, then reset the round. The collect button stays enabled after collection. The game rejects the second press. A separate layout disables reset even when the game accepts it.

Import `Gamelib.Verification.Observation.Coverage`, `Gamelib.Verification.Observation.Reports`.

```lean
namespace VerificationExamples.RewardButtons
open Gamelib

inductive Button where
  | collect | reset | preview
  deriving DecidableEq

def game : Gamelib.System Bool Button Unit where
  initial := false
  step
    | false, .collect => some ⟨true,[]⟩
    | true, .reset => some ⟨false,[]⟩
    | _, _ => none

def enabled (claimed : Bool) : Button → Bool
  | .collect => !claimed
  | .reset => claimed
  | .preview => false

def stale (claimed : Bool) (b : Button) := b == .collect || enabled claimed b
def locked (claimed : Bool) (b : Button) := b != .reset && enabled claimed b
def buttons : List Button := [.collect,.reset]

#guard game.findInputIssue (System.availabilityIssue stale) buttons 1 == .cutoff
#guard game.findInputIssue (System.availabilityIssue stale) buttons 2 ==
  .found [.collect,.collect]
#guard game.firstInputIssue (System.availabilityIssue stale) false [.collect,.collect] ==
  some (.unexpectedRejection .collect)
#guard game.firstInputIssue (System.availabilityIssue locked) false [.collect,.reset] ==
  some (.unexpectedAcceptance .reset)

def attempts (claimed : Bool) : List Button :=
  if claimed then [.collect,.reset] else [.collect]

#guard game.findInputIssueBy (System.availabilityIssue stale) attempts 1 == .cutoff
#guard game.diagnoseInputIssueBy (System.availabilityIssue stale) attempts 2 ==
  .rejected [.collect] true .collect (.unexpectedRejection .collect)
#guard game.diagnoseInputIssueBy (System.availabilityIssue locked) attempts 2 ==
  .failed [.collect] true .reset false [] (.unexpectedAcceptance .reset)

def label : System.AvailabilityIssue Button → String
  | .unexpectedRejection _ => "enabled but rejected"
  | .unexpectedAcceptance _ => "disabled but accepted"

def report := game.diagnoseInputIssueBy (System.availabilityIssue locked) attempts 2
#guard report.map label == .failed [.collect] true .reset false [] "disabled but accepted"
#guard (report.map label).diagnostic == some "disabled but accepted"
#guard (report.map label).route == .found [.collect,.reset]

def acceptedOnly (claimed : Bool) := buttons.filter (enabled claimed)
#guard game.findInputIssueBy (System.availabilityIssue stale) acceptedOnly 2 == .unreachable

example {s : Bool} (seen : game.Reachable s) (b : Button) :
    enabled s b = (game.step s b).isSome := by
  apply game.availability_eq enabled (actions := buttons) (limit := 2) _ _ seen
  · native_decide
  · intro claimed _ action h
    cases action <;> cases claimed <;> simp [buttons,enabled,game] at *

end VerificationExamples.RewardButtons
```

Use {name Gamelib.InputReport.map}`InputReport.map` to display a message while keeping the setup, state, input and response. {name Gamelib.System.diagnoseInputIssueBy_map}`System.diagnoseInputIssueBy_map` proves that formatting the result of a local search gives the same report as formatting each diagnostic during the search. For a fixed input list, use {name Gamelib.System.diagnoseInputIssue_map}`System.diagnoseInputIssue_map`.

{name Gamelib.System.availabilityIssue}`System.availabilityIssue` compares the enabled flag before the input with the game's response. The flag must come from the policy you want to check. Deriving it from the game step would make both sides agree by construction.

{name Gamelib.System.availability_eq}`System.availability_eq` uses an exhaustive result and a coverage proof. The list must include every action that either side allows at a reachable state. Both sides disable preview throughout the game, so the proof can omit it. Dropping reset would hide the locked layout's error.

{name Gamelib.System.findInputIssueBy}`System.findInputIssueBy` takes a list of attempts for each state. The example tries collection again after the first claim. Filtering the list to accepted actions hides the stale button. The resulting `.unreachable` applies only to that restricted search.

{name Gamelib.System.diagnoseInputIssueBy}`System.diagnoseInputIssueBy` shows how the two layouts fail. The game rejects the second collection. It accepts reset despite the locked layout. The depth includes that last attempt. {name Gamelib.System.findInputIssueBy_sound}`System.findInputIssueBy_sound` proves that the search finds a shortest fault among the listed attempts. A rejection ends the branch even when the check allows it.

For state-dependent choices, {name Gamelib.System.findInputIssueBy_clear_after}`System.findInputIssueBy_clear_after` checks a listed attempt following an accepted setup within the search bound. {name Gamelib.System.availabilityBy_eq}`System.availabilityBy_eq` proves agreement for every reachable state when the search is exhaustive and each local list covers the actions allowed by either side. A {ref "planning-table-buttons"}[transition table] can supply this coverage automatically.

For a custom diagnostic, {name Gamelib.System.findInputIssue_clear_after}`System.findInputIssue_clear_after` checks a listed attempt after an accepted sequence within the certified length. The final attempt counts toward the limit even if the game rejects it. {name Gamelib.System.findInputIssue_clear}`System.findInputIssue_clear` covers listed attempts at every reachable state when the search is exhaustive and includes all inputs the game accepts.

## Inspect the first stop in a recording
%%%
tag := "verification-inspect-the-first-stop-in-a-recording"
%%%

Use `ReplayAudit.inspect` to see where a recording stopped. In this game a pickup adds one token. The second pickup exceeds capacity. After two tokens the game rejects further pickups.

Import `Gamelib.Verification.ReplayAudit.Inspect`.

```lean
namespace VerificationExamples.InspectTheFirstStopInARecording
open Gamelib

def collect : System Nat Unit String :=
  ⟨0,fun n _ => if n < 2 then some ⟨n+1,["token"]⟩ else none⟩

def limit (maxTokens : Nat) : ReplayAudit Nat Unit String String where
  initial n := if n > maxTokens then some "opening stock" else none
  step _ _ out := if out.state > maxTokens then some "full" else none

#guard (limit 1).inspect collect [()] == .passed 1
#guard (limit 1).inspectFrom collect 1 8 [()] == .failed 8 1 () 2 ["token"] "full"
#guard (limit 1).inspect collect [(),(),()] == .failed 1 1 () 2 ["token"] "full"
#guard ((limit 1).map String.length).inspect collect [(),(),()] == .failed 1 1 () 2 ["token"] 4
#guard (limit 2).inspect collect [(),(),()] == .rejected 2 2 ()
#guard (limit 1).inspect {collect with initial := 2} [] == .opening 2 "opening stock"
end VerificationExamples.InspectTheFirstStopInARecording
```

Use {name Gamelib.ReplayAudit.map}`ReplayAudit.map` to convert diagnostics before checking a recording or {name Gamelib.ReplayReport.map}`ReplayReport.map` to convert an existing report. Both retain the input index, states and events.

`ReplayAudit.valid_iff_diagnose` relates validity on all reachable steps to the absence of a diagnostic on every finite recording. A rejected input ends the check, so the remaining suffix contributes no evidence.

Input indices start at zero. The report stops at the first failure or rejection. To resume after a clean prefix, pass its final state and the next input index to {name Gamelib.ReplayAudit.inspectFrom}`ReplayAudit.inspectFrom`. It skips the opening check.

:::table +header
*
  * Report
  * What it records
*
  * `.passed state`
  * Every input ran and all checks passed.
*
  * `.opening state error`
  * The initial check failed before any input.
*
  * `.rejected index before action`
  * The game rejected this input after a clean prefix.
*
  * `.failed index before action after signals error`
  * The game accepted the input and the check failed. The signals belong to that input alone.
:::

`report.diagnostic` gives the same result as `diagnose`, which returns `none` for both a rejection and a complete pass. `inspect_passed_iff` proves that a pass requires a successful replay ending in the reported state and no diagnostic. `inspect_spec` connects the reported input and snapshots to the game. For a failure at index `i`, `inspect_failed_prefix` proves that `path.take (i+1)` yields the same report. For a shortest path from `findIssue`, `findIssue_inspect` places the error at the opening or the final input.

## Find a specific first error or rejection
%%%
tag := "verification-find-a-specific-first-error-or-rejection"
%%%

A direct jump skips a checkpoint. Walking first allows a jump, but the landing sound then goes missing. Use `findStop` to reproduce the sound error even though a different failure needs fewer inputs.

Import `Gamelib.Verification.ReplayAudit.Basic`, `Gamelib.Verification.ReplayAudit.Stops`.

```lean
namespace VerificationExamples.FindASpecificFirstErrorOrRejection
open Gamelib

inductive Input where
  | walk | jump
  deriving DecidableEq

def course : System Nat Input String where
  initial := 0
  step s a := match s,a with
    | 0,.walk => some ⟨1,["step"]⟩
    | 0,.jump => some ⟨2,["land"]⟩
    | 1,.jump => some ⟨2,[]⟩
    | _,_ => none

def rules : ReplayAudit Nat Input String String where
  step s a out :=
    if a == .jump && s == 0 then some "checkpoint"
    else if out.signals.isEmpty then some "sound"
    else none

def keys : List Input := [.jump,.walk]
def silent : StopFilter Nat Input String String := .diagnostic (· == "sound")

#guard rules.findIssue course keys 2 == .found [.jump]
#guard rules.findStop course silent keys 2 == .found [.walk,.jump]
#guard rules.findStop course silent [.jump] 2 == .unreachable
#guard rules.findStop course {rejected := fun _ _ => true} keys 2 == .found [.walk,.walk]

def recording : List Input := [.walk,.jump,.walk]
#guard (rules.inspect course recording).trim recording == [.walk,.jump]
end VerificationExamples.FindASpecificFirstErrorOrRejection
```

A filter selects the first stop on each path. A rejected input or an earlier error closes the branch even when the filter ignores it. Combined audits still give the first check priority on ties. To include later errors, {ref "verification-report-failures-after-the-first-error"}[filter the full recording].

`StopFilter.diagnostic` tests opening and transition errors. For more context, supply `opening`, `failed` or `rejected` predicates. Omitted predicates return false. The search visits states by shortest distance, so predicates can inspect the current state and immediate result. Include any relevant history in the state.

`findStop_spec` proves shortest length among matches using the listed inputs. A cutoff excludes matches through the search limit. `ReplayReport.trim` drops unused inputs after the first stop. `inspect_trim` proves replaying this prefix yields the same report, and `findStop_trim` proves that a found path has no unused inputs.

## Report failures after the first error
%%%
tag := "verification-report-failures-after-the-first-error"
%%%

A pickup has no sound. The next pickup also exceeds capacity. Use `ReplayAudit.collect` to keep every check's diagnostic at each step and `timeline` to continue after a failure.

Import `Gamelib.Verification.ReplayAudit.Timeline`.

```lean
namespace VerificationExamples.ReportFailuresAfterTheFirstError
open Gamelib

def pickup : System Nat Unit String :=
  ⟨0,fun n _ => if n < 2 then some ⟨n+1,[]⟩ else none⟩

def sound : ReplayAudit Nat Unit String String where
  step _ _ out := if out.signals.contains "pickup" then none else some "silent"

def capacity : ReplayAudit Nat Unit String String where
  step _ _ out := if out.state > 1 then some "full" else none

def checks := ReplayAudit.collect [sound,capacity]
#guard checks.timeline pickup [(),(),(),()] ==
  [.failed 0 0 () 1 [] ["silent"],.failed 1 1 () 2 [] ["silent","full"],.rejected 2 2 ()]

def overflow := checks.filterMap (fun errors => errors.find? (· == "full"))
#guard overflow.findIssue pickup [()] 2 == .found [(),()]
#guard overflow.inspect pickup [(),()] == .failed 1 1 () 2 [] "full"

def counts := checks.filterEach fun msg => if msg == "full" then some 1 else none
#guard counts.timeline pickup [(),(),()] ==
  [.failed 1 1 () 2 [] [1],.rejected 2 2 ()]
end VerificationExamples.ReportFailuresAfterTheFirstError
```

`collect` preserves declaration order and duplicate messages. Checks must use the same diagnostic type. To mix types, map each diagnostic into a shared type with `check.filterMap (fun d => some (tag d))`. Use `combine` when you only need the first diagnostic at a given input.

`timeline` records opening errors, then every failed transition and the first rejection. It skips successful inputs. A rejection ends the recording because there is no next state. An empty timeline means the entire recording passed. `timeline_failed_iff` relates each reported transition to its input index, the state reached before it and the signals it emitted.

`filterMap` skips errors mapped to `none`. In the example, the first pickup still advances the game. `filterMap_findIssue` proves that a found path is shortest among paths containing a selected error. Use `findStop` when earlier errors should disqualify the path.

Use {name Gamelib.ReplayAudit.ofLists}`ReplayAudit.ofLists` when the opening and step checks already return lists. An empty list passes. {name Gamelib.ReplayAudit.filterEach}`ReplayAudit.filterEach` applies a selector to each entry and skips observations with no matches. It preserves order and duplicates. {name Gamelib.ReplayAudit.filterEach_findIssue}`ReplayAudit.filterEach_findIssue` covers any matching entry in the original timeline, including one after an unrelated failure at the same input.

## Find when a snapshot error returns
%%%
tag := "verification-snapshot-regressions"
%%%

A loadout starts with two missing icons and a missing label. The next screen reorders the warnings. A refresh restores both icons. Switching tabs loses one icon again. Comparing only with the opening count would miss the regression.

Import `Gamelib.Verification.ReplayAudit.Changes`.

```lean
namespace VerificationExamples.SnapshotChanges
open Gamelib

def screens : Gamelib.System Nat Unit String :=
  ⟨0,fun s _ => if s < 3 then some ⟨s+1,[]⟩ else none⟩

def warnings : Nat → List String
  | 0 => ["icon","label","icon"]
  | 1 => ["icon","icon","label"]
  | 2 => ["label"]
  | _ => ["label","icon"]

#guard (ReplayAudit.changes warnings).timeline screens [(),(),(),()] ==
  [.failed 1 1 () 2 [] ⟨[],["icon","icon"]⟩,
   .failed 2 2 () 3 [] ⟨["icon"],[]⟩,
   .rejected 3 3 ()]

def checkIcons : ReplayAudit Nat Unit String (List String) :=
  ReplayAudit.regressions warnings
#guard checkIcons.findIssue screens [()] 2 == .cutoff
#guard checkIcons.findIssue screens [()] 3 == .found [(),(),()]
#guard checkIcons.inspect screens [(),(),()] == .failed 2 2 () 3 [] ["icon"]

-- Ignore location changes when counting, but keep them in the report.
def located (s : Nat) : List (String × String) :=
  match s with
  | 0 => [("icon","left")]
  | 1 => [("icon","right")]
  | _ => [("icon","right"),("icon","bag")]

def byKind : ReplayAudit Nat Unit String (List (String × String)) :=
  ReplayAudit.regressionsBy Prod.fst located

#guard byKind.findIssue screens [()] 2 == .found [(),()]
#guard byKind.inspect screens [(),()] == .failed 1 1 () 2 [] [("icon","bag")]
end VerificationExamples.SnapshotChanges
```

{name Gamelib.ReplayAudit.changes}`ReplayAudit.changes` uses the opening list as a baseline. At each accepted input, {name Gamelib.IssueDelta.between}`IssueDelta.between` cancels matching occurrences from the front. The `added` list keeps destination order and `removed` keeps source order. A removal means the check no longer reports that occurrence. A rule change can also remove a warning.

The list comparison resumes its scan for consecutive occurrences of the same key. Changing keys can restart the scan, so alternating keys can still take quadratic time. Use `IssueDelta.indexedBy` for large snapshots with many distinct keys.

The timeline uses `.failed` for every change, including decreases. Input indices start at zero. {name Gamelib.ReplayAudit.regressions}`ReplayAudit.regressions` reports only increases relative to the preceding state. A rejected input ends the recording without a new snapshot. Use {ref "verification-report-failures-after-the-first-error"}[a full audit] to check the opening list itself.

The search depth includes the input that increases a count. {name Gamelib.ReplayAudit.regressions_clear_after}`ReplayAudit.regressions_clear_after` rules out an increase on each accepted step within the certified bound. {name Gamelib.ReplayAudit.regressions_bound}`ReplayAudit.regressions_bound` bounds every reachable count by its opening value when the audit is valid for all reachable transitions.

Use {name Gamelib.ReplayAudit.regressionsBy}`ReplayAudit.regressionsBy` to compare a stable key while keeping the original records. Here the first warning moves from left to right. The next input adds an icon warning in the bag. {name Gamelib.ReplayAudit.changesBy}`ReplayAudit.changesBy` also reports removals. Only the key needs decidable equality.

For each key, {name Gamelib.IssueDelta.betweenBy}`IssueDelta.betweenBy` pairs occurrences in list order. If the old list has one icon warning and the new list has two, the report keeps the second new record. Reversing the destination list changes which location appears. Include the location in the key when it identifies a distinct problem. {name Gamelib.ReplayAudit.regressionsBy_findIssue}`ReplayAudit.regressionsBy_findIssue` proves the search chooses the same route as a search on the keys alone.

## Locate failed checks in an asset catalog
%%%
tag := "verification-check-table"
%%%

Require a blue sword on both the character model and the equipment icon. The two checks share a message. Use the rule index to tell which view needs a correction, even when two catalog rows contain the same values.

Import `Gamelib.Core.CheckTable`.

```lean
namespace VerificationExamples.CheckTable
open Gamelib

inductive Sword where | blue | red deriving DecidableEq

structure Outfit where
  model : Option Sword
  icon : Option Sword

def blue : Check (Option Sword) := ⟨"blue sword", fun sword => sword == some .blue⟩
def checks := [blue.on Outfit.model, blue.on Outfit.icon]
def catalog : List Outfit :=
  [⟨some .blue,some .blue⟩, ⟨some .blue,none⟩, ⟨some .red,none⟩, ⟨some .blue,none⟩]

#guard Check.firstTableFailure? checks catalog == some ⟨1,1,"blue sword"⟩
#guard Check.tableFailures checks catalog ==
  [⟨1,1,"blue sword"⟩, ⟨2,0,"blue sword"⟩, ⟨2,1,"blue sword"⟩, ⟨3,1,"blue sword"⟩]
end VerificationExamples.CheckTable
```

Count rows and rules from zero. Row 1 lacks the icon sword. Row 2 also has a red sword on the model. {name Gamelib.Check.firstTableFailure?}`Check.firstTableFailure?` stops at the first failure. Use {name Gamelib.Check.tableFailures}`Check.tableFailures` to collect all failures in row order and then rule order.

By {name Gamelib.Check.tableFailures_eq_nil_iff}`tableFailures_eq_nil_iff`, an empty report means every supplied row passes every supplied check. This example checks catalog fields. It does not inspect rendered pixels.

## Compare large asset warning lists
%%%
tag := "verification-index-snapshot-warnings"
%%%

A catalog refresh can reorder thousands of warnings. Match them by asset ID while retaining the location of each new warning.

Import `Gamelib.Verification.ReplayAudit.Delta`.

```lean
namespace VerificationExamples.IndexWarnings
open Gamelib

def warnings (updated : Bool) : List (Nat × String) :=
  if updated then [(2,"bag"),(1,"hand"),(2,"belt")]
  else [(1,"hand"),(2,"bag")]

#guard IssueDelta.indexedBy Prod.fst (warnings false) (warnings true) ==
  ⟨[(2,"belt")],[]⟩

#guard IssueDelta.addedBy Prod.fst (warnings false) (warnings true) == [(2,"belt")]
#guard IssueDelta.indexedAddedBy Prod.fst (warnings true) (warnings false) == []
end VerificationExamples.IndexWarnings
```

Use {name Gamelib.IssueDelta.addedBy}`IssueDelta.addedBy` for additions alone. Its indexed version, {name Gamelib.IssueDelta.indexedAddedBy}`IssueDelta.indexedAddedBy`, counts the old keys once. Both take the key function, old list and new list in that order.

Import `Gamelib.Verification.ReplayAudit.Changes`.

```lean
namespace VerificationExamples.AuditWarnings
open Gamelib

def warnings (updated : Bool) : List (Nat × String) :=
  if updated then [(2,"bag"),(1,"hand"),(2,"belt")]
  else [(1,"hand"),(2,"bag")]

def refresh : Gamelib.System Bool Unit Unit := ⟨false,fun _ _ => some ⟨true,[]⟩⟩
def checkNew : ReplayAudit Bool Unit Unit (List (Nat × String)) :=
  ReplayAudit.indexedRegressionsBy Prod.fst warnings

#guard checkNew.inspect refresh [()] == .failed 0 false () true [] [(2,"belt")]
example : checkNew = ReplayAudit.regressionsBy Prod.fst warnings :=
  ReplayAudit.indexedRegressionsBy_eq _ _
end VerificationExamples.AuditWarnings
```

{name Gamelib.IssueDelta.indexedBy}`IssueDelta.indexedBy` counts occurrences by key in a hash table. The scan consumes the first matching record for asset 2 and reports the second. Pass `id` to match complete records. Only the key needs `DecidableEq` and `Hashable`.

{name Gamelib.ReplayAudit.indexedRegressionsBy}`ReplayAudit.indexedRegressionsBy` indexes the source snapshot for each accepted step. Use {name Gamelib.ReplayAudit.indexedChangesBy}`ReplayAudit.indexedChangesBy` to include removals. It builds a count table for each side. Each table stores one count per distinct key. Hash collisions can slow down lookups.

{name Gamelib.IssueDelta.indexedBy_eq}`IssueDelta.indexedBy_eq` proves equality with the {ref "verification-snapshot-regressions"}[list comparison], including record order and duplicates. The corresponding audit equalities preserve timeline entries and shortest search results.

## Reproduce an exact event sequence
%%%
tag := "verification-reproduce-an-exact-event-sequence"
%%%

A single input can emit several signals. Other inputs may move the player without emitting anything. Use `System.signalRoute` when the event order and final state both matter.

Import `Gamelib.Verification.SignalRoute`.

```lean
namespace VerificationExamples.ReproduceAnExactEventSequence
open Gamelib

def tour : System Nat String String where
  initial := 0
  step s key := match s, key with
    | 0, "enter" => some ⟨1, ["bell", "welcome"]⟩
    | 0, "skip" => some ⟨1, ["welcome"]⟩
    | 1, "leave" => some ⟨2, []⟩
    | _, _ => none

def keys := ["enter","skip","leave"]
#guard tour.signalRoute ["bell","welcome"] keys 2 (· == 2) == .found ["enter","leave"]
#guard tour.signalRoute ["welcome"] keys 2 (· == 2) == .found ["skip","leave"]
#guard tour.signalRoute ["bell"] keys 2 (· == 2) == .unreachable
end VerificationExamples.ReproduceAnExactEventSequence
```

The search counts inputs and compares the complete signal list, including repetitions. An empty target permits only silent steps. Pass `fun _ => true` to accept any final state. The search tracks the game state and the number of matched signals. It can revisit the same state after a different number of signals.

`signalRoute_spec` proves that a found path is shortest among paths using the listed inputs. A cutoff rules out matches through the input limit. An unreachable result rules out all matches. An invalid certificate gives no guarantee.

## Reproduce selected events or complete steps
%%%
tag := "verification-reproduce-selected-events-or-complete-steps"
%%%

A new build might add telemetry, rename controls or move an audio cue to a later input. Choose the comparison that matches the requirement.

Use `System.mapSignals` to select a channel. Return an empty list to drop an event, a singleton to rename it or several signals to expand it. The following check finds the shortest way to play the chime and reach the exit. It permits any number of telemetry events.

Import `Gamelib.Verification.SignalRoute`.

```lean
namespace VerificationExamples.ReproduceSelectedEventsOrCompleteSteps
open Gamelib

def tour : System Nat String String where
  initial := 0
  step s key := match s, key with
    | 0, "enter" => some ⟨1, ["log","bell","log"]⟩
    | 1, "leave" => some ⟨2, ["log"]⟩
    | _, _ => none

def audio := tour.mapSignals fun e => if e == "bell" then ["chime"] else []
#guard audio.signalRoute ["chime"] ["enter","leave"] 2 (· == 2) ==
  .found ["enter","leave"]
end VerificationExamples.ReproduceSelectedEventsOrCompleteSteps
```

`mapSignals_replay` proves that projection preserves the order of the selected signals. `mapSignals_endpoint` and `mapSignals_reachable` preserve input rejection, final states and reachability. `mapSignals_route` proves minimality against the original game's replays.

When a new build changes state, input and event types together, use `System.runFrom_translate`. Here a checkpoint stores the room number inside an optional state, wraps commands in `some` and records whether each event rings a bell. The proof covers every starting room and command list, including rejected commands.

Import `Gamelib.Simulation.Dynamics.Signals`.

```lean
namespace VerificationExamples.TranslateCommands
open Gamelib

def bells (events : List String) := events.map (· == "bell")

def checkpoint (game : Gamelib.System Nat String String) :
    Gamelib.System (Option Nat) (Option String) Bool where
  initial := some game.initial
  step room command := do
    let out ← game.step (← room) (← command)
    return ⟨some out.state,bells out.signals⟩

example (game : Gamelib.System Nat String String) (room : Nat) (commands : List String) :
    (checkpoint game).runFrom (some room) (commands.map some) =
      (game.runFrom room commands).map fun c => ⟨some c.state,bells c.signals⟩ := by
  apply game.runFrom_translate (checkpoint game) some some bells rfl
  · intro xs ys
    simp [bells]
  · intro s a
    simp [checkpoint]
    cases game.step s a <;> rfl
end VerificationExamples.TranslateCommands
```

The event translation must preserve the empty list and concatenation. Dropping every second event in each batch can violate this rule because the result depends on where one batch ends and the next begins.

Use `Observation.capture` when each event must occur on the same input as in a reference recording. It stores the initial observation and one entry per accepted input, including silent steps. `Observation.reproduce` finds inputs in a second game that match this recording. The games can use different input, state and event types.

Import `Gamelib.Verification.Observation.Reconstruction`.

```lean
namespace VerificationExamples.ReproduceSelectedEventsOrCompleteSteps2
open Gamelib

def old : System Bool Unit Bool :=
  ⟨false,fun s _ => some ⟨!s, if s then [] else [true]⟩⟩

def updated : System Nat String String where
  initial := 0
  step s key := match s, key with
    | 0, "skip" => some ⟨1, ["log"]⟩
    | 0, "open" => some ⟨1, ["log","chime"]⟩
    | 1, "close" => some ⟨0, []⟩
    | _, _ => none

def before : Observation Bool Bool Bool Bool := ⟨id,fun b => [b]⟩
def after : Observation Nat String Bool Bool :=
  ⟨(· == 1),fun e => if e == "chime" then [true] else []⟩

def reconstruct (keys : List String) :=
  (before.capture old [(),()]).map (after.reproduce updated keys)

#guard reconstruct ["skip","open","close"] == some (.found ["open","close"])
#guard reconstruct ["skip","close"] == some .unreachable
#guard after.capture updated ["open","open"] == none
end VerificationExamples.ReproduceSelectedEventsOrCompleteSteps2
```

`capture` returns `none` if any input fails. `record` retains the accepted prefix. `capture_length` proves that a successful recording has one entry per input after the initial observation, so the search uses that count as its depth limit. `reproduce_spec` covers the supplied inputs. `reproduce_found` proves that the returned path replays successfully and reproduces every recorded step. Multiple paths can give the same observations. A match establishes the observed states and events without identifying the original controls or hidden state.

## Check whether a recording identifies the inputs
%%%
tag := "verification-check-whether-a-recording-identifies-the-inputs"
%%%

Two buttons can produce the same observation and reach the same hidden state. Use `Observation.classifyRecording` before inferring which button the player pressed.

Import `Gamelib.Verification.Observation.Reconstruction`.

```lean
namespace VerificationExamples.CheckWhetherARecordingIdentifiesTheInputs
open Gamelib

def menu : System Nat String Unit where
  initial := 0
  step s key := match s, key with
    | 0, "enter" | 0, "tap" => some ⟨1,[]⟩
    | 1, "next" => some ⟨2,[]⟩
    | _, _ => none

def screen : Observation Nat Unit Nat Unit := ⟨id,fun _ => []⟩
def target : Nat × List (Nat × List Unit) := (0,[(1,[]),(2,[])])

#guard screen.classifyRecording menu ["enter","tap","next"] target ==
  .ambiguous ["enter","next"] ["tap","next"]
#guard screen.classifyRecording menu ["enter","next"] target == .unique ["enter","next"]
#guard screen.classifyRecording menu ["enter"] target == .impossible

#guard menu.otherRoute ["enter","next"] ["enter","tap","next"] 2 (· == 2) ==
  .found ["tap","next"]
end VerificationExamples.CheckWhetherARecordingIdentifiesTheInputs
```

`classifyRecording_spec` proves the classification for the supplied inputs. An ambiguous result gives two distinct paths that reproduce every frame. A unique result rules out every other input list. An impossible result excludes all matches. An invalid certificate gives no conclusion. The recording length bounds the search because each accepted input produces one frame.

For a state goal alone, `System.otherRoute` excludes one exact input list and finds a shortest alternative. A shorter prefix, a longer path with an extra loop or a path through the same states can qualify. The reference need not reach the goal. `otherRoute_spec` proves minimality and the usual depth guarantees. `markPath` tracks the matching input position until the first difference so that converging paths stay distinguishable.

## Find the shortest ambiguous recording
%%%
tag := "verification-find-the-shortest-ambiguous-recording"
%%%

Use `Observation.findAmbiguity` to test a recording format before collecting logs. This menu records a tone for either answer. Keeping the destination screen distinguishes the choices.

Import `Gamelib.Verification.Ambiguity`.

```lean
namespace VerificationExamples.FindTheShortestAmbiguousRecording
open Gamelib

def menu : System Nat String String where
  initial := 0
  step s key := match s, key with
    | 0, "open" => some ⟨1,[]⟩
    | 1, "accept" => some ⟨2,["tone"]⟩
    | 1, "decline" => some ⟨3,["tone"]⟩
    | _, _ => none

def keys := ["open","accept","decline"]
def sound : Observation Nat String Unit String := ⟨fun _ => (),fun e => [e]⟩
def screen : Observation Nat String Nat String := ⟨id,fun e => [e]⟩

#guard sound.findAmbiguity menu keys 1 == .cutoff
#guard sound.findAmbiguity menu keys 2 == .found ["open"] "accept" "decline"
#guard screen.findAmbiguity menu keys 3 == .unreachable
end VerificationExamples.FindTheShortestAmbiguousRecording
```

For `.found setup a b`, append `[a]` and `[b]` separately to the shared setup. Both input lists succeed and give the same observation after every step. No shorter pair does. To inspect a known state directly, use `sound.ambiguity? menu keys 1`.

The limit includes the differing input. A cutoff rules out ambiguous recordings through that length. A limit of zero yields a cutoff. An unreachable result proves uniqueness for successful paths of any length over the listed inputs. An invalid certificate leaves the question open.

Two different paths with the same recording must first diverge at a shared game state. The search visits reachable states in breadth-first order and compares the accepted inputs at each state. `findAmbiguity_spec` proves the result guarantees. `capture_injective` lets a proof recover equality of input lists from a shared recording after an exhaustive check. If every enabled input at each reachable state appears in the list, `System.run_covered` supplies the membership proof and `capture_injective_of_coverage` applies to all successful paths.

## Detect an early reveal
%%%
tag := "verification-detect-an-early-reveal"
%%%

A calendar announces a meeting in advance. The player learns the guest's identity in week four. A guest-specific sound in week three would give away the answer even if the calendar still hides the name.

Import `Gamelib.Verification.Disclosure.Output`.

```lean
namespace VerificationExamples.DetectAnEarlyReveal
open Gamelib.Disclosure

def guests := ["Ada","Sam"]
def weeks := [1,2,3,4,5]

def permit (week : Nat) (guest : String) :=
  if week == 4 then some guest else none

def preview (week : Nat) (guest : String) :=
  let label := if week < 4 then "Meeting" else guest
  let cue := if week == 3 then "arrival-" ++ guest else "bell"
  (label,cue)

def corrected (week : Nat) (guest : String) :=
  (if week < 4 then "Meeting" else guest, "bell")

#guard firstLeak? permit preview guests weeks == some ⟨[1,2],3,"Ada","Sam"⟩
#guard firstLeak? permit corrected guests weeks == none
#guard firstLeak? permit corrected guests [1,2,3,5] == some ⟨[1,2,3],5,"Ada","Sam"⟩
end VerificationExamples.DetectAnEarlyReveal
```

`permit` describes what the player may learn at each checkpoint. The check remembers earlier disclosures. A player who saw the introduction in week four may see the guest's name again in week five. A player who missed it still needs an introduction. Checkpoints run in list order, including repeats.

`firstLeak_some` proves that every earlier checkpoint passed and that the two reported scenarios share the entire permitted history through the failing step. Their outputs differ at that step. `firstLeak_none_iff` proves that a clean result is equivalent to `Safe` for the supplied scenarios and steps. A renderer that reads only the current permitted value can use `safe_render` for a proof over arbitrary scenario lists.

Include every channel the player can distinguish in the output, such as text, portraits, sounds and timing. To check a generated schedule, use valid tickets as scenarios and project each draw to the public fields for that checkpoint. The check cannot detect differences in omitted channels or scenarios. It also cannot detect a secret already implied by the permitted data.

## Check whether clues identify a guest
%%%
tag := "verification-check-whether-clues-identify-a-guest"
%%%

Four guests are possible. Ada and Bo meet in the garden. Ada and Cy meet in the morning. Either clue leaves two candidates. Together they identify Ada.

Import `Gamelib.Verification.Disclosure.Alternatives`.

```lean
namespace VerificationExamples.CheckWhetherCluesIdentifyAGuest
open Gamelib.Disclosure

def guests := ["Ada","Bo","Cy","Di"]
inductive Clue where
  | garden | morning
open Clue

def answer : Clue → String → Bool
  | garden, name => name == "Ada" || name == "Bo"
  | morning, name => name == "Ada" || name == "Cy"

#guard possible answer id guests [garden] "Ada" == ["Ada","Bo"]
#guard possible answer id guests [morning] "Ada" == ["Ada","Cy"]
#guard possible answer id guests [garden,morning] "Ada" == ["Ada"]
#guard firstBelow? answer id guests [garden,morning] 2 == some (2,"Ada")
#guard firstBelow? answer id guests [garden] 2 == none
end VerificationExamples.CheckWhetherCluesIdentifyAGuest
```

Pass the observation function, the secret to protect, the possible scenarios, the ordered checkpoints and the minimum number of distinct secrets. Here each scenario is a guest, so `id` selects the secret. If scenarios are shuffled schedules, select the guest from each schedule. Multiple schedules naming the same guest count as one possibility.

`firstBelow?` returns the shortest failing prefix length and a scenario that witnesses the failure. A length of zero means too few alternatives existed before the first clue. An empty scenario list returns `none` because there is no witness. The count says nothing about how likely each alternative is.

Adding clues can only remove possibilities, so the search groups scenarios by observation history and uses binary search over prefix lengths. `firstBelow_spec` proves minimality. `Safe.firstBelow_none` proves that when the permitted clues preserve the minimum and the output passes the disclosure check, the output preserves the minimum too.

## Check whether one guess becomes too likely
%%%
tag := "verification-check-whether-one-guess-becomes-too-likely"
%%%

Two guests remain possible throughout a clue sequence. Their odds can still change sharply. In the table below, routes 0 and 2 lead to Ada and routes 1 and 3 lead to Bo. The first clue rules out route 3. The second also rules out route 2.

Import `Gamelib.Verification.Disclosure`.

```lean
namespace VerificationExamples.CheckWhetherOneGuessBecomesTooLikely
open Gamelib Disclosure

def routes : Distribution Nat := ⟨[(0,1),(1,1),(2,7),(3,7)],by decide⟩
def guest (route : Nat) := if route % 2 == 0 then "Ada" else "Bo"
def clue (step route : Nat) : Bool := route + step ≤ 3

def adaOdds (seen : List Nat) :=
  posteriorProbability? clue guest routes seen 0 (· == "Ada")

#guard adaOdds [] == some (1/2)
#guard adaOdds [1] == some (8/9)
#guard adaOdds [1,2] == some (1/2)
#guard firstRisk? clue guest routes [1,2] 0 (3/4) == some (1,.above "Ada" (8/9))
#guard firstRisk? clue guest routes [1,2] 0 (8/9) == none
#guard firstRisk? clue guest routes [0] 4 1 == some (1,.impossible)
#guard firstExposure? clue guest routes [1,2] (8/9) == some (1,⟨3,"Bo",1⟩)
end VerificationExamples.CheckWhetherOneGuessBecomesTooLikely
```

Pass an actual scenario to specify the observations. Here route 0 gives the observations in the first two checks of `firstRisk?`. The last check supplies a hypothetical route 4 whose observation no route in the table can produce.

Use `posteriorProbability?` to check one guess. Each scenario stops at the first conflicting clue. `posteriorProbability_eq` proves agreement with querying the full posterior when secrets support equality. The direct query also works for secrets without an equality test.

`posterior` keeps scenarios that match the observed history and combines the weights for each secret. It returns `none` for a history of zero probability. `posterior_probability` proves the conditional probability formula for any event on secrets.

`firstRisk?` checks the prior at prefix length zero and then each prefix in order. It stops at an impossible history or the first supported secret whose probability strictly exceeds the limit. If several exceed it, the report uses the first in the conditioned table. `firstRisk_spec` proves the report and the inclusive bound at every earlier prefix. This check covers the supplied observation path.

Use `firstExposure?` to check all positive-weight routes together. Route 0 stays within the inclusive limit of `8/9`. On route 3 the first clue identifies Bo with certainty. The result records the number of clues, a route producing those observations, the guess and its exact probability. The guess can differ from the true answer on that route.

At each prefix, the audit computes one conditional distribution per distinct observation history. It checks the prior before the first clue. When several routes cross the limit together, it returns the first positive-weight route in table order. `firstExposure_spec` proves that every earlier prefix respects the limit on every supported route. A result of `none` extends that guarantee through the final clue.

## Find the fewest questions needed to solve a mystery
%%%
tag := "verification-find-the-fewest-questions-needed-to-solve-a-mystery"
%%%

Four guests can answer three yes-or-no questions. Ada and Bo work in the garden. Only Bo sings. Only Di paints. No fixed pair of questions identifies every guest. A player can ask about the garden first, then ask gardeners about singing and everyone else about painting.

Import `Gamelib.Verification.Inquiry.Search`.

```lean
namespace VerificationExamples.FindTheFewestQuestionsNeededToSolveAMystery
open Gamelib.Inquiry

inductive Question where
  | garden | sings | paints
  deriving DecidableEq
open Question

def reply : Question → String → Bool
  | garden, guest => guest == "Ada" || guest == "Bo"
  | sings, guest => guest == "Bo"
  | paints, guest => guest == "Di"

def guests := ["Ada","Bo","Cy","Di"]
def menu := [garden,sings,paints]
def plan := minimum? reply id menu guests

#guard plan.map Prod.fst == some 2
private def checkResult1 : Bool :=
  guests.all fun guest =>
    (plan.bind fun (n,tree) => run reply menu guest n tree) == some guest
#guard checkResult1
#guard (solve reply id menu 1 guests).isNone
#guard (minimum? reply id [garden,sings] guests).isNone
#guard ambiguity? reply id [garden,sings] guests == some ("Cy","Di")
#guard ambiguity? reply id menu guests == none
end VerificationExamples.FindTheFewestQuestionsNeededToSolveAMystery
```

`minimum?` returns the smallest worst-case question count and a decision tree that meets it. The second argument extracts the secret from a scenario. Use `id` when the player must identify the whole scenario. Multiple scenarios with the same secret can share a guess.

Each `Tree.ask` node maps possible replies to subtrees. A `Tree.guess` ends the inquiry for free. Replies can have more than two values. Questions stay available throughout the inquiry and each reply depends only on the question and scenario. `run` rejects unknown questions, missing replies and exhausted question budgets.

To diagnose an unsolvable menu, use `ambiguity?`. Cy and Di give the same replies about gardening and singing. No follow-up using those questions can separate them. Asking about painting distinguishes them. `ambiguity_some` proves that the reported scenarios have different secrets and agree on every available reply.

For a nonempty scenario list, `ambiguity_none_iff` proves that a clear report guarantees a strategy with unrestricted depth and spending. An empty list has no conflicting pair and no playable strategy. `solve` checks a supplied question budget, which can still be too small for a solvable menu.

`minimum_spec` proves optimality across all trees, including those that repeat questions. A useful question removes at least one scenario on every branch, so a solvable set of `n` scenarios needs at most `n-1` questions. A result of `none` from `minimum?` means the scenario list is empty or no tree can solve every case. The search can grow exponentially. Use small finite scenario sets and put promising questions early in the menu.

## Find the first broken branch in a mystery
%%%
tag := "verification-audit-an-inquiry"
%%%

A player asks whether a guest works in the garden. If the answer is yes, a second question distinguishes Ada from Bo. The draft omits the branch for Bo's reply.

Import `Gamelib.Verification.Inquiry.Audit`.

```lean
namespace VerificationExamples.AuditInquiry
open Gamelib.Inquiry

inductive Question where
  | garden | sings
  deriving DecidableEq, Repr
open Question

def reply : Question → String → Bool
  | garden, guest => guest != "Cy"
  | sings, guest => guest == "Bo"

def cost : Question → Nat
  | garden => 1
  | sings => 2

def menu := [garden,sings]
def guests := ["Cy","Ada","Bo"]
def draft : Tree Question Bool String :=
  .ask garden [(false,.guess "Cy"),(true,.ask sings [(false,.guess "Ada")])]

#guard firstIssue reply id menu guests 2 draft ==
  some (.failed "Bo" "Bo" ⟨[(garden,true),(sings,true)],.missing sings true⟩)
#guard firstIssueWith reply id menu cost guests 2 2 draft ==
  some (.failed "Ada" "Ada" ⟨[(garden,true)],.unaffordable sings 2 1⟩)
#guard (traceWith reply menu cost "Bo" 2 3 draft).spent cost == 3

def fixed : Tree Question Bool String :=
  .ask garden [(false,.guess "Cy"),
    (true,.ask sings [(false,.guess "Ada"),(true,.guess "Bo")])]
#guard firstIssueWith reply id menu cost guests 2 3 fixed == none
#guard trace reply menu "Cy" 2 fixed == ⟨[(garden,false)],.guess "Cy"⟩
end VerificationExamples.AuditInquiry
```

With two energy, Ada fails before the singing question. With three, Bo reaches the missing branch. The player pays for each answer, including the answer with no matching branch. A guess costs nothing. At each question, the checker tests the depth limit, menu membership and price in that order. If several branches match a reply, it takes the first.

Use `trace` or `traceWith` for one scenario. The trace keeps a wrong guess so you can compare it with the expected secret. `firstIssueWith` checks scenarios in list order. It returns `some .empty` for an empty list. `firstIssueWith_eq_none` proves that a clear report means every supplied scenario reaches the correct guess within both limits and the list is nonempty. It says nothing about branches those scenarios never visit.

## Minimize the cost of clues
%%%
tag := "verification-minimize-the-cost-of-clues"
%%%

A player has to identify a room on a two-by-two map. A scan reveals the exact room for seven energy. Asking for the floor or the side costs two energy each.

Import `Gamelib.Verification.Inquiry.Search`.

```lean
namespace VerificationExamples.MinimizeTheCostOfClues
open Gamelib.Inquiry

inductive Hint where
  | scan | floor | side
  deriving DecidableEq
open Hint

def reply : Hint → Nat → Nat
  | scan, room => room
  | floor, room => room / 2
  | side, room => room % 2

def cost : Hint → Nat
  | scan => 7
  | _ => 2

def rooms := [0,1,2,3]
def menu := [scan,floor,side]
def plan := minimumCost? reply id menu cost rooms

#guard (minimum? reply id menu rooms).map Prod.fst == some 1
#guard plan.map Prod.fst == some 4
#guard (solveWith reply id menu cost 1 4 rooms).isNone
#guard (solveWith reply id menu cost 2 4 rooms).isSome
private def checkResult1 : Bool :=
  rooms.all fun room =>
    (plan.bind fun (energy,tree) => runWith reply menu cost room 2 energy tree) == some room
#guard checkResult1
end VerificationExamples.MinimizeTheCostOfClues
```

`solveWith` takes the question limit and then the spending limit. Both are inclusive. Before searching, `solveWith` checks for indistinguishable scenarios using only questions whose individual cost fits the budget. A clear result still leaves the total path cost to check. `runWith` charges the question before following its reply. Free questions still consume one question. Guesses consume neither resource. Use a common integer unit for the costs.

`minimumCost?` finds the smallest budget that guarantees a correct guess in every scenario. Only the questions on the chosen path cost energy. The returned tree can use more questions than a tree optimized for depth. `minimumCost_spec` proves the cost bound against every finite tree, including trees with more questions than the search uses. An empty scenario list or an unsolvable menu returns `none`.

## Rule out a short question budget
%%%
tag := "verification-rule-out-a-short-question-budget"
%%%

A player can ask whether a guest is a specific person. There are 32 guests and 31 names on the menu. Every guest has a distinct reply pattern. If all replies are negative, the player needs all 31 questions to identify the last guest.

Import `Gamelib.Verification.Inquiry.Search`.

```lean
namespace VerificationExamples.RuleOutAShortQuestionBudget
open Gamelib.Inquiry

def guests := List.range 32
def names := List.range 31
def reply (name guest : Nat) := name == guest

#guard ambiguity? reply id names guests == none
#guard depthBound reply id names guests == 31
#guard (solve reply id names 30 guests).isNone
#guard budgetBound reply id names (fun _ => 2) guests 61 == (31,62)
#guard (minimumCost? reply id names (fun _ => 2) guests).map Prod.fst == some 62
end VerificationExamples.RuleOutAShortQuestionBudget
```

For each question, count how many scenarios fall outside its largest reply group. Take the largest of those counts. Along a path that keeps the largest remaining group, each question can exclude at most that many scenarios. A correct guess can cover at most the number of scenarios sharing the most common secret. `depthBound` divides the number that must be excluded by the maximum exclusions per question and rounds up. If no question separates any scenarios it returns zero. Use `ambiguity?` to check whether the menu can solve the mystery.

`budgetBound` uses only questions whose individual prices fit the supplied budget. It returns a lower bound on question count and that bound times the cheapest eligible price. A free question can make the spending bound zero. `Solves.depthBound_le` and `SolvesWith.bounds` prove these necessary conditions. The solvers check them before searching. Passing the checks does not guarantee a solution.

## Diagnose a recording that fails to replay
%%%
tag := "verification-diagnose-a-recording-that-fails-to-replay"
%%%

Use `System.diagnoseSignals` to separate a missing event sequence from a final state that the recording cannot reach. The returned path counts inputs. The reported count measures signals.

Import `Gamelib.Verification.SignalRoute`.

```lean
namespace VerificationExamples.DiagnoseARecordingThatFailsToReplay
open Gamelib

def tour : System Nat String String where
  initial := 0
  step s key := match s, key with
    | 0, "enter" => some ⟨1, ["bell", "welcome"]⟩
    | 1, "leave" => some ⟨2, []⟩
    | _, _ => none

def check (events : List String) (limit target : Nat) :=
  tour.diagnoseSignals events ["enter","leave"] limit (· == target)

#guard check ["bell","welcome"] 2 2 == .matched ["enter","leave"]
#guard check ["bell","welcome"] 1 2 == .cutoff 2 ["enter"]
#guard check ["bell","welcome"] 2 0 == .wrongState ["enter"]
#guard check ["bell","welcome","music"] 2 2 == .blocked 2 ["enter"]
#guard check ["bell"] 2 1 == .blocked 0 []
end VerificationExamples.DiagnoseARecordingThatFailsToReplay
```

Each input emits its entire batch. In the last check, the player cannot stop after the bell because the same input also emits the welcome.

:::table +header
*
  * Result
  * Guarantee for the supplied inputs
*
  * `.matched path`
  * A shortest replay emits exactly the recording and ends in the requested state.
*
  * `.blocked n path`
  * The path emits the first `n` signals. No path emits a longer prefix without extra or different signals.
*
  * `.wrongState path`
  * A shortest replay emits the full recording. Every replay that emits it misses the state condition.
*
  * `.cutoff n path`
  * The path emits a longest prefix through the input limit. No full match meets the state condition within that limit.
*
  * `.invalidCertificate`
  * The checks did not establish a result.
:::

Use `System.signalPrefix` to ignore the final state. It returns a shortest input sequence among the longest reproducible prefixes. `.exact` covers all input lengths. `.throughLimit` covers lengths up to the limit. `signalPrefix_spec` and `diagnoseSignals_spec` prove the bounds. `blocked_signals` and `wrongState_signals` give the corresponding replay guarantees.

## Seek and branch a gameplay recording
%%%
tag := "verification-seek-and-branch-a-gameplay-recording"
%%%

A player starts with five tokens, spends three at tick 2 and spends the remaining two at tick 6. Fork at tick 2 to try a cheaper final purchase. Both purchases at tick 2 stay in the branch.

Import `Gamelib.Simulation.Recording.Basic`.

```lean
namespace VerificationExamples.SeekAndBranchAGameplayRecording
open Gamelib

def shop : Gamelib.System Nat Nat Nat :=
  ⟨5,fun balance price =>
    if price ≤ balance then some ⟨balance-price,[price]⟩ else none⟩

def purchases := shop.recording.resume [⟨2,1⟩,⟨2,2⟩,⟨6,2⟩]

private def checkBranch : Bool :=
  purchases.toOption.any fun r =>
    let reader := r.prepare
    r.latest.state == 0 &&
    (reader.frame? 4).any (fun f =>
      f.state == 2 && f.count == 2 && f.signals == [⟨2,1⟩,⟨2,2⟩]) &&
    (reader.forkIndexed? 2).any fun ⟨branch,atCut⟩ =>
      branch.latest.count == 2 &&
      (atCut.resume [⟨6,1⟩]).toOption.any fun ⟨changed,after⟩ =>
        after.state? 6 == some 1 && reader.state? 6 == some 0 &&
        changed.latest.inputs == [⟨2,1⟩,⟨2,2⟩,⟨6,1⟩]
#guard checkBranch

private def checkResult1 : Bool :=
  purchases.toOption.any fun r =>
    let batch : Timeline Nat Nat := [⟨7,0⟩,⟨7,1⟩,⟨8,0⟩]
    match r.resume batch with
    | .error stop => stop.index == 4 && stop.reason == .rejected &&
        batch[stop.index - r.latest.count]? == some stop.input
    | _ => false
#guard checkResult1

private def checkIndexed : Bool :=
  (shop.recording.prepare.resume [⟨2,1⟩]).toOption.any fun ⟨_,reader⟩ =>
    (reader.resume [⟨2,2⟩,⟨6,2⟩]).toOption.any fun ⟨updated,after⟩ =>
      reader.state? 2 == some 4 && after.state? 2 == some 2 &&
      after.state? 6 == some 0 && updated.latest.count == 3
#guard checkIndexed
end VerificationExamples.SeekAndBranchAGameplayRecording
```

`game.recording` starts at tick zero. Timestamps label inputs and the signals they emit. The game advances only when it processes an action. Use a {ref "verification-advance-time-between-recorded-inputs"}[clocked recording] for state changes during idle gaps. Inputs at the same tick run in list order. `frame?` returns their final state and retains every input and signal, including duplicates. Use `Frame.currentSignals` for the action events at the frame's own tick. `Frame.signals` includes the full signal history through that frame.

For repeated queries, bind `let reader := r.prepare` once. The reader builds one index for `frame?`, `state?` and `fork?`. Each reader stays tied to one recording. `Reader.frame_eq`, `Reader.state_eq` and `Reader.fork_eq` prove that the indexed operations agree with the corresponding recording operations.

Use `reader.resume xs` to add inputs to an indexed recording. On success, unpack `⟨updated,after⟩` to get the new recording and its reader. An input at the latest tick replaces the indexed frame and keeps the earlier signals. The example queries both readers at tick 2 to show the difference. For a single input already processed by `r.resume [x]`, pass the proof of success to `reader.advance` to update the index without applying the input again.

For a long session, pass the new reader to the next batch. Keeping the old reader alive can force Lean to copy the index array on an update. `Reader.resume_eq` proves that each batch returns the same result as ordinary replay followed by index construction. `Reader.resume_append` covers consecutive batches.

`resume` checks each timestamp before calling the game rule. A decreasing timestamp reports `rewind previous`. A refused action reports `rejected`. Both errors include the input and its zero-based position across chunks. An error returns no partial recording. The original recording remains available for another attempt.

In the example, the player has already made three purchases. The game accepts a free item at tick 7 and rejects the next purchase. Its global index is 4. Subtract the prior count of 3 to find it at index 1 in `batch`. Use `Recording.resume_error_input` to prove this lookup for any failed batch. For an indexed batch, first apply `Reader.resume_error_iff` to obtain the same error for the source recording.

Use `reader.fork? cut` for the branch alone or `reader.forkIndexed? cut` for a pair `⟨branch,atCut⟩`. The latter keeps an index for the branch. `Reader.forkIndexed_eq` proves that the result agrees with preparing the branch after a plain fork. In the example the two readers report different balances at tick 6 because only the branch uses the cheaper purchase.

Both operations retain the last frame at or before the cut. The branch accepts new inputs from that frame's tick. To replace all the actions at a positive tick, fork one tick earlier. Use a fresh recording to replace tick-zero actions.

`System.recording_replay` proves that chronological input agrees with ordinary replay on success or failure, the final state and the signal sequence. `Recording.resume_frame` proves that a seek returns the frame obtained by replaying the input prefix through the requested tick. `resume_append` covers chunk boundaries, including failures.

## Advance time between recorded inputs
%%%
tag := "verification-advance-time-between-recorded-inputs"
%%%

A pool holds two charges and recovers one every three ticks. Spend both at tick zero. The next spend succeeds at tick 3 because the clock advances before the action. A second spend at tick 3 fails.

Import `Gamelib.Simulation.ClockCues`.

```lean
namespace VerificationExamples.AdvanceTimeBetweenRecordedInputs
open Gamelib

def pool : Recharge := ⟨2,3,by decide⟩
def game : Gamelib.System pool.State Nat Nat :=
  ⟨pool.full,fun s n => (s.spend? n).map fun after => ⟨after,[after.available]⟩⟩
def clock := Gamelib.System.Clock.recharge pool
def start := game.clockedRecording clock

#guard (start.resume [⟨0,2⟩,⟨3,1⟩]).toOption.any fun r =>
  let reader := r.prepare
  [2,3,5,6,9].map (fun t => (reader.state? t).map Recharge.State.available) ==
    [some 0,some 0,some 0,some 1,some 2]

private def checkResult1 : Bool :=
  match start.resume [⟨0,2⟩,⟨3,1⟩,⟨3,1⟩] with
    | .error stop => stop.index == 2 && stop.reason == .rejected
    | _ => false
#guard checkResult1
end VerificationExamples.AdvanceTimeBetweenRecordedInputs
```

Use `r.state?` for a single query. For repeated seeks, keep `r.prepare` as shown above. Binding the function `r.stateReader` alone can rebuild the index on each call. Each query starts at the last recorded frame through the requested tick and applies the remaining delay. `frame?` returns the stored frame itself. Queries leave the recording unchanged. A fork keeps the clock and continues evolving even when the branch receives no more inputs.

To advance two timers without recording inputs, pair a countdown with a counter. The countdown stops at zero while the counter keeps advancing. Pausing the pair freezes both values.

Import `Gamelib.Simulation.Clock`.

```lean
namespace VerificationExamples.PairedTimers
open Gamelib.System

def timers := (Clock.countdown.pair (Clock.byTick Nat.succ)).pausable

#guard timers.advance (false,3,0) 5 == (false,0,5)
#guard timers.advance (true,3,0) 5 == (true,3,0)
end VerificationExamples.PairedTimers
```

`System.Clock.byTick` accepts a one-tick state update. For long gaps, supply an `advance` function that handles the whole delay. Prove that zero ticks preserve state and that advancing by two delays agrees with advancing by their sum. `Clock.advance_ticks` proves equivalence to repeated single ticks. `Recording.resume_state` relates each query to the input prefix followed by those silent ticks.

Use a {ref "verification-read-clock-and-input-signals-together"}[clock observer] to emit signals for elapsed time. The optional clock parameter on `System.Recording` defaults to `Clock.idle`, preserving the behavior of `game.recording`.

## Read clock and input signals together
%%%
tag := "verification-read-clock-and-input-signals-together"
%%%

A charge returns at tick 3. The player spends it immediately. The state at the end of the tick has no charges, but the UI still needs both events in order.

Import `Gamelib.Simulation.ClockCues`.

```lean
namespace VerificationExamples.ReadClockAndInputSignalsTogether
open Gamelib

def pool : Recharge := ⟨2,3,by decide⟩
def game : Gamelib.System pool.State Nat Nat :=
  ⟨pool.full,fun s n => (s.spend? n).map fun after => ⟨after,[after.available]⟩⟩
def clock := Gamelib.System.Clock.recharge pool
def restored (_ : Nat) (before after : pool.State) : List String :=
  if before.available < after.available then ["ready"] else []

#guard ((game.clockedRecording clock).resume [⟨0,2⟩,⟨3,1⟩]).toOption.any fun r =>
  let reader := r.prepare
  let read := reader.signals restored
  read 0 4 == [⟨0,.inr 0⟩,⟨3,.inl "ready"⟩,⟨3,.inr 0⟩] &&
  read 4 10 == [⟨6,.inl "ready"⟩,⟨9,.inl "ready"⟩]
end VerificationExamples.ReadClockAndInputSignalsTogether
```

The observer receives the destination tick, the previous tick's final state and the state after one clock step. It runs before the new tick's actions. Tick zero has only action signals. The reader tags observer signals with `.inl` and action signals with `.inr`. Each group retains its order and duplicates. The observer runs at query time, so `Frame.signals` still contains just the signals emitted by actions.

Use `signalsAt` for one tick. Use `reader.signals` to reuse the prepared index across half-open queries. It seeks to the starting state and visits each requested tick, even if the observer emits nothing. Use `state?` for a distant state when you do not need intervening signals.

`signalReader_eq` proves agreement with individual tick queries. `signalReader_append` proves that adjacent queries concatenate without loss or duplication. `fork_signals` preserves both kinds of signals through the cut.

## Skip silent ticks in a recording
%%%
tag := "verification-skip-silent-ticks-in-a-recording"
%%%

An effect expires when its countdown reaches zero. The first input sets a duration of five ticks. The next input replaces the effect at tick 3, so the original expiry at tick 5 disappears. At tick 7 the replacement expires just before a new effect starts.

Import `Gamelib.Simulation.ClockCues`.

```lean
namespace VerificationExamples.SkipSilentTicksInARecording
open Gamelib Gamelib.System

def timer : Gamelib.System Nat Nat String :=
  ⟨0,fun _ duration => some ⟨duration,["start"]⟩⟩
def start := timer.clockedRecording .countdown

#guard (start.resume [⟨0,5⟩,⟨3,4⟩,⟨7,2⟩]).toOption.any fun r =>
  let reader := r.prepare
  let read := reader.readCues (.remaining 0 "expired")
  read 1 (10^12) == [⟨3,.inr "start"⟩,⟨7,.inl "expired"⟩,
    ⟨7,.inr "start"⟩,⟨9,.inl "expired"⟩]
end VerificationExamples.SkipSilentTicksInARecording
```

For a custom observer, pass a `Recording.Forecast` to `sparseReader`. `Forecast.next` takes a tick and the state after its inputs. Return an absolute tick at or before the next possible clock signal. Return `none` if the clock will stay silent until another input. The `quiet` proof covers every intervening transition assuming no new inputs. An early estimate costs an extra check. Every input tick interrupts the forecast, even if the previous state predicted permanent silence.

`sparseReader_eq` proves equality with `signalReader` for every range, including empty and reversed ranges. Use `reader.sparseSignals` for a custom forecast or `reader.readCues` for built-in cues. Both reuse the same index as `reader.state?`. The cost depends on the number of input ticks and predicted candidates, plus the cost of advancing the clock and computing each forecast. Use a direct clock advance for long jumps.

## Combine timer and resource signals
%%%
tag := "verification-combine-timer-and-resource-signals"
%%%

An effect lasts three ticks. Energy starts at 3 and increases by 2/3 per tick. At tick 3 the effect expires and energy reaches 5. The timer signal comes first because the timer is the left component.

Import `Gamelib.Simulation.ClockCues`.

```lean
namespace VerificationExamples.CombineTimerAndResourceSignals
open Gamelib Gamelib.System

def energy : Tuning := ⟨"energy","points",0,3,6⟩
def game : Gamelib.System (Nat × energy.Level) Unit Unit :=
  ⟨(3,energy.initialLevel (by decide)),fun _ _ => none⟩
def clock := Clock.countdown.pair (Clock.level energy (2/3))
def timer := (Clock.Cues.remaining 1 "warning").append (.remaining 0 "expired")
def charged := Clock.Cues.reached energy (2/3) (.atLeast 5) "charged"

#guard let read := (game.clockedRecording clock).readCues (timer.pair charged)
  read 0 20 == [⟨2,.inl "warning"⟩,⟨3,.inl "expired"⟩,⟨3,.inl "charged"⟩]
end VerificationExamples.CombineTimerAndResourceSignals
```

Use `append` for observers on the same clock and `pair` for independent clocks on a pair of states. Both preserve declaration order and duplicates. `map` converts the payload, for example `(Clock.Cues.restored pool).map some` wraps the available charge count in an option. For a custom state structure, `onState` takes a projection and a proof that advancing the whole state advances that component by the same duration.

`remaining` fires when a countdown crosses the threshold from above. `reached` fires on entry into an inclusive `atLeast` or `atMost` condition. Starting inside the condition emits nothing. The signed rate stays constant between inputs and the level stops at its bounds. `Tuning.Level.waitFor` returns the earliest delay satisfying the condition, including zero, or `none` for an unreachable target. `waitFor_spec` proves this timing rule.

`Clock.Cues.restored` uses the {ref "recharge-size-a-pool-of-rechargeable-uses"}[serial recharge policy]. Use {ref "recharge-signal-parallel-charge-returns"}[`Clock.Cues.parallelRestored`] when each use has its own timer. Both use `Clock.Cues.increased`, which takes a count, a wait function and a proof that the wait gives the first delay satisfying a requested count. Each observer includes its forecast. `Recording.readCues_eq` proves agreement with a per-tick read for any combination.

## Switch a resource rate during play
%%%
tag := "verification-switch-a-resource-rate-during-play"
%%%

Energy starts at 3 and rises by 1/2 per tick. At tick 2 it reaches 4 just before the rate changes to −1/2. The level holds at 3 from tick 4 through tick 8. A new rate of 2/3 then takes it past 4 at tick 10.

Import `Gamelib.Simulation.ClockCues`.

```lean
namespace VerificationExamples.SwitchAResourceRateDuringPlay
open Gamelib Gamelib.System

def energy : Tuning := ⟨"energy","points",0,3,6⟩
def game : Gamelib.System energy.Level Unit Unit :=
  ⟨energy.initialLevel (by decide),fun _ _ => none⟩
def rates := Clock.level energy
def start := (game.withModes (1/2 : Rat)).clockedRecording (.byMode rates)
def charged := Clock.Cues.byMode rates fun rate =>
  Clock.Cues.reached energy rate (.atLeast 4) "charged"

#guard (start.resume [⟨2,.inl (-1/2)⟩,⟨4,.inl 0⟩,⟨8,.inl (2/3)⟩]).toOption.any fun r =>
  (r.state? 9).any (fun s => s.2.val == 11/3) &&
  r.readCues charged 0 20 == [⟨2,.inl "charged"⟩,⟨10,.inl "charged"⟩]
end VerificationExamples.SwitchAResourceRateDuringPlay
```

`withModes` stores the mode alongside the game state. An `.inl` input selects a mode without emitting an action signal. An `.inr` input runs the underlying game rule. `Recording.switch_state` proves that the old mode governs elapsed time through the switch tick. Changes at the same tick run in input order with zero time between them.

`Clock.byMode` accepts any function from modes to clocks on the same state type. `Clock.Cues.byMode` selects the corresponding observer and forecast. Use {ref "verification-charge-for-a-mode-switch"}[modeRules] to check permission, charge a cost or emit a signal.

## Charge for a mode switch
%%%
tag := "verification-charge-for-a-mode-switch"
%%%

Entering the shop costs three credits. The player earns one credit per tick outside and two inside. At tick 2 the player keeps both credits after a failed attempt. At tick 3 the entry fee consumes the entire balance. The next input at that tick sees the new mode and an empty balance.

Import `Gamelib.Simulation.Checked`.

```lean
namespace VerificationExamples.ChargeForAModeSwitch
open Gamelib

inductive Refusal where
  | unchanged | entryCost | inactive | insufficient
  deriving DecidableEq

def shop : Gamelib.System Nat Nat String :=
  ⟨0, fun n price => if price ≤ n then some ⟨n-price,["spent"]⟩ else none⟩

def switchMode (old target : Bool) (n : Nat) :
    Except Refusal (Change Nat String) :=
  if old == target then .error .unchanged
  else if !target then .ok ⟨n,[]⟩
  else if n < 3 then .error .entryCost
  else .ok ⟨n-3,["entered"]⟩

def rules := shop.modeRules false switchMode .insufficient
  (fun active _ _ => if active then .ok () else .error .inactive)

def clock : Gamelib.System.Clock (Bool × Nat) :=
  .byMode fun active => .byTick (· + (if active then 2 else 1))

def path : Timeline Nat (Bool ⊕ Nat) :=
  [⟨2,.inl true⟩, ⟨3,.inl true⟩, ⟨3,.inr 1⟩, ⟨4,.inr 1⟩]

#guard ((rules.reporting.clockedRecording clock).resume path).toOption.any fun r =>
  r.latest.state == (true,1) &&
  r.latest.signals == [⟨2,.inl .entryCost⟩, ⟨3,.inr "entered"⟩,
    ⟨3,.inl .insufficient⟩, ⟨4,.inr "spent"⟩]

-- Skip the refused purchase and keep the entry at the same tick.
def start := rules.strict.clockedRecording clock

private def checkResult1 : Bool :=
  match rules.diagnose start (path.drop 1) with
    | .ok _ => false
    | .error f =>
      f.stop.index == 1 && f.cause == .refused (true,0) .insufficient &&
      (f.retry []).toOption.any fun done =>
        done.latest.state == (true,1) &&
        done.latest.signals == [⟨3,"entered"⟩, ⟨4,"spent"⟩]
#guard checkResult1

def orders : Timeline Nat (Bool ⊕ Nat) :=
  [⟨3,.inl true⟩, ⟨5,.inr 5⟩, ⟨5,.inr 2⟩]

private def checkResult2 : Bool :=
  match rules.diagnose start orders with
    | .ok _ => false
    | .error f =>
      let edits := [[⟨5,.inr 3⟩], [], [⟨5,.inr 1⟩], [⟨5,.inr 2⟩]]
      (f.repair? edits (fun r => r.latest.state.2 ≤ 1)).any fun (edit,done) =>
        edit == [⟨5,.inr 1⟩] && done.latest.state == (true,1)
#guard checkResult2
end VerificationExamples.ChargeForAModeSwitch
```

The switch function handles every mode request, including a request for the current mode. For purchases, the guard checks membership first. If it succeeds and the shop returns `none`, the player receives `.insufficient`.

Use `rules.reporting` to record a refusal as an `.inl` signal and continue. Game signals use `.inr`. A refusal preserves the state after the clock advances. A timestamp earlier than the last input still stops playback. Use `rules.strict` to stop at the first refusal with `.rejected` and the zero-based input index.

Use `rules.diagnose` on a strict recording to recover from a failure. The example starts at tick 3. Entry succeeds, then the purchase fails at the same tick. The saved `prefixLog` keeps the entry. Use `f.retry []` to skip the purchase or pass a list of replacement inputs. The retry includes the untouched tail. The saved log ends at the last accepted input. For a refusal, `.refused before reason` gives the state after the elapsed delay. A retry advances the clock from the saved log, so do not apply the delay manually. A rewind stops before the rule runs.

`diagnose_eq` proves agreement with strict replay after mapping failures to `Interruption.stop`. `diagnose_prefix` proves that the accepted inputs, failed input and remaining inputs reconstruct the submitted batch. `diagnose_cause` verifies the rewind or the exact state and refusal reason.

In `orders`, the player has four credits for two purchases at tick 5. The first price of five fails. `f.repair?` tries replacements in list order. Paying three leaves too little for the second purchase. Skipping the first purchase leaves two credits, exceeding the final balance limit of one. Paying one works, so the search stops there.

Each candidate starts from the same saved recording. Omit the final predicate to accept any successful replay. `retry_eq` proves that an edit gives the same result as replaying the edited batch from the start, including any subsequent failure. `Interruption.repair_first` proves selection order. By `Interruption.repair_none`, a failed search rules out only the supplied candidates.

For untimed runs, `Checked.reporting_strict` proves that applying `Checked.accepted` to the reporting result recovers the strict result. It returns `none` if any input failed.

## Pause a clock without blocking input
%%%
tag := "verification-pause-a-clock-without-blocking-input"
%%%

A timer starts at four ticks. Pause it after two ticks, reset it to three while paused and resume at tick 10. It expires at tick 13.

Import `Gamelib.Simulation.ClockCues`.

```lean
namespace VerificationExamples.PauseAClockWithoutBlockingInput
open Gamelib Gamelib.System

def timer : Gamelib.System Nat Nat String :=
  ⟨4,fun _ duration => some ⟨duration,["reset"]⟩⟩
def start := (timer.withModes false).clockedRecording Clock.countdown.pausable
def expiry := (Clock.Cues.remaining 0 "expired").pausable

#guard (start.resume [⟨2,.inl true⟩,⟨6,.inr 3⟩,⟨10,.inl false⟩]).toOption.any fun r =>
  r.state? 9 == some (true,3) &&
  r.readCues expiry 0 20 == [⟨6,.inr "reset"⟩,⟨13,.inl "expired"⟩]
end VerificationExamples.PauseAClockWithoutBlockingInput
```

`true` freezes clock evolution. `Cues.pausable` suppresses clock signals until the next mode change. The game can still accept or reject actions. The observer receives global tick numbers after resuming.

## Summarize a long replay
%%%
tag := "verification-summarize-a-long-replay"
%%%

Each room grants two rewards. Sum the rewards as the player collects them and carry the room number and total into the next chunk.

Import `Gamelib.Simulation.Dynamics.Basic`.

```lean
namespace VerificationExamples.SummarizeALongReplay
open Gamelib

def rooms : Gamelib.System Nat Nat Nat :=
  ⟨0,fun next room =>
    if room == next then some ⟨next+1,[10,room]⟩ else none⟩

def firstChunk := rooms.foldSignals (· + ·) rooms.initial 0 [0,1]
#guard firstChunk == some (2,21)
private def checkResult1 : Bool :=
  firstChunk.bind (fun (s,total) => rooms.foldSignals (· + ·) s total [2]) ==
    some (3,33)
#guard checkResult1
#guard rooms.foldSignals (· + ·) rooms.initial 0 [0,1,2] == some (3,33)
#guard rooms.foldSignals (· + ·) rooms.initial 0 [0,1,3] == none
end VerificationExamples.SummarizeALongReplay
```

Use `System.endpoint` for the final state, `foldSignals` for a running summary, and `replay` for the complete event list from the initial state. All three return `none` on a rejected input. An empty chunk leaves the state and accumulator unchanged.

`foldSignals_eq` proves that the summary equals a left fold over the ordered events of `runFrom`. The update function can depend on event order. `foldSignals_append` proves that splitting a log at any input boundary gives the same result.

Compiled replay and prediction share a tail-recursive loop that preserves event order within
each step and across steps. Prediction counts accepted inputs from zero and adds the starting
tick only when reporting a rejection. The summary keeps only the current state, accumulator
and current step's events in addition to the input list. An accumulator that stores every event still grows with the recording.

## Keep the total before a failed input
%%%
tag := "verification-keep-the-total-before-a-failed-input"
%%%

A reward grant may add at most 10 coins. After two valid grants the player has earned 12 coins. The third grant would add 11 more. Keep the total at 12 and inspect the proposed grant in the failure report.

Import `Gamelib.Logic.Contract`.

```lean
namespace VerificationExamples.KeepTheTotalBeforeAFailedInput
open Gamelib

def grants : Gamelib.System Nat Nat Nat :=
  ⟨0,fun balance n => some ⟨balance+n,[n]⟩⟩

def cap : Contract Nat Nat Nat := .increasesByAtMost "grant" id 10

private def checkResult1 : Bool :=
  match grants.monitorFold [cap] (· + ·) 0 [5,7,11,2] with
    | .error (f,total) => f.index == 3 && f.before == 12 && total == 12 &&
        f.violations == ["grant"] && f.outcome.any (·.signals == [11])
    | _ => false
#guard checkResult1

def first := grants.monitorFold [cap] (· + ·) 0 [5,7]
private def checkResult2 : Bool :=
  match first with
    | .ok (state,total) =>
      match grants.monitorFoldFrom [cap] (· + ·) 3 state total [11,2] with
      | .error (f,earned) => f.index == 3 && earned == 12
      | _ => false
    | _ => false
#guard checkResult2
end VerificationExamples.KeepTheTotalBeforeAFailedInput
```

`monitorFold` returns the final state and summary on success. It stops at the first rejection or contract violation. The failure includes every violated label in rule order. The summary includes only earlier steps that passed all checks.

Start `monitorFoldFrom` with the next input index, current state and summary. The first input in a fresh recording has index 1. After a successful chunk, advance the index by the number of inputs in that chunk. `monitorFoldFrom_append` proves this agrees with checking the combined recording. `monitorFoldFrom_eq` proves agreement with `monitorFrom` on the failure or final result. `monitorFoldFrom_error` identifies the successful prefix and proves that its events account for the reported summary.

# Prove that a goal remains reachable
%%%
tag := "verification-3-prove-that-a-goal-remains-reachable"
%%%

Start a counter at 2. At each step, keep its value or subtract 1. To prove that a path leads to 0, use the counter itself as the [progress rank](https://github.com/yunik1004/gamelib/blob/main/Gamelib/Verification/Progress.lean). The steps from 2 to 1 and from 1 to 0 each decrease the rank.

Import `Gamelib.Verification.Model`.

```lean
namespace VerificationExamples.ProveThatAGoalRemainsReachable
open Gamelib

def countdown : Progress Nat where
  states := [0, 1, 2]
  next := fun n => [n, n - 1]
  goal := (· == 0)
  rank := id

#guard countdown.faults.isEmpty

theorem canFinish : countdown.SoftlockFree 2 :=
  countdown.safe (countdown.checked (by decide)) (by decide)

theorem passes : countdown.model.playable 2 countdown.goal :=
  countdown.playable (countdown.checked (by decide)) (by decide) (by decide)

def stuck : Progress Nat := { countdown with next := fun n => [n] }
#guard stuck.faults == [1, 2]
end VerificationExamples.ProveThatAGoalRemainsReachable
```

`Progress.faults_iff` proves that the fault list is empty if and only if `Progress.valid` holds. Use `checked` to derive validity from an empty list. Pass that proof to `safe` along with a proof that the starting state belongs to `states`.

`Progress.playable` also needs a proof that the state list has no duplicates. The rank check allows repeated entries. The model checker rejects them. Import `Gamelib.Verification.Progress` alone if you only need the rank check.

`canFinish` guarantees a finite path to 0 from every state reachable from 2. A player can still choose to stay at 2 forever.

In `stuck`, each state can only transition to itself. Starting at 2, you cannot reach 1. Both 1 and 2 appear in `faults` because the check covers every entry in `states`.

## Diagnose a failed progress check
%%%
tag := "verification-diagnose-a-failed-progress-check"
%%%

1. Check that `states` includes every successor of each listed state.
2. For each state outside the goal, find a successor with a lower rank. A poor choice of rank can fail this check even when a path exists. Use [progressTo](https://github.com/yunik1004/gamelib/blob/main/Gamelib/Verification/Allocation.lean) to compute ranks by following edges backward from the goal.

# Document model assumptions
%%%
tag := "verification-document-model-assumptions"
%%%

If you model a successful chase as a single transition, state in the proof that you assume the player can complete the chase. To verify that the player can reach the exit, include movement speed and collision rules in the model.

# Compose design requirements
%%%
tag := "verification-compose-design-requirements"
%%%

Import `Gamelib.Tactic.Logic`.

```lean
namespace VerificationExamples.ComposeDesignRequirements
open Gamelib

def stock : Specification Nat :=
  .ofChecks "stock" [⟨"positive",fun n => 0 < n⟩] ["review opening quantity"]
def price : Specification Nat := .ofChecks "price" [⟨"cap",fun n => n ≤ 10⟩]
def offer : Specification (Nat × Nat) :=
  (stock.on Prod.fst).combine (price.on Prod.snd)

example : offer.Valid (1,10) := by
  simp only [offer,stock,price,game_simps]
  decide
end VerificationExamples.ComposeDesignRequirements
```

Use `Specification.on` to read a subsystem from shared state. `combine` keeps the requirements and review notes of both components. A validity proof covers formal requirements only. `Specification.ofChecks_iff` connects executable checks to the proof through `Check.failures`. The default diagnostic labels for `objective` and `invariant` are now `reachable objective` and `state invariant`.

## Check an offer and report the first failure
%%%
tag := "verification-first-failure"
%%%

The shop requires stock and caps the price at ten coins. When both checks fail, the shop displays the stock message first. The review screen lists both messages.

Import `Gamelib.Core.Foundation.Checks`.

```lean
namespace VerificationExamples.OfferChecks
open Gamelib

def rules : List (Check (Nat × Nat)) :=
  [⟨"out of stock", fun offer => offer.1 > 0⟩,
   ⟨"price above cap", fun offer => offer.2 ≤ 10⟩]

#guard Check.passes rules (1,10)
#guard Check.firstFailure? rules (1,10) == none
#guard !Check.passes rules (0,11)
#guard Check.firstFailure? rules (0,11) == some "out of stock"
#guard Check.failures rules (0,11) == ["out of stock","price above cap"]
end VerificationExamples.OfferChecks
```

`Check.passes` and `Check.firstFailure?` stop at the first failed rule. `Check.failures` evaluates every rule and preserves repeated messages. `Check.passes_eq_isEmpty` and `Check.firstFailure_eq_head` prove that the two shorter checks agree with the full list for every input.

# Distinguish sampled histories from exhaustive checks
%%%
tag := "verification-distinguish-sampled-histories-from-exhaustive-checks"
%%%

Import `Gamelib.Logic.Specification`.

```lean
namespace VerificationExamples.DistinguishSampledHistoriesFromExhaustiveChecks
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
end VerificationExamples.DistinguishSampledHistoriesFromExhaustiveChecks
```

The first sample omits the only failing history. Spending two units is impossible, so it contributes neither a violation nor a witness. An audit passes only if at least one sampled history is possible and every possible sampled history satisfies every check. To conclude `Rulebook.Valid`, supply evidence that the sample includes every possible history for this design.

# Check several systems with one rule suite
%%%
tag := "verification-rule-suite"
%%%

A shop has a stock limit and a separate limit on the displayed price. Use {name Gamelib.RuleSuite.on}`RuleSuite.on` to apply each subsystem's checks to a view of the shared model. {name Gamelib.RuleSuite.combine}`RuleSuite.combine` keeps the checks in order.

Import `Gamelib.Tactic.RuleSuite`.

```lean
namespace VerificationExamples.Shop
open Gamelib

def stock : RuleSuite String Nat :=
  ⟨[("stock",⟨"reserve one item",fun n => n ≥ 1⟩)]⟩
def price : RuleSuite String Nat :=
  ⟨[("price",⟨"at most five coins",fun n => n ≤ 5⟩)]⟩
def shop : RuleSuite String (Nat × Nat) :=
  (stock.on Prod.fst).combine (price.on Prod.snd)

example (n : Nat) (h : n < 5) : shop.valid (1,n+1) := by
  game_verify [shop,stock,price]

run_cmd shop.guardCases [("opening",1,5),("sale",2,3)]
#guard shop.audit [("empty",0,7)] ==
  [("empty","stock","reserve one item"),("empty","price","at most five coins")]
#guard shop.repairs [("restock",2,7),("both",2,5)] == [("both",2,5)]

end VerificationExamples.Shop
```

{name Gamelib.RuleSuite.guardCases}`RuleSuite.guardCases` rejects an empty suite or sample and reports the first failed case during elaboration. {name Gamelib.RuleSuite.audit}`RuleSuite.audit` lists every failure. The proof above covers every natural price of the form `n+1` with `n < 5` and stock one.

# Trace the impact of an implementation change
%%%
tag := "verification-trace-design"
%%%

Changing the base cost also affects eligibility. {name Gamelib.DesignDoc.capture}`DesignDoc.capture` follows references in elaborated types and available bodies within the listed namespaces. {name Gamelib.DesignDoc.attach}`DesignDoc.attach` joins these references to evidence rows by fully qualified name.

Import `Gamelib.Tactic.DesignTrace`, `Gamelib.Tactic.RuleSuite`.

```lean
namespace TraceWorkshop
def base : Nat := 4
def cost := base * 2
def allowed (n : Nat) := decide (n ≥ cost)
end TraceWorkshop

open Lean Gamelib.DesignDoc

run_cmd do
  let result := capture (← getEnv) [`TraceWorkshop] [``TraceWorkshop.allowed]
  let .ok current := result | throwError "Could not trace eligibility"
  let old := current.map fun s =>
    if s.key == "TraceWorkshop.base" then {s with revision := "earlier"} else s
  let .ok delta := diff (attach old) (attach current) | throwError "Invalid links"
  let rules : Gamelib.RuleSuite String Nat :=
    ⟨[("TraceWorkshop.allowed",⟨"need eight coins",TraceWorkshop.allowed⟩)]⟩
  (rules.affected delta).guardCases [("exact",8)]
  unless delta.affected.contains ("TraceWorkshop.allowed",2) do
    throwError "Missing the dependent rule"
```

The example simulates an earlier fingerprint. To compare builds, save the source list with `Lean.toJson` and read it with `Lean.fromJson?`. Keep the toolchain and scopes fixed. A fingerprint can collide. Dependencies on files, runtime inputs and declarations outside the chosen scopes need explicit links. Use {name Gamelib.RuleSuite.affected}`RuleSuite.affected` for targeted checks and run the full suite before relying on the result.

# Catch a character revealing an unknown fact
%%%
tag := "verification-dialogue-knowledge"
%%%

Two routes reach the same line. Only the first teaches the scout a secret. Include memory in the script state so the search can distinguish the two visits.

Import `Gamelib.Verification.DialogueKnowledge`.

```lean
namespace VerificationExamples.Scout
open Gamelib Gamelib.Dialogue

def story : Script Nat Bool Bool String String Unit Unit where
  start := 0
  initial := false
  page
    | 0 => .menu "Scout" "route" [
        ⟨true,"inspect",1,[Effect.update fun _ => true]⟩,⟨false,"skip",1,[]⟩,
        ⟨false,"secret",1,[Effect.require fun _ => false]⟩]
    | 1 => .line "Scout" "secret" 0
    | _ => .ending "Scout" "unused" ()

def memory : Knowledge Bool String String Nat where
  knows s _ _ := s
  requires _ k := if k == "secret" then [(1,true)] else []

#guard story.conflict? memory (0,false) == none
#guard story.conflict? memory (1,true) == none
#guard story.conflict? memory (1,false) == some ⟨"Scout","secret",1,true⟩
#guard story.auditKnowledge memory 0 == .cutoff
#guard story.auditKnowledge memory 1 == .found [.choose false]
#guard story.auditKnowledgeIndexed memory 1 == .found [.choose false]
end VerificationExamples.Scout
```

{name Gamelib.Dialogue.Script.auditKnowledge}`Script.auditKnowledge` checks each line and its visible choices. {name Gamelib.Dialogue.Script.auditKnowledge_spec}`Script.auditKnowledge_spec` proves that a reported path is shortest. A cutoff only excludes conflicts through the given depth.

For menus with many choices, use {name Gamelib.Dialogue.Script.auditKnowledgeIndexed}`Script.auditKnowledgeIndexed` with hashable action keys. It groups visible replies by key. Two visible replies with the same key still block that action. {name Gamelib.Dialogue.Script.auditKnowledgeIndexed_eq}`Script.auditKnowledgeIndexed_eq` proves that both searches return the same result, including which path wins a tie.

# Compute a distant probability
%%%
tag := "verification-markov-power"
%%%

A gate alternates between closed and open. It opens on the first tick but is closed on every even tick. Use {name Gamelib.Chain.power}`Chain.power` for the state at a given tick and {name Gamelib.Chain.withinFast}`Chain.withinFast` for a first visit by that tick.

Import `Gamelib.Verification.Markov.Power`.

```lean
namespace VerificationExamples.Gate
open Gamelib

def gate : Chain Bool := ⟨[true,false],fun x => .certain (!x)⟩
def horizon := 10^12
#guard ((gate.power horizon).run false).probability id == 0
#guard gate.withinFast id horizon false == 1

example (n : Nat) : gate.withinFast id n false = gate.within id n false :=
  gate.withinFast_eq id n false
end VerificationExamples.Gate
```

List all states to share the intermediate transition distributions. Repeated squaring takes one level per binary digit. The cost of each level depends on the number of states and the size of exact weights.

# Check every route through shared exits
%%%
tag := "verification-itinerary"
%%%

A shortcut skips the stairs. Both paths reach the same door before the last room. Check the two paths separately and reuse the last room.

Import `Gamelib.Space.Itinerary`.

```lean
namespace VerificationExamples.Itinerary
open Gamelib

def rooms : Network Nat := ⟨fun n => [n+1,n+2]⟩
def stages : List (Network.Stage Nat) :=
  [⟨2,[[2],[1,2]]⟩,⟨4,[[4],[3,4]]⟩]

#guard rooms.itinerary? 0 stages == some 4
#guard rooms.itinerary? 0 [⟨2,[[2],[1]]⟩] == none

example (path : List Nat) (selected : Network.Selection stages path) :
    rooms.follow 0 path = some 4 :=
  (rooms.itinerary?_spec (entry := 0) (finish := 4) (stages := stages)
    (by decide)).2 path selected
end VerificationExamples.Itinerary
```

{name Gamelib.Network.itinerary?}`Network.itinerary?` rejects a stage without alternatives. {name Gamelib.Network.itinerary?_spec}`Network.itinerary?_spec` covers every combination of listed paths. If the door requires a key, include key ownership in the node. A room number alone only checks connectivity.

# Find the first moving platform under a jump
%%%
tag := "verification-ballistic-landing"
%%%

A foot launches from the origin at horizontal speed one and vertical speed four. Gravity reduces vertical speed by two per second. A lift rises at one unit per second and tracks the foot horizontally.

Import `Gamelib.Physics.BallisticLanding`.

```lean
namespace VerificationExamples.Lift
open Gamelib.Motion

def jump : Flight := ⟨0,0,1,4,2,1/2⟩
def floorTop : MovingTop := {x := 4,y := 0,halfWidth := 1/2,stop := 4}
def lift := {floorTop with x := 0,vx := 1,vy := 1}
def first := jump.first? [("floor",floorTop),("lift",lift)]

#guard first.map Prod.fst == some "lift"
#guard (first.bind fun hit => hit.2.bounds? 100) == some (3,3)
#guard (jump.crossing? {lift with stop := 2}).isNone
end VerificationExamples.Lift
```

{name Gamelib.Motion.Flight.first?}`Flight.first?` compares exact crossing times and keeps the first listed surface on a tie. Use {name Gamelib.Motion.LandingTime.bounds?}`LandingTime.bounds?` to display the result. A foot must descend relative to the world and the surface. Touching only the edge does not count. Split a reversing lift at each turn and express every segment’s position relative to launch time.
