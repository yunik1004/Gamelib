import VersoManual
import Gamelib.Core.CompletionCost
import Gamelib.Core.Deck
import Gamelib.Core.FirstHit
import Gamelib.Core.Lineup
import Gamelib.Core.Probability
import Gamelib.Core.TicketSource
import Gamelib.Core.TicketSource.Wide
import Gamelib.Core.Tickets
import Gamelib.Core.Variation
import Gamelib.Presentation.ProbabilityText
import Gamelib.Simulation.AttemptEfficiency
import Gamelib.Simulation.AttemptMenu
import Gamelib.Simulation.AttemptPlan
import Gamelib.Simulation.AttemptReplay
import Gamelib.Simulation.Equilibrium
import Gamelib.Simulation.Reaction
import Gamelib.Simulation.Strategy
import Gamelib.Verification.AttemptPatch
import Gamelib.Verification.Generation
import Gamelib.Verification.LinearTime
import Gamelib.Verification.Markov
import Gamelib.Verification.Model
import Gamelib.Verification.Replay
import Gamelib.Verification.Witness

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Checking finite games" =>
%%%
tag := "finite"
%%%

# Commit an event cascade
%%%
tag := "finite-commit-an-event-cascade"
%%%

Import `Gamelib.Simulation.Reaction`.

```lean
namespace FiniteExamples.CommitAnEventCascade
open Gamelib

inductive Event where
  | finish | pay | refresh

def finish : Reaction (Bool × Nat) Event Nat :=
  ⟨"objective",fun s e => match e with
    | .finish => if s.1 then none else
        some ([0],fun t => some ⟨(true,t.2),[.pay]⟩)
    | _ => none⟩
def pay : Reaction (Bool × Nat) Event Nat :=
  ⟨"payment",fun _ e => match e with
    | .pay => some ([1],fun t => some ⟨(t.1,t.2+1),[.refresh]⟩)
    | _ => none⟩

def base : Gamelib.System (Bool × Nat) Unit Event :=
  ⟨(false,0),fun s _ => some ⟨s,[.finish]⟩⟩
#guard ((base.react [finish,pay] 3).replay [(),()]).any (·.state == (true,1))
#guard ((base.react [finish,pay] 2).replay [()]).isNone
end FiniteExamples.CommitAnEventCascade
```

Each selector sees the state at the start of its event. Effects run in list order and receive previous effects' updates. Declare exclusive write keys for each handler. Two handlers claiming the same key on the same event abort the cascade. The caller must declare writes accurately. Lean functions do not expose their write sets.

New signals join the back of the queue. The limit counts every delivered event, including the original signals and events without subscribers. Use `Reaction.dispatch` to distinguish a conflict, a rejected effect and an exhausted budget. `System.react` treats all three as disabled transitions. Commit external effects only after success. The completion flag in the example prevents duplicate payment.

# Compare possible and inevitable progress
%%%
tag := "finite-compare-possible-and-inevitable-progress"
%%%

Import `Gamelib.Verification.Generation`.

```lean
namespace FiniteExamples.ComparePossibleAndInevitableProgress
open Gamelib

def lobby : Model Bool := ⟨[false,true],fun done => if done then [] else [false,true]⟩
#guard lobby.playable false id
#guard lobby.holds false (.af (.atom id)) == some false
#guard lobby.deadlocks id == []

def waiting : Lasso Bool := ⟨[],false,[]⟩
#guard waiting.follows lobby
#guard !waiting.holds (.eventually (.atom id))
#guard !waiting.weakFair (fun _ => true) id
end FiniteExamples.ComparePossibleAndInevitableProgress
```

Players can always finish from the lobby. They can also wait forever. `Model.playable` checks AG EF goal, meaning every reachable state has some route to a goal. AF goal requires every path to visit a goal.

Declare distinct states and include all successors. `holds` returns `none` for invalid graphs or undeclared starts. Use `System.model` to supply the state and action lists for an existing system. Include any relevant history in the state. Ensure equal states hash equally.

:::table +header
*
  * CTL operator
  * Condition
*
  * `ex`, `ax`
  * Some or every successor satisfies the formula.
*
  * `ef`, `af`
  * Some or every path eventually satisfies it, possibly now.
*
  * `eg`, `ag`
  * Some or every path satisfies it at every position.
*
  * `eu`, `au`
  * On some or every path, the second formula eventually holds and the first holds until then.
:::

Temporal evaluation repeats the last state at dead ends. Call `deadlocks` separately to list nonterminal states with no outgoing edges, including unreachable ones. Until checks propagate backward from the goal set. The order of the result has no semantic meaning.

For LTL, supply a finite stem and a nonempty loop. `Lasso.follows` checks the edges, including the return to the loop start. `Lasso.holds` evaluates one infinite trace. `weakFair` requires recurring execution when continuously enabled on the loop. `strongFair` requires recurring execution when enabled anywhere on the loop. Encode execution in state labels. Fairness checks do not filter CTL paths.

Use `Lasso.evaluate` to check a formula at a specific tick. Here the run starts at 0 and repeats 1, 2, 3. At tick 3, the next state is 1. The until condition fails at tick 2 because neither operand holds there.

Import `Gamelib.Verification.Replay`.

```lean
namespace FiniteExamples.ComparePossibleAndInevitableProgress2
open Gamelib

def route : Lasso Nat := ⟨[0],1,[2,3]⟩
def returnToOne : LTL Nat := .untilOp (.atom (· == 3)) (.atom (· == 1))

#guard !route.evaluate returnToOne 2
#guard route.evaluate returnToOne 3
example : returnToOne.Holds route.read 3 :=
  (route.evaluate_iff returnToOne 3).mp (by decide)
end FiniteExamples.ComparePossibleAndInevitableProgress2
```

For each until expression, the evaluator scans backward over the stem and two copies of the loop. A later witness can move back one loop at a time until it fits in that window. `Lasso.evaluate_iff` covers arbitrary ticks, and `Lasso.holds_iff` specializes it to tick zero.

# Prove a bound for unbounded play
%%%
tag := "finite-prove-a-bound-for-unbounded-play"
%%%

Import `Gamelib.Verification.Model`.

```lean
namespace FiniteExamples.ProveABoundForUnboundedPlay
open Gamelib

def meter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s up => some ⟨if up then min 2 (s+1) else s-1,[]⟩⟩
def cap : Check Nat := ⟨"limit",fun n => n ≤ 2⟩

example (s : Nat) (h : meter.Reachable s) : s ≤ 2 := by
  have ok := meter.certified [0,1,2] [false,true] cap (by decide)
    (fun a => by cases a <;> decide) h
  exact of_decide_eq_true ok
end FiniteExamples.ProveABoundForUnboundedPlay
```

The certificate checks initial membership, closure and the rule on the supplied states. The proof that the action list is exhaustive lets `System.certified` extend the result to arbitrary reachable states.

# Check a strategy profile
%%%
tag := "finite-check-a-strategy-profile"
%%%

Import `Gamelib.Simulation.Strategy`.

```lean
namespace FiniteExamples.CheckAStrategyProfile
open Gamelib

def duel : Contest Bool Bool := ⟨[false,true],[false,true],fun a b =>
  if a == b then (1,-1) else (-1,1)⟩
def coin := Distribution.percent [(true,50),(false,50)]
#guard duel.pureEquilibria.isEmpty
#guard duel.nash coin coin
#guard duel.balanced coin coin 0
end FiniteExamples.CheckAStrategyProfile
```

Give each player a list of choices and an independent distribution. `nash_iff` checks support and rules out strictly profitable unilateral pure deviations. `interior` solves the nondegenerate two-by-two indifference equations. A missing result leaves boundary equilibria and degenerate games open. Use `balanced` only when utilities have a shared scale. Equal expected payoffs alone do not establish strategic fairness.

For private information, give `Bayesian.strategic` a common prior, observation functions and named plans mapping observations to actions. The resulting contest compares ex ante payoffs over those plans. Supply all admissible plans before interpreting the check as exhaustive.

# Compare rewards after a win
%%%
tag := "finite-compare-rewards-after-a-win"
%%%

A player receives a bonus on three of four winning tickets and on two of six losing tickets. The table also records the player's net coin change. Each row contains the win flag, the bonus flag and the coin change.

Import `Gamelib.Core.Probability`.

```lean
namespace FiniteExamples.CompareRewardsAfterAWin
open Gamelib

abbrev Run := Bool × Bool × Int
def runs : Distribution Run :=
  ⟨[((true,true,6),3),((false,false,-3),4),
    ((true,false,-2),1),((false,true,1),2)],by decide⟩

def won (r : Run) := r.1
def bonus (r : Run) := r.2.1
def net (r : Run) : Rat := r.2.2

#guard runs.probability bonus == 1/2
#guard (runs.given won).map (·.probability bonus) == some (3/4)
#guard (runs.given bonus).map (·.probability won) == some (3/5)
#guard (runs.given won).map (·.expectation net) == some 4
#guard (runs.given (fun r => r.2.2 > 6)).isNone
#guard runs.ticketFor won 3 == some 7
end FiniteExamples.CompareRewardsAfterAWin
```

`given` keeps matching rows in their original order and retains their weights. It returns `none` when their total weight is zero. A condition with no possible runs has no conditional mean. To replay ticket 3 from the winning table, use ticket 7 in the original table. `draw?_given` proves that the two lookups agree.

`probability_given` divides the joint probability by the probability of the condition. `expectation_given` applies the same rule to scores, counting excluded runs as zero in the numerator. `bayes` reverses the condition when both events have positive probability. `given_given` proves that two successive filters give exactly the table for their conjunction.

# Combine weighted draws
%%%
tag := "finite-combine-weighted-draws"
%%%

Compiled `Distribution.expectation` skips score evaluation on entries with zero weight. Those entries remain in the original table. This matters when scoring an outcome requires exploring further draws.

A chest has a 3 in 4 chance of using the common table. The common table awards a key on one of four tickets. The rare table awards a key on two of three tickets.

Import `Gamelib.Core.Probability`.

```lean
namespace FiniteExamples.CombineWeightedDraws
open Gamelib

def rare : Distribution Bool := ⟨[(false,3),(true,1)],by decide⟩
def key (isRare : Bool) : Distribution Bool :=
  if isRare then ⟨[(true,2),(false,1)],by decide⟩
  else ⟨[(true,1),(false,3)],by decide⟩

#guard (rare.bind key).probability id == 17/48
example : (rare.bind key).probability id = rare.expectation (fun r => (key r).probability id) :=
  rare.probability_bind key id

def chest := rare.bind key
#guard (chest.productWith chest (· && ·)).probability id == (17/48)^2
end FiniteExamples.CombineWeightedDraws
```

Use `bind` when the first result selects the next table. Each table normalizes its own weights. Pooling the raw tickets would give the common and rare tables different influence from the intended 3 to 1 ratio. Use `productWith` for independent draws, such as checking whether two chests both award a key.

`expectation_bind` and `expectation_productWith` give the same rules for rational scores. If you only need a mean, average each branch separately with `expectation` to avoid constructing the combined table.

## Prove a mean stays constant over time
%%%
tag := "finite-prove-a-mean-stays-constant-over-time"
%%%

A player holding one token can exchange it for zero or two tokens with equal odds. Both endpoints are final. The average token count stays the same after any fixed number of rounds.

Import `Gamelib.Core.Probability`.

```lean
namespace FiniteExamples.ProveAMeanStaysConstantOverTime
open Gamelib

inductive Holding where
  | empty | one | two
  deriving DecidableEq

def trade : Holding → Distribution Holding
  | .one => ⟨[(.empty,1),(.two,1)],by decide⟩
  | x => .certain x

def tokens : Holding → Rat
  | .empty => 0
  | .one => 1
  | .two => 2

example (start : Distribution Holding) (rounds : Nat) :
    (start.evolve trade rounds).expectation tokens = start.expectation tokens := by
  apply Distribution.expectation_evolve_of_step
  intro state
  cases state <;> decide +kernel
end FiniteExamples.ProveAMeanStaysConstantOverTime
```

The proof checks the mean for one transition from each state. Individual runs can lose the token. For a score whose mean changes, `expectation_evolve` expresses the final mean by averaging the score backward through the transitions.

# Find a ticket for a recorded outcome
%%%
tag := "finite-find-a-ticket-for-a-recorded-outcome"
%%%

A chest awards a map on tickets 3, 4 and 6. To exercise the second positive-weight map entry, request rank 2 among the matching tickets.

Import `Gamelib.Core.Tickets`.

```lean
namespace FiniteExamples.FindATicketForARecordedOutcome
open Gamelib

def chest : Distribution String :=
  ⟨[("map",0),("coin",3),("map",2),("coin",1),("map",1)],by decide⟩

def isMap (item : String) := item == "map"

#guard chest.matchingTickets isMap == 3
#guard chest.probability isMap == 3/7
#guard chest.ticketFor isMap == some 3
#guard chest.ticketFor isMap 2 == some 6
#guard chest.draw? 6 == some "map"
#guard chest.ticketsBefore isMap 6 == 2
#guard chest.ticketFor isMap 3 == none
#guard chest.draw? 7 == none
end FiniteExamples.FindATicketForARecordedOutcome
```

Tickets and ranks start at zero. A rank counts matching tickets, so a row of weight two occupies two ranks. `ticketFor` skips zero weights and scans rows without expanding them. An omitted rank selects the first match. Use the same table and row order for replay.

`ticketFor_iff` proves that the returned ticket matches the event and that exactly the requested number of matches precede it. By `probability_pos_iff_draw`, an event has positive probability exactly when some valid ticket produces it. A generated ticket gives a reproducible test case. It does not tell you which ticket a player originally drew.

# Check recorded draws after a patch
%%%
tag := "finite-check-recorded-draws-after-a-patch"
%%%

A patch adds two tickets for a map after eight existing tickets. Every old draw still works. Moving the new tickets ahead of the key would change the reward on ticket 6.

Import `Gamelib.Core.Variation`.

```lean
namespace FiniteExamples.CheckRecordedDrawsAfterAPatch
open Gamelib

def live : Distribution String :=
  ⟨[("coin",6),("key",2)],by decide⟩

def extended : Distribution String :=
  ⟨[("coin",3),("coin",3),("key",2),("map",2)],by decide⟩

def reordered : Distribution String :=
  ⟨[("coin",6),("map",2),("key",2)],by decide⟩

#guard live.firstTicketChange extended == some 8
#guard live.firstReplayFailure extended == none
#guard live.firstReplayFailure reordered == some 6
#guard live.draw? 6 == some "key"
#guard reordered.draw? 6 == some "map"
#guard extended.totalVariation reordered == 0

#guard live.firstTicketWhere reordered
  (fun a b => a == some "key" && b == some "map") == some 6

example : live.totalVariation extended ≤ 1/5 := by
  exact Rat.le_trans (live.totalVariation_le_of_replay extended (by decide +kernel))
    (by decide +kernel)
end FiniteExamples.CheckRecordedDrawsAfterAPatch
```

Use `firstReplayFailure` to find the first old ticket whose reward changed or disappeared. Use `firstTicketChange` to include newly valid tickets. Both scan table rows without expanding weights. Their `_eq_some` theorems prove that all earlier tickets pass. Their `_eq_none` theorems cover every ticket.

Use `firstTicketWhere` for custom comparisons, including migrations between different reward ID types. Each missing draw appears as `none`. A predicate that accepts two missing draws can match the first ticket beyond both tables.

When every old ticket still works, `ticketFor_of_replay` preserves its rank among matching outcomes. `totalVariation_le_of_replay` bounds the probability change for any event by the fraction of new tickets in the updated table. Here the two added tickets account for 1/5 of all tickets, and the chance of a map rises by exactly 1/5. With identical ticket mappings, `totalVariation_eq_zero_of_no_change` gives zero distance. The reverse implication fails for `extended` and `reordered`.

# Replay draws from a seed
%%%
tag := "finite-replay-draws-from-a-seed"
%%%

The original chest has two tickets. The patch adds one gem ticket at the end, so both old ticket numbers keep their rewards. Replaying from a seed can still change the next draw.

This example uses a short deterministic sequence to show the word positions. Starting from 6, the source emits 6, 0, 2, 4 and repeats. Replace `next` with the game's generator and include its full state.

Import `Gamelib.Core.TicketSource`.

```lean
namespace FiniteExamples.ReplayDrawsFromASeed
open Gamelib

def source : TicketSource Nat 8 where
  next n := (⟨n % 8,by omega⟩,n+2)

def live : Distribution String := ⟨[("coin",1),("gem",1)],by decide⟩
def patch : Distribution String := ⟨[("coin",1),("gem",2)],by decide⟩
def bonus : Distribution String := ⟨[("key",2),("map",2)],by decide⟩

#guard live.firstReplayFailure patch == none

def original := source.run 2 6 [live,bonus]
def updated := source.run 2 6 [patch,bonus]

#guard original.rows == [⟨"coin",0,1⟩,⟨"key",0,1⟩]
#guard updated.rows == [⟨"coin",0,2⟩,⟨"map",2,1⟩]
#guard original.firstDifference updated == some 0
#guard updated.consumed == 3
#guard updated.state == 12

#guard source.run 1 6 [patch,bonus] == ⟨[],8,.exhausted 1⟩
#guard source.sample 3 8 1 == ⟨some 0,10,1⟩
end FiniteExamples.ReplayDrawsFromASeed
```

Each row records the reward, zero-based ticket and number of words consumed. Both runs start with a coin on ticket zero. The original table accepts 6 immediately. The three-ticket table rejects 6 and 7 because only the first six words form complete blocks of three. It then accepts 0. The bonus draw now reads 2 instead of 0.

`run` takes an attempt budget per draw, an initial state and the tables in draw order. A failed run retains the successful rows. Their count identifies the stopped draw. `.exhausted n` consumes all `n` attempts on that draw. `.tooLarge required` consumes no words on that draw because one source word cannot cover the table. Use {ref "finite-draw-from-a-table-larger-than-the-source-range"}[automatic block widths] if the game combines words.

`firstDifference` compares rows and the terminal status. It ignores the generator states so that two implementations can use different state types. For the same source and initial state, `run_eq_iff` proves that matching logs imply identical final states. `run_row` checks each ticket against its table. `run_state` relates the final state to the total number of words consumed.

Use `sample` for one ticket. It consumes at most the supplied budget even if every word is rejected. `sample_spec` identifies the first accepted word. `sample_add` proves that a failed search can continue from its saved state with the remaining budget.

`decode_iff` proves that each ticket has exactly one input per complete block. Uniform independent words therefore give equal chances to all tickets on acceptance. The example cycle visits only even words. The proof does not certify a generator's randomness or a game's use of this conversion rule.

# Draw from a table larger than the source range
%%%
tag := "finite-draw-from-a-table-larger-than-the-source-range"
%%%

A generator emits values from zero to three. A six-ticket chest needs two words per attempt. Read the first word as the high digit, so the pair `[1,2]` gives `1 * 4 + 2 = 6`.

Import `Gamelib.Core.TicketSource.Wide`.

```lean
namespace FiniteExamples.DrawFromATableLargerThanTheSourceRange
open Gamelib

def stream : TicketSource Nat 4 where
  next n := (([3,3,1,2,0] : List (Fin 4))[n]?.getD 0,n+1)

def chest : Distribution String := ⟨[("key",1),("coin",5)],by decide⟩
def bonus : Distribution String := ⟨[("map",1),("coin",1)],by decide⟩

#guard TicketSource.widthFor 4 6 == 2
#guard stream.run 2 0 [chest] == ⟨[],0,.tooLarge 6⟩
#guard stream.runWide 1 0 [chest] == ⟨[],2,.exhausted 2⟩
#guard stream.sampleWide 6 2 1 == ⟨some 0,4,2⟩

def replay := stream.runWide 2 0 [chest,bonus]
#guard replay.rows == [⟨"key",0,4⟩,⟨"map",0,1⟩]
#guard replay.consumed == 5
#guard replay.state == stream.advance 0 5

def saved := stream.runWide 1 0 [chest,bonus]
#guard stream.resumeWide 1 [chest,bonus] saved == replay
#guard (stream.checkedResumeWide 1 1 0 [chest,bonus] saved).toOption == some replay
private def checkResult1 : Bool :=
  match stream.checkedResumeWide 1 1 0 [chest,bonus] {saved with state := 5} with
    | .error (.state 2 5) => true
    | _ => false
#guard checkResult1
end FiniteExamples.DrawFromATableLargerThanTheSourceRange
```

Two base-four words give 16 possible values. Accept zero through 11 so each ticket has two representatives. The first pair `[3,3]` gives 15 and costs one rejected attempt. The next pair `[1,2]` gives 6, which selects ticket zero. The bonus table needs only one word.

`runWide` chooses the shortest positive width for each draw. The budget counts attempts per draw. Rows and `.exhausted` count original words, including rejected blocks. `sampleWide_add` proves that you can resume a failed draw with a fresh attempt budget at the returned state. Use `pack` directly for games that always read a fixed number of words. A packed source counts whole blocks as its own words.

Pass the original list of tables, including completed draws, to `resumeWide`. In the example the interrupted draw receives one extra attempt. The bonus draw can use two attempts. The saved word count divided by the block width recovers the original attempt budget. `resumeWide_runWide` proves that the resulting trace equals a fresh run with the larger budget.

Use `checkedResumeWide` when loading a saved trace. Supply the original attempt budget, the increment, the initial seed, the tables and the trace. It first reconstructs the original run. The example rejects a saved cursor of 5 because the two rejected words left the cursor at 2. `Trace.issue` checks rows in order, then the terminal status and generator state. Each issue lists the expected value first. A missing or extra row has `none` on the shorter side.

`widthFor_le_iff` proves minimality for a source with at least two possible values. A one-value source cannot reach a larger range, so `runWide` returns `.tooLarge` on those tables. `runWide_eq_run` proves that switching to automatic widths preserves the entire trace when all tables fit one word.

# Merge repeated outcomes
%%%
tag := "finite-merge-repeated-outcomes"
%%%

Two entries award the same item. Combine their weights before expanding the next draw.

Import `Gamelib.Core.Probability`.

```lean
namespace FiniteExamples.MergeRepeatedOutcomes
open Gamelib

def prize : Distribution String :=
  ⟨[("key",0),("coin",6),("key",4),("coin",2),("map",0)],by decide⟩

#guard prize.compact.entries == [("key",1),("coin",2)]
#guard prize.compact.probability (· == "coin") == 2/3
example (score : String → Rat) :
    prize.compact.expectation score = prize.expectation score :=
  prize.expectation_compact score
end FiniteExamples.MergeRepeatedOutcomes
```

`compact` orders outcomes by their first appearance, even if the first entry has weight zero. It drops outcomes with zero total weight and divides all remaining weights by their greatest common divisor. Keep the original table to replay recorded ticket numbers. In this example ticket zero selects a coin in the original table and a key in the smaller table.

`compact_nodup` and `compact_positive` prove that each remaining outcome occurs once with positive weight. `probability_compact`, `expectation_compact` and `variance_compact` prove that event probabilities, expected scores and variances stay the same for any event or rational score.

# Compare two versions of a reward table
%%%
tag := "finite-compare-two-versions-of-a-reward-table"
%%%

A patch raises the chance of a ruby and an opal from 1/10 each to 1/5 each. A check that allows each item to gain at most 1/10 would pass. Players who want either gem gain 1/5. Use total variation distance to set one limit for every possible group of rewards.

Import `Gamelib.Core.Variation`.

```lean
namespace FiniteExamples.CompareTwoVersionsOfARewardTable
open Gamelib

def live : Distribution String :=
  ⟨[("ruby",1),("coin",8),("opal",1)],by decide⟩

def patch : Distribution String :=
  ⟨[("opal",2),("ruby",1),("coin",6),("ruby",1)],by decide⟩

#guard live.increases patch == ["opal","ruby"]
#guard patch.increases live == ["coin"]
#guard live.totalVariation patch == 1/5
#guard live.totalVariation patch > 1/6

example (event : String → Bool) :
    patch.probability event - live.probability event ≤ 1/5 :=
  Rat.le_trans (live.probability_gain_le patch event) (by decide +kernel)

def grantsBonus (item : String) : Distribution Bool :=
  if item == "coin" then .certain false else ⟨[(true,1),(false,1)],by decide⟩

#guard (live.bind grantsBonus).totalVariation (patch.bind grantsBonus) == 1/10
end FiniteExamples.CompareTwoVersionsOfARewardTable
```

`increases` lists each outcome that became more likely once, in first occurrence order in the new table. Together those outcomes attain the largest increase. Reverse the arguments to see the largest loss. `totalVariation_le_iff` proves that the distance fits a limit exactly when every event's increase and decrease fit it.

A distance of zero means every event has the same probability. The same ticket can still select a different reward after the rows move. Keep the original table when replaying tickets. `totalVariation_eq_one_iff` proves that the distance is one exactly when no pair of tickets can yield the same reward.

For any score from zero to one, `expectation_gain_le` and `expectation_loss_le` bound the change in its mean. Applying the same grouping or random follow-up to both tables cannot increase the distance. In the example, each gem grants a bonus half the time, so the chance of a bonus rises by 1/10.

When both the table and the follow-up change, `totalVariation_bind_le` adds the first draw's distance to the mean distance between follow-ups, weighted by the original draw. Use `totalVariation_triangle` to combine bounds across successive patches.

# Check displayed reward probabilities
%%%
tag := "finite-check-displayed-reward-probabilities"
%%%

A chest awards gems from two rows. The UI shows one fraction per reward. The retired map has no tickets, so it should have no row.

Import `Gamelib.Presentation.ProbabilityText`.

```lean
namespace FiniteExamples.CheckDisplayedRewardProbabilities
open Gamelib

def chest : Distribution String :=
  ⟨[("gem",1),("coin",4),("gem",1),("map",0)],by decide⟩

#guard chest.rates == [("gem",1/3),("coin",2/3)]
#guard ProbabilityText.labels chest == [("gem","1/3"),("coin","2/3")]
#guard ProbabilityText.audit chest [("coin","2/3"),("gem","1/3")] == none
#guard ProbabilityText.audit chest [("gem","1/2"),("coin","1/2")] ==
  some (.changed 0 "gem" "1/3" "1/2")
#guard ProbabilityText.audit chest [("coin","2/3")] == some (.missing "gem" "1/3")

example : (chest.rates.map Prod.snd).sum = 1 := chest.sum_rates

def bundle : Distribution String :=
  ⟨[("ruby",1),("coin",4),("opal",1)],by decide⟩

def category (item : String) := if item == "coin" then "currency" else "gem"

#guard (bundle.map category).rates == [("gem",1/3),("currency",2/3)]
end FiniteExamples.CheckDisplayedRewardProbabilities
```

Use `rates` for calculations. `mem_rates_iff` identifies each positive outcome with its exact probability. `sum_filter_rates` proves that summing any selection of rows recovers the probability of that event. Use `map` before `rates` to group items by category. `mem_rates_map_iff` relates each group to the corresponding event in the original table.

Use stable IDs as keys when checking UI text. `ProbabilityText.audit` accepts any row order. It reports the first changed, duplicate or unexpected row with a zero-based index. If all supplied rows match, it reports one missing key, if any. The choice among missing keys depends on hash table traversal.

The default formatter expects `1/3` even when the source weights give `2/6`. Pass a function of the outcome ID and exact probability to `labels` and `audit` for localized text. `audit_iff` proves agreement with that formatter. If it rounds two probabilities to the same text, the audit cannot distinguish them.

# Find the first success after repeated misses
%%%
tag := "finite-find-the-first-success-after-repeated-misses"
%%%

A chest drops a key with probability 1/4 on the first attempt. After a miss the next chest has a 1/2 chance. A second miss guarantees a key on the third attempt.

Import `Gamelib.Core.FirstHit`.

```lean
namespace FiniteExamples.FindTheFirstSuccessAfterRepeatedMisses
open Gamelib

def key (item : String) := item == "key"
def chests : List (Distribution String) :=
  [⟨[("key",1),("map",3)],by decide⟩,
   ⟨[("key",1),("coin",1)],by decide⟩,
   .certain "key"]

#guard FirstHit.probabilityBy key chests 2 == 5/8
#guard FirstHit.guarantee key chests == some 3
#guard FirstHit.expectedAttempts key chests == 17/8
#guard (FirstHit.draw key chests).entries == [(some 1,2),(some 2,3),(some 3,3),(none,0)]

-- Resume after one miss. Attempt numbers now start at the next chest.
#guard FirstHit.guarantee key (chests.drop 1) == some 2
#guard FirstHit.probabilityBy key (chests.drop 1) 1 == 1/2

-- Stop after two attempts even if neither chest dropped a key.
#guard (FirstHit.draw key (chests.take 2)).probability Option.isNone == 3/8
#guard FirstHit.expectedAttempts key (chests.take 2) == 7/4
end FiniteExamples.FindTheFirstSuccessAfterRepeatedMisses
```

Each table gives the odds conditional on missing every earlier attempt. The first hit stops the run. Use a {ref "finite-separate-successful-runs-from-abandoned-attempts"}[Markov chain] when different kinds of misses change the next table. For a schedule that restarts on success, {ref "finite-reset-after-each-hit"}[count repeated rewards].

`FirstHit.draw` returns a distribution of one-based attempt numbers. The final `none` entry counts runs that exhausted the schedule. The empty schedule has only this outcome. Zero-weight entries keep their positions, including attempts after a guaranteed hit. `expectedAttempts` counts the attempts spent on all runs, including those that never succeed.

The three tables above have 4, 2 and 1 tickets. Of the eight possible ticket sequences, two hit on the first attempt, three hit on the second and three hit on the third. `draw_total` proves that the weights sum to the product of the table totals. The calculation uses one entry per attempt plus the final miss. Large schedules can produce large integer weights.

`probabilityBy` uses only the tables up to the inclusive deadline. A deadline of zero gives zero and a deadline beyond the last table uses the full schedule. `probabilityBy_eq` proves agreement with summing the qualifying outcomes of `draw`. By `guarantee_iff`, the guarantee falls on or before a deadline exactly when the probability by then equals one. A missing guarantee means some positive-weight runs can exhaust all attempts.

## Count rewards when each hit resets the schedule
%%%
tag := "finite-reset-after-each-hit"
%%%

A chest drops a key with probability 1/4. After one miss the chance rises to 1/2. After two consecutive misses the next chest always gives a key. Opening continues after each reward. The player wants two keys and carries one miss from the previous session.

Import `Gamelib.Core.FirstHit`.

```lean
namespace FiniteExamples.ResetRewards
open Gamelib FirstHit.Streak

def key (item : String) := item == "key"
def tables : List (Distribution String) :=
  [⟨[("key",1),("map",3)],by decide⟩,
   ⟨[("key",1),("coin",1)],by decide⟩]

-- One carried miss starts the player on the second table.
#guard chance key tables 1 1 1 == 1/2
#guard chance key tables 1 2 2 == 1/8
#guard minimumDraws key tables 1 2 1 == some 5
#guard minimumDraws key tables 0 2 1 == some 6

-- Two more misses are impossible. A first hit followed by a miss
-- leaves the player with one key and one miss.
def result := outcomes key tables 1 2
#guard result.probability (fun s => s == ⟨1,1⟩) == 3/8
#guard result.probability (fun s => s == ⟨1,0⟩) == 1/2
#guard result.probability (fun s => s == ⟨2,0⟩) == 1/8

-- Continue from an observed result, keeping the key already earned.
#guard (advance key tables ⟨1,1⟩ 1).probability (fun s => s.hits == 2) == 1/2
end FiniteExamples.ResetRewards
```

{name Gamelib.FirstHit.Streak.outcomes}`FirstHit.Streak.outcomes` takes the hit test, tables, carried misses and draw count. It starts with zero new rewards and caps carried misses at the number of tables. Each miss advances one table. Exhausting the list forces a reward on the next draw. An empty list guarantees every draw. To retain individual items, {ref "finite-record-guaranteed-drops"}[supply a guaranteed reward table and an inventory recorder].

Use {name Gamelib.FirstHit.Streak.advance}`FirstHit.Streak.advance` to retain prior rewards. {name Gamelib.FirstHit.Streak.advance_add}`advance_add` proves that evolving a session's distribution for more draws agrees with running both sessions together. Distinct states and integer ticket weights can grow with the horizon.

{name Gamelib.FirstHit.Streak.chance}`FirstHit.Streak.chance` appends a target reward count to the arguments of `outcomes`. {name Gamelib.FirstHit.Streak.minimumDraws}`minimumDraws` takes carried misses, target count and required probability after the tables. It returns zero draws for a nonpositive rate and `none` for a rate above one. {name Gamelib.FirstHit.Streak.chance_one}`chance_one` gives a sufficient bound from forced rewards. A table with certain success can bring the minimum forward.

## Track individual drops across guaranteed draws
%%%
tag := "finite-record-guaranteed-drops"
%%%

A chest gives either a ruby or dust with equal probability. Dust counts as a miss. After one miss the next chest gives a ruby or a sapphire, each with probability 1/2. Both gems reset the miss counter. The inventory tracks sapphires and dust.

Import `Gamelib.Core.FirstHit`.

```lean
namespace FiniteExamples.GemDrops
open Gamelib FirstHit.Streak

def gem (item : String) := item == "ruby" || item == "sapphire"
def ordinary : Distribution String := ⟨[("ruby",1),("dust",1)],by decide⟩
def guaranteed : Guaranteed gem :=
  ⟨⟨[("ruby",1),("sapphire",1)],by decide⟩,by decide⟩

#guard (Guaranteed.check gem ordinary).isNone

structure Bag where
  sapphires : Nat
  dust : Nat
  deriving DecidableEq

def add (bag : Bag) (item : String) : Bag :=
  ⟨bag.sapphires + (item == "sapphire").toNat, bag.dust + (item == "dust").toNat⟩

def drops := rewards gem [ordinary] guaranteed add ⟨0,0⟩ 0 2
#guard drops.probability (fun x => x.1.hits ≥ 1) == 1
#guard drops.probability (fun x => x.2.sapphires ≥ 1) == 1/4
#guard drops.probability (fun x => x.2.dust == 1 && x.1.misses == 0) == 1/2

-- The last chest gave dust. Resume with the guaranteed draw due.
def resumed := advanceRewards gem [ordinary] guaranteed add (⟨0,1⟩,⟨0,1⟩) 1
#guard resumed.probability (fun x => x.2 == ⟨1,1⟩) == 1/2
end FiniteExamples.GemDrops
```

A guaranteed gem does not guarantee a sapphire. {name Gamelib.FirstHit.Streak.Guaranteed.check}`Guaranteed.check` accepts a table exactly when every positive-weight item passes the hit test. A zero-weight miss is harmless. The check leaves weights and ticket order intact.

{name Gamelib.FirstHit.Streak.rewards}`FirstHit.Streak.rewards` passes every item to the recorder, including ordinary misses. Use a set for unique collectibles, counts for inventory or a list for an ordered history. Equal counter and inventory pairs merge after each draw. Keeping complete histories can make the number of states grow exponentially.

{name Gamelib.FirstHit.Streak.advanceRewards}`advanceRewards` continues from observed counters and inventory. The recorder cannot change the draw odds. {name Gamelib.FirstHit.Streak.rewards_probability}`rewards_probability` proves agreement with the {ref "finite-reset-after-each-hit"}[counter model] for every event on the counters. Use {name Gamelib.FirstHit.Streak.rewards_preserves}`rewards_preserves` to prove an inventory rule by checking the initial bag and one update.

## Change drop rates after collecting an item
%%%
tag := "finite-inventory-odds"
%%%

A player collects a ruby first and a sapphire second. An ordinary chest gives the next gem with probability 1/2 before the ruby and 1/4 afterward. A miss gives dust. The next chest after dust always gives the next gem. Once the player owns both gems, further gem drops give sapphires.

Import `Gamelib.Core.FirstHit`.

```lean
namespace FiniteExamples.Collection
open Gamelib FirstHit.Streak

def gem (item : String) := item == "ruby" || item == "sapphire"

def chests : RewardPolicy gem (List String) where
  limit := 1
  ordinary bag _ :=
    if "ruby" ∈ bag then ⟨[("sapphire",1),("dust",3)],by decide⟩
    else ⟨[("ruby",1),("dust",1)],by decide⟩
  forced bag :=
    if "ruby" ∈ bag then ⟨.certain "sapphire",by decide⟩
    else ⟨.certain "ruby",by decide⟩
  record bag item := if gem item then bag.insert item else bag

#guard (chests.outcomes [] 0 2).probability (fun x => x.2.length == 2) == 1/8
#guard (chests.outcomes ["ruby"] 1 1).probability (fun x => "sapphire" ∈ x.2) == 1
#guard (chests.outcomes [] 0 4).probability (fun x => x.2.length == 2) == 1

example (n : Nat) :
    (chests.outcomes [] 0 (2*n)).probability (fun x => n ≤ x.1.hits) = 1 := by
  apply chests.chance_one
  change n * (1+1) ≤ min 0 1 + 2*n
  omega
end FiniteExamples.Collection
```

{name Gamelib.FirstHit.Streak.RewardPolicy.outcomes}`RewardPolicy.outcomes` selects both tables from the inventory before the draw. The ordinary table also receives the current miss count. A zero limit skips ordinary draws.

{name Gamelib.FirstHit.Streak.RewardPolicy.chance_one}`RewardPolicy.chance_one` counts hits, including duplicates. To prove a rule about the collection itself, use {name Gamelib.FirstHit.Streak.RewardPolicy.preserves}`RewardPolicy.preserves` to check the starting inventory and every positive-weight item in each selected table.

## Stop when a collection is complete
%%%
tag := "finite-stop-collection"
%%%

Each chest has a 1/2 chance to give the next missing gem. After a miss the next chest always gives it. The player stops after collecting two gems or opening four chests. How many chests does the player open on average?

Import `Gamelib.Core.FirstHit`.

```lean
namespace FiniteExamples.StopChests
open Gamelib FirstHit.Streak

def chests : RewardPolicy id Nat where
  limit := 1
  ordinary _ _ := ⟨[(true,1),(false,1)],by decide⟩
  forced _ := ⟨.certain true,by decide⟩
  record count found := count + found.toNat

def start : FirstHit.Streak × Nat := (⟨0,0⟩,0)
def completeBag (x : FirstHit.Streak × Nat) := decide (x.2 ≥ 2)
def result := FirstHit.runUntil chests.step completeBag start 4

#guard result.expectation (fun x => x.1) == 3
#guard result.probability (fun x => x.1 == 4 && completeBag x.2) == 1/4
#guard FirstHit.minimumDeadline chests.step completeBag start (3/4) 4 == some 3
#guard FirstHit.minimumDeadline chests.step completeBag start 1 3 == none
-- With no guaranteed draw, a 1/100 chance per attempt first reaches
-- a cumulative probability of at least 1/2 on attempt 69.
def rare (_ : Bool) : Distribution Bool := ⟨[(true,1),(false,99)],by decide⟩
#guard FirstHit.minimumDeadline rare id false (1/2) 1000 == some 69
#guard FirstHit.reached rare id false 69 == 1 - (99/100 : Rat)^69
end FiniteExamples.StopChests
```

{name Gamelib.FirstHit.runUntil}`FirstHit.runUntil` takes a weighted transition and a goal test. It returns elapsed steps and the state where each run stopped. The starting state counts as step zero. At the deadline, test the returned state to distinguish success from timeout. The mean includes time spent on unsuccessful runs.

{name Gamelib.FirstHit.reached}`FirstHit.reached` counts a visit even if a later transition would consume the gems. {name Gamelib.FirstHit.minimumDeadline}`FirstHit.minimumDeadline` finds the first step where this probability reaches the requested rate. A result of `none` rules out every step through the supplied cap. {name Gamelib.Chain.within_eq_reached}`Chain.within_eq_reached` proves agreement with the Markov chain deadline calculation.

For long deadlines, use `reached` when you only need the probability. Compiled code merges all successful runs into one outcome. `minimumDeadline` advances the remaining states once per step and stops at the first qualifying probability. The cost still depends on how many distinct unfinished states remain and the size of the exact weights.

## Find the earliest attempt for a target probability
%%%
tag := "finite-find-the-earliest-attempt-for-a-target-probability"
%%%

A key has a 1/4 chance on the first attempt. The second attempt can only drop a map. The third gives another 1/2 chance at the key. The cumulative probability stays at 1/4 through attempt two, then rises to 5/8.

Import `Gamelib.Core.FirstHit`.

```lean
namespace FiniteExamples.FindTheEarliestAttemptForATargetProbability
open Gamelib

def key (item : String) := item == "key"
def chests : List (Distribution String) :=
  [⟨[("key",1),("map",3)],by decide⟩,
   .certain "map",
   ⟨[("key",1),("coin",1)],by decide⟩]

#guard FirstHit.firstAtLeast key chests (1/4) == some 1
#guard FirstHit.firstAbove key chests (1/4) == some 3
#guard FirstHit.firstAtLeast key chests (5/8) == some 3
#guard FirstHit.firstAbove key chests (5/8) == none
#guard FirstHit.firstAtLeast key chests (9/10) == none
#guard FirstHit.firstAtLeast key chests 0 == some 0
end FiniteExamples.FindTheEarliestAttemptForATargetProbability
```

Use `firstAtLeast` for an inclusive target and `firstAbove` for a strict one. Both compare exact rational thresholds, starting at attempt zero with probability zero. Targets outside the unit interval follow the same comparisons. Negative targets pass immediately and targets above one never pass. The scan updates the total weight and the weight of all misses once per visited table. It stops at the first passing attempt.

`firstAtLeast_spec` and `firstAbove_spec` prove minimality on success. A result of `none` rules out every deadline, including deadlines beyond the schedule. `probabilityBy_mono` proves that allowing more attempts cannot reduce the probability. By `firstAtLeast_one`, a target of one gives exactly the same deadline as `guarantee`.

## Budget for a sequence of attempts
%%%
tag := "finite-budget-for-a-sequence-of-attempts"
%%%

The first chest costs two keys. The second is free after a miss. The third costs five keys and guarantees a map. With two keys the player can try twice. Six keys give the same chance of success because the third chest requires five more keys.

Import `Gamelib.Core.FirstHit`.

```lean
namespace FiniteExamples.BudgetForASequenceOfAttempts
open Gamelib

def found (item : String) := item == "map"
def route : List (FirstHit.Attempt String) :=
  [⟨2,⟨[("map",1),("coin",3)],by decide⟩⟩,
   ⟨0,⟨[("map",1),("coin",1)],by decide⟩⟩,
   ⟨5,.certain "map"⟩]

#guard FirstHit.affordable route 2 == 2
#guard FirstHit.probabilityWithin found route 6 == 5/8
#guard FirstHit.minimumBudget found route (5/8) == some 2
#guard FirstHit.minimumBudget found route (3/4) == some 7
#guard FirstHit.expectedSpend found route 7 == 31/8
#guard (FirstHit.spending found route 2).entries ==
  [((some 1,2),2),((some 2,2),3),((none,2),3)]
end FiniteExamples.BudgetForASequenceOfAttempts
```

For {ref "economy-fund-repeated-attempts-with-several-resources"}[multiple resources and refunds], use `FirstHit.StockAttempt`. Here each attempt charges a nonnegative integer cost in one resource before the draw. The player stops at the first success, the first unaffordable attempt or the end of the list. A missed draw adds no resources. A free attempt can follow a zero balance. The player cannot skip an unaffordable step to reach a later free one.

`minimumBudget` returns the smallest starting balance that reaches the target probability. A result of `none` rules out every budget. `minimumBudget_iff` proves that a balance covers this minimum exactly when `probabilityWithin` reaches the target.

`spending` gives the joint distribution of the first successful attempt and actual cost. An outcome of `(none,2)` means that the player spent two keys without finding a map. With seven keys available, only the 3/8 of runs that miss twice pay for the third chest. The expected cost is 2 + 5 × 3/8 = 31/8 keys. `spending_bound` proves that no entry exceeds the budget. `spending_probability` proves that the success probability agrees with `probabilityWithin`.

## Budget for several rewards after odds reset
%%%
tag := "finite-budget-for-several-rewards-after-odds-reset"
%%%

A player needs two map fragments. Each chest costs two keys and has a one-half chance of giving a fragment. After a miss, three more keys guarantee the fragment. Each success resets the schedule.

Import `Gamelib.Core.CompletionCost`.

```lean
namespace FiniteExamples.BudgetForSeveralRewardsAfterOddsReset
open Gamelib

def chest : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩
def fragment : List (FirstHit.Attempt Bool) := [⟨2,chest⟩,⟨3,.certain true⟩]
def both := FirstHit.completionCosts id [fragment,fragment]

#guard both.chanceWithin 4 == 1/4
#guard both.chanceWithin 7 == 3/4
#guard both.minimumCost (1/2) == some 7
#guard both.minimumCost 1 == some 10

def oneChance := FirstHit.completionCosts id [fragment,[⟨2,chest⟩]]
#guard oneChance.chanceWithin 100 == 1/2
#guard oneChance.minimumCost (3/4) == none
end FiniteExamples.BudgetForSeveralRewardsAfterOddsReset
```

Two immediate hits cost four keys. One miss costs seven keys in total, regardless of which chest misses. Missing once on each fragment costs ten keys. In `oneChance`, the second fragment has no retry, so extra keys cannot raise the completion probability above one half.

Pass one schedule per required success. Use `List.replicate n fragment` for identical resets. Each stage starts independently of the previous outcomes. Within a stage, each attempt's table applies after all previous attempts missed. For different hit rules, combine individual `FirstHit.hitCost` distributions with `Distribution.plusCost`.

A `some n` outcome records the total cost to finish. A `none` outcome retains the probability that a stage runs out of attempts. Use {ref "finite-budget-for-a-sequence-of-attempts"}[spending] to measure what a player pays on failed attempts within one stage. An empty list of stages finishes for free. An empty required stage makes completion impossible.

`chanceWithin_plusCost` proves that a first stage costing `n` leaves the remaining stages a budget of `budget - n`. Failed and unaffordable outcomes contribute zero. The calculation merges equal total costs after each stage. The number of distinct costs can still grow rapidly if stages have different prices.

`minimumCost_spec` proves that the returned budget is the least one meeting the target. A nonpositive target needs zero keys. A result of `none` rules out every budget. `completionCosts_single` proves agreement with `FirstHit.probabilityWithin` for a single stage.

## Change the next attempt after a draw
%%%
tag := "finite-change-the-next-attempt-after-a-draw"
%%%

An expedition needs a map. The first search costs two keys and finds either a clue or a locked box. A clue leads to the map for one more key. Opening the box costs three keys. Half the boxes contain the map. The others contain a voucher for a free final search.

Import `Gamelib.Simulation.AttemptPlan`.

```lean
namespace FiniteExamples.ChangeTheNextAttemptAfterADraw
open Gamelib

inductive Search where
  | start | clue | box | voucher | map
  deriving DecidableEq, Repr

def expedition : AttemptPlan Search where
  goal := (· == .map)
  next
    | .start => some ⟨2,⟨[(.clue,1),(.box,1)],by decide⟩⟩
    | .clue => some ⟨1,.certain .map⟩
    | .box => some ⟨3,⟨[(.map,1),(.voucher,1)],by decide⟩⟩
    | .voucher => some ⟨0,.certain .map⟩
    | .map => none

def costs := expedition.completionCosts .start 3
#guard costs.minimumCost (1/2) == some 3
#guard costs.minimumCost 1 == some 5
#guard (expedition.completionCosts .start 2).chanceWithin 5 == 3/4

def runs := expedition.outcomes .start 4 3
#guard runs.expectation (fun r => r.spent) == 5/2
#guard runs.probability (fun r =>
  expedition.stopReason 4 3 r == some (.insufficient 3)) == 1/2
end FiniteExamples.ChangeTheNextAttemptAfterADraw
```

With four keys, half the players follow the clue and spend three. The rest spend two and cannot afford the box. The mean spend is 5/2 keys. Five keys guarantee the map in three attempts. The voucher still consumes an attempt, so two attempts leave a one-quarter chance of failure even with unlimited keys.

Use `AttemptPlan` when the next price or distribution depends on the current state. Include any relevant history in that state, such as the number of consecutive misses. Each transition charges a nonnegative price before the draw. Use {ref "finite-choose-a-draw-using-the-remaining-budget"}[a policy] when the next choice depends on available funds. For {ref "finite-budget-for-several-rewards-after-odds-reset"}[independent resets], a list of schedules suffices.

`outcomes` records the final state, actual spending and number of attempts. Call `stopReason` with the same budget and limit. It checks success first, then the attempt limit, then whether another attempt exists and whether it is affordable. `.insufficient` reports the next price. `none` means play can continue. `outcomes_spec` proves every final record has a stop reason and stays within both bounds.

`completionCosts` computes one table for a fixed attempt limit. `completionCosts_probability` proves that `chanceWithin` gives the same success probability as running `outcomes` with that budget. Equal records merge after each transition. The state space can still grow quickly when recorded histories differ.

## Choose a draw using the remaining budget
%%%
tag := "finite-choose-a-draw-using-the-remaining-budget"
%%%

A player searches for a map twice. A search costs one key and succeeds half the time. On the last attempt, the player buys a guaranteed map if exactly two keys remain. With more keys, the player saves them for the next expedition and tries the cheaper search again.

Import `Gamelib.Simulation.AttemptPlan`.

```lean
namespace FiniteExamples.ChooseADrawUsingTheRemainingBudget
open Gamelib

def search : AttemptPolicy Bool where
  goal := id
  choose _ funds remaining :=
    if remaining == 1 && funds == 2 then some ⟨2,.certain true⟩
    else some ⟨1,⟨[(false,1),(true,1)],by decide⟩⟩

#guard search.successChance false 3 2 == 1
#guard search.successChance false 4 2 == 3/4
#guard search.minimumBudget false 2 4 1 == some 3
#guard search.minimumBudget false 2 2 1 == none
#guard (search.outcomes false 3 2).expectation (fun r => r.spent) == 2
end FiniteExamples.ChooseADrawUsingTheRemainingBudget
```

After a miss with three starting keys, two remain and the player buys the map. With four starting keys, three remain and the player risks another miss. A larger budget can lower this policy’s success probability.

`choose` receives the current state, unspent funds and attempts remaining, including the current one. Return `none` to stop with `.exhausted`. An unaffordable choice stops immediately with `.insufficient`. A free draw uses one attempt. `outcomes_spec` proves that every returned record respects both limits and has a stop reason. `successChance_step` relates the success probability to the weighted chances after paying for the selected draw.

`minimumBudget start limit cap target` checks budgets from zero through the inclusive cap. `minimumBudget_spec` proves that a returned budget is the smallest passing one. A result of `none` excludes budgets only through the cap. To compare all available choices, {ref "finite-choose-the-best-draw-after-each-result"}[optimize a menu of draws].

Use `AttemptPlan.toPolicy` for a {ref "finite-change-the-next-attempt-after-a-draw"}[state-only plan]. It preserves the full outcome distribution. For repeated budget queries on such a plan, compute its completion table once and use `Distribution.minimumCost`.

## Replay a policy from a seed
%%%
tag := "finite-replay-a-policy-from-a-seed"
%%%

A chest costs two coins. After a miss, a second chest costs three coins and raises the chance of a prize from 1/4 to 2/3. The generator produces four possible values per word. The first draw uses one word, and each attempt to generate a ticket for the second chest uses two.

Import `Gamelib.Simulation.AttemptReplay`.

```lean
namespace FiniteExamples.ReplayAPolicyFromASeed
open Gamelib

inductive Stage where
  | opening | retry | prize | closed
  deriving DecidableEq, Repr
open Stage

def chest : AttemptPlan Stage where
  goal := (· == prize)
  next
    | opening => some ⟨2,⟨[(prize,1),(retry,3)],by decide⟩⟩
    | retry => some ⟨3,⟨[(prize,4),(closed,2)],by decide⟩⟩
    | _ => none

def stream : TicketSource Nat 4 where
  next i := (([3,3,3,1,2] : List (Fin 4))[i]?.getD 0,i+1)

def play (fuel budget : Nat) :=
  chest.toPolicy.replay stream fuel budget 3 0 opening

#guard (play 2 5).last == ⟨prize,5,2⟩
#guard (play 2 5).reason == some .success
#guard (play 2 5).trace.consumed == 5
#guard (chest.outcomes opening 5 3).probability (· == (play 2 5).last) == 1/2

#guard (play 2 4).reason == some (.insufficient 3)
#guard (play 2 4).trace.state == 1
#guard (play 1 5).reason == none
#guard (play 1 5).last == ⟨retry,2,1⟩
#guard (play 1 5).trace.status == .exhausted 2
#guard (play 1 5).trace.state == 3

def resumed := chest.toPolicy.resume stream 1 5 3 (play 1 5)
#guard resumed == play 2 5
#guard resumed.trace.rows.map TicketSource.Row.used == [1,4]

#guard (chest.toPolicy.checkedResume stream 1 1 5 3 0 opening (play 1 5)).toOption == some resumed

-- The same first draw can stop for a different reason under a new draw limit.
private def checkResult1 : Bool :=
  match chest.toPolicy.checkedResume stream 2 1 4 1 0 opening (play 2 4) with
    | .error (.reason (some .limit) (some (.insufficient 3))) => true
    | _ => false
#guard checkResult1
end FiniteExamples.ReplayAPolicyFromASeed
```

Pass the source, attempts to generate each ticket, spending budget, draw limit, initial generator state and starting game state to `AttemptPolicy.replay`. Use `toPolicy` for a state-only plan. The policy sees the new state, remaining balance and remaining draws after each accepted ticket. Each trace row includes the cumulative spending and draw count.

The first word selects a miss. With four coins, the policy stops before generating a second ticket. With five coins, the generator tries the pair `[3,3]`. Its value 15 falls outside the complete blocks of six. With one attempt per ticket the source stops there. With two attempts the next pair `[1,2]` selects ticket zero and awards the prize. Only the accepted draw costs three coins.

Check `reason` for success, a draw limit, no available offer or insufficient funds. A source failure leaves `reason` empty and sets `trace.status` to `.exhausted` or `.tooLarge`. A completed trace can still end without a prize.

To resume, pass the source, additional attempts per ticket, original spending budget, original draw limit and saved replay. The example resumes at generator state 3 with two coins already spent. It pays three more coins once the retry succeeds. The second row counts all four words, including the rejected pair. A completed run or a `.tooLarge` failure stays unchanged.

`resume_replay` proves equality with a fresh run using the larger attempt budget. Use `resume` for a replay already known to match the current rules.

For a saved game, `checkedResume` runs the policy from the initial seed and starting state before continuing. Supply the original attempt budget followed by the increment. It compares the full draw trace, the final record and the stop reason, in that order. With four coins and a limit of three draws, the player cannot pay for the second chest. Changing the limit to one leaves the draw and spending unchanged but triggers the limit first.

`checkedResume_ok_iff` and `checkedResumeWide_ok_iff` prove that an accepted save matches the reconstructed run and the returned result matches a fresh run with the larger budget. A match covers this recording only. Changes to branches the recording never visits can go undetected.

`replay_possible` proves that every completed record has positive probability under `outcomes`. Here the chance of winning on the second draw is `3/4 * 2/3 = 1/2`. The theorem concerns reachability. Frequencies over seeds depend on the generator. `replay_spec` also checks the paid prefix and final generator state when sampling stops early.

## Find a policy change on an unrecorded branch
%%%
tag := "finite-find-a-policy-change-on-an-unrecorded-branch"
%%%

A patch raises the retry price from two coins to three. A saved run that won on the first draw never sees this change. To check all possible branches, supply the spending budget, draw limit and starting state to `firstChange`.

Import `Gamelib.Verification.AttemptPatch`.

```lean
namespace FiniteExamples.FindAPolicyChangeOnAnUnrecordedBranch
open Gamelib

inductive Stage where
  | opening | retry | prize
  deriving DecidableEq, Hashable, Repr
open Stage

def chest (price : Nat) : AttemptPolicy Stage where
  goal := (· == prize)
  choose s _ _ := match s with
    | opening => some ⟨1,⟨[(prize,2),(retry,1)],by decide⟩⟩
    | retry => some ⟨price,.certain prize⟩
    | prize => none

def live := chest 2
def patch := chest 3

#guard live.firstChange patch 4 2 opening ==
  some ⟨[2],⟨retry,1,1⟩,.cost 2 3⟩
#guard live.firstChange patch 3 2 opening ==
  some ⟨[2],⟨retry,1,1⟩,.stop none (some (.insufficient 3))⟩
#guard live.firstChange patch 4 1 opening == none
#guard live.exposureChance patch 4 2 opening == 1/3
#guard live.exposureChance patch 4 1 opening == 0
#guard (live.exposure patch 4 2 opening).rates ==
  [(none,2/3),(some (⟨retry,1,1⟩,.cost 2 3),1/3)]
#guard live.followTickets 4 2 opening [2] == some ⟨retry,1,1⟩
#guard patch.followTickets 4 2 opening [2] == some ⟨retry,1,1⟩
end FiniteExamples.FindAPolicyChangeOnAnUnrecordedBranch
```

Tickets zero and one win immediately. Ticket two leads to a retry after spending one coin. With four coins the two prices are both affordable. With three coins the patch stops the run. With only one draw allowed, the limit takes effect before either retry price matters.

With two draws and four coins, `exposure` assigns `2/3` to runs that see no change and `1/3` to the retry price change. Each run counts once, at its first changed offer. If a single ticket changes in the opening table, `exposureChance` is `1` because every run reaches that table before drawing a ticket.

`exposureChance_eq_zero_iff` proves that the chance is zero exactly when `firstChange` returns `none`. The proof uses `Distribution.expectation_eq_zero_iff_draw`. A nonnegative score has mean zero exactly when every drawable outcome scores zero. Rows with zero weight cannot expose a change.

The witness lists the tickets *before* the changed offer. An empty list means the opening offer differs. `changeAt` compares stop reasons first, then prices, then the first ticket whose result differs. In a stop difference, `none` means that side still offers a draw. In a ticket difference, `none` means the ticket falls outside that table. Row reordering can change ticket mappings even when probabilities stay equal.

`firstChange_some` proves that the ticket list reaches the same record on both versions and no shorter list exposes a difference. `firstChange_eq_none_iff` covers all ticket logs from this start, budget and limit. It does not constrain other starting conditions or the game's random generator.

The search visits records in order of draw count. `Distribution.ticketStarts` supplies one ticket per positive-weight row. `distinctFirstBy` keeps the first path to each combination of state, spending and attempt count. The number of reachable records can still grow with the draw limit.

## Resume a save across a policy patch
%%%
tag := "finite-resume-a-save-across-a-policy-patch"
%%%

Splitting the two coin tickets across two rows preserves their order. The patch also removes a zero-weight row. A source that emits one bit at a time needs two bits per attempt to select from three tickets.

Import `Gamelib.Verification.AttemptPatch`.

```lean
namespace FiniteExamples.ResumeASaveAcrossAPolicyPatch
open Gamelib

def chest (table : Distribution String) : AttemptPolicy String where
  goal := (· == "gem")
  choose _ _ _ := some ⟨1,table⟩

def live := chest ⟨[("coin",2),("map",0),("gem",1)],by decide⟩
def patch := chest ⟨[("coin",1),("coin",1),("gem",1)],by decide⟩

def bits : TicketSource Nat 2 where
  next n := (⟨n%2,by omega⟩,n/2)

#guard live.firstChange patch 2 2 "start" == none

def saved := live.replay bits 1 2 2 7 "start"
#guard saved.trace.status == .exhausted 2
#guard saved.trace.state == 1
#guard patch.resume bits 1 2 2 saved == live.replay bits 2 2 2 7 "start"

example (clean : live.firstChange patch 2 2 "start" = none) (seed fuel : Nat) :
    live.replay bits fuel 2 2 seed "start" = patch.replay bits fuel 2 2 seed "start" :=
  live.replay_eq_of_no_change patch 2 2 clean bits fuel seed
end FiniteExamples.ResumeASaveAcrossAPolicyPatch
```

The first pair of bits from seed 7 gives 3, outside the accepted range. The source stops at seed 1. The patch resumes the interrupted draw with one extra attempt. The replay includes the two rejected bits in the first row's consumption.

`replay_eq_of_no_change` covers every seed and attempt budget for the same generator. It preserves rewards, spending, ticket numbers, word counts, stop reasons and the final generator state. It also covers failures to generate a ticket. The proof uses `TicketSource.runWide_single_congr` to show that equal ticket mappings preserve each draw.

`resume_of_no_change` applies to a save produced by the original policy. If the save may have changed, use `checkedResume`. The theorem `checkedResume_eq_of_no_change` guarantees the same diagnostic or resumed result under both policies, even for an inconsistent save. These guarantees require the same starting state, spending budget and draw limit used in the comparison.

## Choose the best draw after each result
%%%
tag := "finite-choose-the-best-draw-after-each-result"
%%%

A map costs four keys. Searching costs one key and finds the map half the time. A miss gives the player a clue that reduces the purchase price to one key. With two attempts, the player can guarantee a map for at most two keys.

Import `Gamelib.Simulation.AttemptMenu`.

```lean
namespace FiniteExamples.ChooseTheBestDrawAfterEachResult
open Gamelib

inductive State where
  | start | clue | map
  deriving DecidableEq, Hashable

inductive Action where
  | search | buy
  deriving DecidableEq

def expedition : AttemptMenu State Action where
  goal := (· == .map)
  actions _ := [.search,.buy]
  draw s a := match a with
    | .search => ⟨1,⟨[(.map,1),(.clue,1)],by decide⟩⟩
    | .buy => ⟨if s == .clue then 1 else 4,.certain .map⟩

#guard expedition.best .start 2 2 == ⟨some .search,1⟩
#guard expedition.best .clue 1 1 == ⟨some .buy,1⟩
#guard expedition.minimumBudget .start 2 4 1 == some 2
#guard expedition.minimumBudget .start 1 4 1 == some 4
#guard expedition.policy.expectedSpend .start 2 2 == 3/2
#guard expedition.budgetCurve .start 1 4 == [(0,0),(1,1/2),(4,1)]
#guard expedition.budgetCurve .start 2 4 == [(0,0),(1,1/2),(2,1)]
#guard expedition.resourceFrontier .start 4 4 1 == [(1,4),(2,2)]
#guard expedition.resourceFrontier .start 4 1 1 == []
end FiniteExamples.ChooseTheBestDrawAfterEachResult
```

`best state budget attempts` returns the next action and the maximum success probability. `policy` makes a fresh decision after each draw. It stops at the goal, when the attempt limit runs out or when every affordable option has zero success probability. On a positive tie, the first listed action wins. The objective is success probability alone. Reordering tied choices can change expected spending.

`best_choice` proves that each selected action is available and affordable. `policy_successChance` proves that running the policy achieves the reported probability. `best_optimal` bounds every {ref "finite-choose-a-draw-using-the-remaining-budget"}[policy] with the same goal that stops or uses a listed draw at each decision.

`minimumBudget start limit cap target` searches budgets from zero through the inclusive cap. Extra funds preserve every affordable choice, so `best_mono` allows binary search. `minimumBudget_spec` proves that no allowed policy can achieve the target with less money. If the search returns `none`, no allowed policy meets the target within the cap.

The direct search evaluates each affordable action and its successor branches recursively. It needs no list of states. Use {ref "finite-reuse-decisions-across-repeated-draws"}[cached decisions] when different paths reach the same situation.

## Find budgets that improve success
%%%
tag := "finite-find-budgets-that-improve-success"
%%%

Read each pair from `budgetCurve start limit cap` as a budget and its maximum success probability. In the map example above, with one attempt the second and third keys buy no improvement. The fourth key guarantees success. With two attempts the guarantee starts at two keys. The last probability holds through the inclusive cap.

`budgetCurve_spec` proves the list starts at zero and contains every strict increase in budget order. `budgetCurve_minimum` proves each budget is the least that attains its probability. Changes in the chosen action or expected spending alone do not add rows.

The search compares endpoint probabilities and skips intervals where they agree. Each tested budget uses a fresh decision cache. If every key improves success, the search visits every budget. For one target, use `minimumBudgetCached`.

For other functions on natural numbers, `Threshold.changePoints` uses the same search. Its guarantee requires equal endpoints to imply a constant value throughout the interval. A reward that rises and later returns to its initial value can hide changes from this search.

See the example in {ref "finite-choose-the-best-draw-after-each-result"}[Choose the best draw after each result].

## Find the fewest attempts at a fixed budget
%%%
tag := "finite-find-the-fewest-attempts-at-a-fixed-budget"
%%%

Each free draw succeeds half the time. The chance of missing all four draws is 1/16. Four attempts therefore suffice for a 15/16 target. Three attempts give only 7/8.

Import `Gamelib.Simulation.AttemptMenu`.

```lean
namespace FiniteExamples.FindTheFewestAttemptsAtAFixedBudget
open Gamelib

def freeDraw : AttemptMenu Bool Unit where
  goal := id
  actions _ := [()]
  draw _ _ := ⟨0,⟨[(true,1),(false,1)],by decide⟩⟩

#guard freeDraw.minimumAttempts false 0 3 (15/16) == none
#guard freeDraw.minimumAttempts false 0 (10^12) (15/16) == some 4
#guard freeDraw.resourceFrontier false (10^12) 10 (15/16) == [(4,0)]
end FiniteExamples.FindTheFewestAttemptsAtAFixedBudget
```

`minimumAttempts start budget cap target` uses `Threshold.findGrowing?` to try zero, one, two, four and so on up to the inclusive cap. Once a probe succeeds, binary search finds the first passing limit. Each probe uses cached decisions. `minimumAttempts_spec` proves the policy reaches the target at the returned limit and no allowed policy reaches it sooner. A result of `none` rules out every limit through the cap.

## Trade attempts for budget
%%%
tag := "finite-trade-attempts-for-budget"
%%%

Use `resourceFrontier start maxAttempts maxBudget target` to find every minimal pair of *(attempt limit, budget)* that reaches a probability target. Both caps are inclusive. The map example gives two ways to guarantee success.

:::table +header
*
  * Attempts
  * Keys
  * Plan
*
  * 1
  * 4
  * Buy the map immediately.
*
  * 2
  * 2
  * Search once and buy the map after a miss.
:::

With one key, the list is empty. With a target of zero, the only row is `(0,0)`. A free draw can reduce the budget to zero while still consuming an attempt. To inspect the policy for a row `(n,b)`, run `solve start b n` or `solveEfficient start b n`. The budget caps spending on any path. Mean spending can be lower.

`resourceFrontier_spec` proves that the list is ordered by increasing attempts and contains exactly the feasible pairs where reducing either resource without increasing the other makes the target unreachable. `resourceFrontier_covers` proves every feasible allocation within the caps has a listed alternative that uses no more of either resource.

When a positive target requires a draw, the cheapest opening sets a lower bound on the budget. The search probes increasing attempt limits at that price. Once the target is reachable, extra attempts cannot lower the budget further. If the cheapest opening exceeds the cap, the result is empty.

For example, a player can pay nine keys to finish immediately or three keys for a draw with free retries. Each draw succeeds half the time. Four draws suffice for a 15/16 chance, so even a trillion-attempt cap only yields two choices.

Import `Gamelib.Simulation.AttemptMenu`.

```lean
namespace FiniteExamples.TradeAttemptsForBudget
open Gamelib

def entry : AttemptMenu Nat Bool where
  goal := (· == 2)
  actions s := if s == 0 then [true,false] else [false]
  draw s fast := if fast then ⟨9,.certain 2⟩
    else ⟨if s == 0 then 3 else 0,⟨[(2,1),(1,1)],by decide⟩⟩

#guard entry.resourceFrontier 0 (10^12) 10 (15/16) == [(1,9),(4,3)]
#guard entry.resourceFrontier 0 3 10 (15/16) == [(1,9)]
#guard entry.resourceFrontier 0 4 2 (15/16) == []
end FiniteExamples.TradeAttemptsForBudget
```

If the cheapest opening budget never reaches the target, the search can still reach the full attempt cap. Each probability query builds its own decision cache.

For other tests that stay true when either coordinate increases, use `Threshold.minimalPairs test maxX maxY`. It searches the second coordinate by binary search and skips stretches where the minimum stays constant. `Threshold.minimalPairsFrom test minY maxX maxY` restricts the second coordinate to the inclusive interval from `minY` to `maxY`. Its results are minimal within that interval.

## Compare first draws and their costs
%%%
tag := "finite-compare-first-draws-and-their-costs"
%%%

Buying a map guarantees success for four keys. Searching costs one key. On a miss, a clue reduces the purchase price to one key. Compare the choices with one attempt left and again with two.

Import `Gamelib.Simulation.AttemptMenu`.

```lean
namespace FiniteExamples.CompareFirstDrawsAndTheirCosts
open Gamelib

def maps : AttemptMenu Nat String where
  goal := (· == 2)
  actions _ := ["search","buy"]
  draw state action :=
    if action == "search" then ⟨1,⟨[(1,1),(2,1)],by decide⟩⟩
    else ⟨if state == 1 then 1 else 4,.certain 2⟩

#guard maps.actionValues 0 4 1 ==
  [.available "search" 1 (1/2) (1/2),.available "buy" 4 1 0]
#guard maps.actionValues 0 4 2 ==
  [.available "search" 1 1 0,.available "buy" 4 1 0]
#guard maps.actionValues 0 2 2 ==
  [.available "search" 1 1 0,.unavailable "buy" 4]

def meanCost (action : String) :=
  (maps.startWith? 0 4 2 action).map fun p =>
    p.expectedSpend 0 4 2

#guard meanCost "search" == some (3/2)
#guard meanCost "buy" == some 4
end FiniteExamples.CompareFirstDrawsAndTheirCosts
```

Each `.available` row lists the action, upfront price, probability of success and probability lost relative to the best first draw. The chance assumes optimal choices after the first draw. With one attempt, searching costs 50 percentage points of success probability. With two attempts, both choices guarantee success, but searching first saves 5/2 keys on average.

`actionValues` keeps menu order and uses one cache across the choices. An unaffordable draw gets an `.unavailable` row with its price. An affordable draw can have zero chance of success. If every chance is zero, every loss is zero and `best` recommends stopping. The list is empty at the goal or with no attempts left.

`startWith?` returns a policy for the requested opening draw. Use the same initial state, budget and attempt limit when running it. It returns `none` for an unlisted or unaffordable action or when the run has ended. `available_spec` proves that the policy attains the reported chance, that no allowed policy starting with that draw can do better, and that the loss is nonnegative.

## Minimize spending at maximum success
%%%
tag := "finite-minimize-spending-at-maximum-success"
%%%

Use `efficient` when the order of equally successful actions should depend on their expected total cost. In this menu, buying comes first. With one attempt, buying is the only guaranteed win. With two attempts, searching guarantees success too. Half the runs finish after spending one key. The other half need one more key to buy the map.

Import `Gamelib.Simulation.AttemptEfficiency`.

```lean
namespace FiniteExamples.MinimizeSpendingAtMaximumSuccess
open Gamelib

def shop : AttemptMenu Nat String where
  goal := (· == 2)
  actions _ := ["buy","search"]
  draw state action :=
    if action == "search" then ⟨1,⟨[(1,1),(2,1)],by decide⟩⟩
    else ⟨if state == 1 then 1 else 4,.certain 2⟩

#guard shop.best 0 4 2 == ⟨some "buy",1⟩
#guard shop.efficient 0 4 1 == ⟨some "buy",⟨1,4⟩⟩
#guard shop.efficient 0 4 2 == ⟨some "search",⟨1,3/2⟩⟩
#guard shop.efficientPolicy.expectedSpend 0 4 2 == 3/2
#guard shop.efficientPolicy.expectedSpend 0 1 1 == 1
end FiniteExamples.MinimizeSpendingAtMaximumSuccess
```

The score pairs success probability with mean spending across *all* runs. With one key and one attempt, even a failed search costs one key. If both scores tie, stopping takes priority, then menu order.

`efficient_spec` proves that running `efficientPolicy` yields both reported means. `efficient_chance` proves that its success probability matches `best`. By `efficient_optimal`, no allowed policy with that probability spends less on average. For repeated states, use `solveEfficient` to cache both means.

## Reuse decisions across repeated draws
%%%
tag := "finite-reuse-decisions-across-repeated-draws"
%%%

Two actions cost one key each. One has a one-half chance of success and the other a one-quarter chance. Both return the player to the same state on a miss. After any miss, both branches need the same decision for the remaining keys and attempts.

Import `Gamelib.Simulation.AttemptEfficiency`.

```lean
namespace FiniteExamples.ReuseDecisionsAcrossRepeatedDraws
open Gamelib

def draws : AttemptMenu Bool Bool where
  goal := id
  actions _ := [false,true]
  draw _ rare := if rare then ⟨1,⟨[(true,1),(false,3)],by decide⟩⟩
    else ⟨1,⟨[(true,1),(false,1)],by decide⟩⟩

def result := draws.solve false 256 256
#guard result.first == ⟨some false,((2^256-1 : Nat) : Rat) / 2^256⟩
#guard result.count == 513

def efficientResult := draws.solveEfficient false 256 256
#guard efficientResult.count == 513
#guard efficientResult.first.score.chance == result.first.value
#guard efficientResult.first.score.spend == 2 * result.first.value
#guard draws.minimumBudgetCached false 64 64 (15/16) == some 4
end FiniteExamples.ReuseDecisionsAcrossRepeatedDraws
```

`solve` stores one decision per state, remaining balance and remaining attempt count. The example stores the initial decision and two entries for each draw, one for success and one for a miss. The cache includes terminal states and zero attempts. It skips unaffordable actions and zero-weight outcomes.

Use `result.first` for the initial action and probability. Use `result.policy` to compute the spending distribution or to make subsequent choices. When queried outside the prepared branches, it falls back to the direct search. `solve_spec` proves equality with both `best` and `policy`, including ties.

`solveEfficient` uses the same cache algorithm and breaks success ties by mean spending. In this example each draw costs one key. The chance of paying for the next draw halves after each attempt, so the expected cost is the sum of 1, 1/2, …, 1/2²⁵⁵. This equals twice the chance of winning within 256 draws. `solveEfficient_spec` proves that the initial decision and the entire policy match `efficient` and `efficientPolicy`.

The cache requires `Hashable` and `DecidableEq` for the state. It saves work when branches meet again. If every path leads to a distinct state or balance, the table can grow as fast as the decision tree. `minimumBudgetCached` starts a new table at each budget it tests. `minimumBudgetCached_eq` proves that it returns the same minimum as `minimumBudget`.

To cache a custom decision rule, define an `AttemptMenu.Recurrence`. Supply a direct function, a step that reads values with one fewer attempt, and a proof that the step agrees with the direct function away from the goal. `Recurrence.prepare` returns a lookup function and the entry count. It prepares all affordable positive-weight branches. `Recurrence.prepare_eq` proves that the lookup agrees with the direct function on every query.

# Draw cards without replacement
%%%
tag := "finite-draw-cards-without-replacement"
%%%

A four-card deck contains two keys and two maps. Draw two cards. Of the six pairs of positions, four contain one key and one contains both keys. The chance of finding at least one key is 5/6.

Import `Gamelib.Core.Deck`.

```lean
namespace FiniteExamples.DrawCardsWithoutReplacement
open Gamelib

def deck := ["key","map","key","map"]
def opening := Deck.draw (· == "key") deck 2

#guard Deck.probabilityAt (· == "key") deck 2 1 == some (2/3)
#guard Deck.probabilityAt (· == "key") deck 2 3 == some 0
#guard opening.map (·.entries) == some [(0,1),(1,4),(2,1)]
#guard opening.map (·.probability (· ≥ 1)) == some (5/6)
#guard opening.map (·.expectation (fun n => n)) == some 1
#guard (Deck.draw (· == "key") deck 5).isNone
end FiniteExamples.DrawCardsWithoutReplacement
```

Use `Deck.draw` for a uniformly chosen set of positions. Each position can appear once. Equal values in different positions count separately. The result is a `Distribution Nat` of match counts. Drawing zero cards yields zero matches with probability one. An overdraw returns `none`. The distribution counts matches without tracking draw order or returning the remaining cards.

`Deck.weights` keeps an entry for each count from zero through the hand size, including impossible counts with weight zero. For a valid hand of size H from N cards, let K = min(H, N − H). Compiled code uses O(N + H + 1) integer operations and O(K+1) working counters, plus the H+1 output entries. The cost of each multiplication and division grows with the size of the integers.

Use `Deck.probabilityAt test deck H k` for the probability of exactly k matches. It returns `some 0` for an impossible count and `none` for an overdraw. It skips building the distribution. `Deck.probabilityAt_eq` proves agreement with `Deck.draw` for every input.

Use `Deck.ways` for the number of hands with k matches. If M positions match and 0 ≤ k ≤ H, `Deck.ways_eq_binomial` gives the weight as C(M, k) × C(N − M, H − k), where C is `Deck.binomial`. For hands larger than half the deck, `Deck.weights` counts the positions left behind. By `Deck.complement_ways`, a hand with k matches leaves M − k matches when k ≤ M.

Use `Deck.hands` only for small examples. It enumerates hands in the original card order. `Deck.weights_sum` proves that the weights sum to the number of hands. `Deck.probability_eq` proves that a predicate on the match count gives the same probability as counting all qualifying hands and dividing by the total.

## Replay an ordered draw
%%%
tag := "finite-replay-an-ordered-draw"
%%%

Record a zero-based position in the remaining deck for each draw. Attach original positions with `zipIdx` when copies have the same value. Here the first ticket selects the second key. The next ticket selects the map, now at position one.

Import `Gamelib.Core.Deck`.

```lean
namespace FiniteExamples.ReplayAnOrderedDraw
open Gamelib

def deck := ["key","map","key","coin"]
def log := [2,1]

#guard Deck.deal deck.zipIdx log ==
  some ⟨[("key",2),("map",1)],[("key",0),("coin",3)]⟩
#guard Deck.ticketsFor (List.range deck.length) [2,1] == some log
#guard Deck.ticketsFor deck ["key","map"] == some [0,0]
#guard Deck.deal deck [2,3] == none
#guard Deck.firstInvalid deck.length [2,3] == some (1,3)
end FiniteExamples.ReplayAnOrderedDraw
```

`Deck.deal` consumes supplied tickets. For random draws, supply a uniform ticket from zero through the current deck length minus one on each step. A bad ticket rejects the whole log. `firstInvalid` returns the first failing draw index and its ticket, both zero-based.

`Deck.deal_spec` proves that drawn and remaining cards together form a permutation of the original deck and that the remaining cards keep their relative order. `Deck.deal_append` lets you resume a replay from the remaining deck. Carry the existing position tags across turns.

`Deck.ticketsFor` converts a requested draw order to tickets. For repeated values it takes the first available copy. A request for a missing or exhausted card returns `none`. Use original position IDs to recover the exact tickets, as proved by `Deck.recover_tickets`.

## Pick one event per group and shuffle the schedule
%%%
tag := "finite-pick-one-event-per-group-and-shuffle-the-schedule"
%%%

Schedule one event from each of four groups in weeks 2, 4, 6 and 9. Each group offers three cards. There are 81 ways to choose the four cards and 24 orders, giving 1,944 tickets.

Import `Gamelib.Core.Lineup`.

```lean
namespace FiniteExamples.PickOneEventPerGroupAndShuffleTheSchedule
open Gamelib.Lineup

def events := [
  ["storm","fog","heat"],
  ["fair","concert","parade"],
  ["exam","debate","quiz"],
  ["repairs","inspection","blackout"]]
def weeks := [2,4,6,9]

def preview (ticket : Nat) := (schedule events weeks ticket).map fun log =>
  log.map fun (week,pick) => (week,pick.value)

#guard count events == 1944
#guard preview 1375 == some [(2,"exam"),(4,"blackout"),(6,"fog"),(9,"fair")]
#guard (schedule events weeks 1375).bind (ticketForSchedule events weeks) == some 1375
#guard scheduleIssue events [2,4,6] 0 == some (.slotCount 4 3)
#guard scheduleIssue events [2,4,4,9] 0 == some (.duplicate 4)
#guard scheduleIssue events weeks 1944 == some (.invalidTicket 1944 1944)
end FiniteExamples.PickOneEventPerGroupAndShuffleTheSchedule
```

Supply a uniform ticket from zero up to but excluding `count events`. Each ordered selection of positions then has probability 1/1944. With no groups and no slots, ticket zero produces the empty schedule.

Use `schedule` with one distinct key per group. Keys can identify weeks, rooms or player seats. The result preserves the supplied key order. Save the full record before projecting it to display values. `ticketForSchedule_iff` proves that a recovered ticket reproduces every key and pick in order.

If `schedule` returns `none`, `scheduleIssue` checks the slot count first, then reports the first key that appears again later, the first empty group by zero-based index or a ticket outside the valid range. `scheduleIssue_spec` verifies the reported details. For a draw without keys, use `draw` and `ticketFor`.

`draw_iff` proves the ticket bounds. `draw_exists_iff` and `draw_unique` prove that every order containing one valid pick from each group has exactly one ticket. Equal values at different positions count separately. Keep each pick's zero-based group and entry indices for replay. `ticketFor_iff` proves that recovery succeeds exactly when the ticket reproduces the full record.

The decoder reads groups in input order. For each group it divides the ticket by the group size and uses the remainder as the entry index. It divides the quotient by the number of groups still to process, including this one. That remainder is the insertion position in the shuffled tail. Keep group and entry order stable when replaying saved tickets.

## Calculate event odds for one week
%%%
tag := "finite-calculate-event-odds-for-one-week"
%%%

A schedule places one event from each group in a uniformly shuffled order. One group has two rain entries and one fog entry. The other always gives rain. Either group is equally likely to occupy the first week, so the probability of rain is `(2/3 + 1)/2 = 5/6`.

Import `Gamelib.Core.Lineup`.

```lean
namespace FiniteExamples.CalculateEventOddsForOneWeek
open Gamelib.Lineup

def weather := [["rain","fog","rain"],["rain"]]

#guard count weather == 6
#guard slotCount (· == "rain") weather == 5
#guard slotProbability (· == "rain") weather 0 == some (5/6)
#guard slotProbability (· == "rain") weather 1 == some (5/6)
#guard slotProbability (· == "snow") weather 0 == some 0
#guard slotProbability (· == "rain") weather 2 == none
#guard slotProbability (· == "fog") [["fog"],[]] 0 == none
end FiniteExamples.CalculateEventOddsForOneWeek
```

`slotProbability` returns an exact fraction for a zero-based slot under uniform tickets. It returns `none` when the slot is out of range or any group is empty. The calculation visits each group once and keeps integer totals for schedules and matches. It never generates the schedule list.

`slotCount_eq` proves that every valid slot has the same matching ticket count. `slotProbability_eq` proves agreement with checking the selected slot on every ticket. Two weeks can still be dependent. In this example, fog in the first week guarantees rain in the second.

## Update event odds after an observation
%%%
tag := "finite-update-event-odds-after-an-observation"
%%%

Rain in the first week could have come from either group. Of the six equally likely tickets, five give rain in week one. Only one of those five gives fog in week two. Observing rain therefore changes the chance of fog in week two from `1/6` to `1/5`.

Import `Gamelib.Core.Lineup`.

```lean
namespace FiniteExamples.UpdateEventOddsAfterAnObservation
open Gamelib.Lineup

def weather := [["rain","fog","rain"],["rain"]]
def rain (s : String) := s == "rain"
def fog (s : String) := s == "fog"

#guard slotProbability fog weather 1 == some (1/6)
#guard pairCount rain fog weather == 1
#guard conditionalProbability rain fog weather 0 1 == some (1/5)
#guard conditionalProbability fog rain weather 0 1 == some 1
#guard conditionalProbability fog fog weather 0 1 == some 0
#guard conditionalProbability (· == "snow") rain weather 0 1 == none
end FiniteExamples.UpdateEventOddsAfterAnObservation
```

The first predicate and slot describe the observation. The second predicate and slot describe the event to predict. If the slots coincide, the same card must pass both tests. An impossible observation or invalid slot returns `none`. A possible observation that rules out the target returns `some 0`.

`pairCount` counts tickets satisfying both tests for any two distinct valid slots. The calculation tracks both individual counts and their joint count as each group enters the schedule. It needs no list of tickets. `pairCount_eq` and `conditionalProbability_eq` prove agreement with testing every ticket under the uniform draw rule.

# Estimate progression and audit generated content
%%%
tag := "finite-estimate-progression-and-audit-generated-content"
%%%

Import `Gamelib.Verification.Markov`, `Gamelib.Verification.Generation`.

```lean
namespace FiniteExamples.EstimateProgressionAndAuditGeneratedContent
open Gamelib

def retry : Chain Bool := ⟨[false,true],fun done =>
  if done then .certain true else .percent [(true,25),(false,75)]⟩
#guard retry.hitting id == some [(false,⟨1,some 4⟩),(true,⟨1,some 0⟩)]
#guard retry.stationary == some [(false,0),(true,1)]

def maps := Distribution.percent [(0,20),(1,20),(2,20),(3,40)]
def valid : Check Nat := ⟨"nonempty",fun n => n > 0⟩
#guard maps.audit [valid] (· % 2) == ⟨[(0,["nonempty"])],4/5,2,3/8⟩
end FiniteExamples.EstimateProgressionAndAuditGeneratedContent
```

Use `Chain.hitting` for a fixed transition law. It identifies states with no route to the target, then solves rational linear equations for the remaining states. An outer `none` indicates an invalid model or failed solve. Inside a result, `expectedSteps = none` means the unconditional expected time is infinite because the hit probability is below one. The initial target takes zero steps. Only positive weights contribute edges.

`Chain.stationary` returns a unique stationary law when the normalized balance equations have a unique solution. A periodic chain can alternate forever. A chain with several absorbing classes can have many stationary laws. Use `Chain.invariantLaw` to check a proposed law. The dense solver uses quadratic storage and cubic arithmetic operations. Rational numerators and denominators can grow.

For generated content, feed the checks a finite weighted table. `Distribution.audit` lists failing positive-weight entries, passing probability, distinct passing signatures and the probability that two independent passing draws have different signatures. With no passing draws, diversity is zero and `passing` returns `none`. Use a check built from `Model.playable` to reject softlocks. The result covers only the supplied distribution.

# Replay a progress failure
%%%
tag := "finite-replay-a-progress-failure"
%%%

Import `Gamelib.Verification.Witness`.

```lean
namespace FiniteExamples.ReplayAProgressFailure
open Gamelib

def fork : Model Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => [1,3]
  | 1 => [2]
  | 2 => [1]
  | _ => []⟩
def finish (s : Nat) := s == 3

#guard fork.shortest 0 finish == some [3]
#guard (fork.softlock 0 finish).any fun w => w.path == [1] && fork.trapped 0 finish w
#guard (fork.avoiding 0 finish).any fun l => l.stem == [0] && l.loop == [1,2]
end FiniteExamples.ReplayAProgressFailure
```

Use `shortest` to find a path to a predicate. The path omits the start and includes the endpoint. Ties follow successor order. Use `follow` to replay the steps.

A softlock witness gives a shortest path into a closed region without goals. Its region can include states outside the path. `Model.softlock_sound` proves that some reachable state has no path to a goal. An avoidance witness gives one infinite run that skips the goal, even if the player could choose an exit. `Model.avoiding_never` covers every position in that run. These searches return `none` for invalid inputs as well as absent witnesses. Check `indexedValid` and start membership first. `indexedValid_eq` proves agreement with `valid`.

# Search for an LTL violation
%%%
tag := "finite-search-for-an-ltl-violation"
%%%

Import `Gamelib.Verification.LinearTime`.

```lean
namespace FiniteExamples.SearchForAnLtlViolation
open Gamelib

def queue : Model Bool := ⟨[false,true],fun done => if done then [] else [false,true]⟩
def eventuallyServed : LTL Bool := .eventually (.atom id)
def fair : LTL Bool := .weakFair (· == false) id

private def checkResult1 : Bool :=
  match queue.countertrace false eventuallyServed with
    | .ok (some l) => l.loop == [false]
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match queue.countertrace false (.implies fair eventuallyServed) with
    | .ok none => true
    | _ => false
#guard checkResult2

example (run : Nat → Bool) (hr : queue.Run false run)
    (checked : queue.countertrace false (.implies fair eventuallyServed) = .ok none) :
    (fair.implies eventuallyServed).Holds run 0 :=
  queue.countertrace_complete checked run hr
end FiniteExamples.SearchForAnLtlViolation
```

Without a fairness assumption, waiting forever violates the requirement. To search only fair runs, use an implication whose premise describes fairness. Weak fairness covers continuous enablement. Strong fairness covers repeated enablement. Record the relevant action in the state when a state alone cannot show whether it occurred.

:::table +header
*
  * Result
  * Interpretation
*
  * `.ok (some l)`
  * `Model.countertrace_run` proves that `l.read` is a legal infinite run from the start and that `p.Holds l.read 0` is false.
*
  * `.ok none`
  * `Model.countertrace_complete` proves `p.Holds run 0` for every `Model.Run` from the start, including runs that never repeat a fixed loop.
*
  * `.error .unknownStart` or `.error .invalidModel`
  * Fix the state list or transition table.
*
  * `.error (.budget n)`
  * The product requires a budget of at least `n`.
*
  * `.error .invalidWitness`
  * The internal search or replay check failed. Treat the result as inconclusive.
:::

For any successful result, `Model.countertrace_iff` relates the absence of a witness to validity on all runs. On a single trace, `Lasso.weakFair_iff_holds` and `Lasso.strongFair_iff_holds` connect the loop checks to the corresponding LTL formulas at any tick.

The algorithm assigns one truth bit to each occurrence of next or until after expanding operators. It computes predecessor bits from successor bits, then searches reachable strongly connected components for a cycle that can revisit every acceptance set. Each until obligation must either become false or reach its right operand.

Before returning `.ok none`, the checker verifies a rank for each reachable product node. Ranks cannot increase along edges. At a fixed rank, every edge must skip the same acceptance set. An infinite counterexample would eventually stay at one rank and still visit all acceptance sets, which contradicts that check. The theorem assumes a successful result. It does not rule out errors.

With `k` bits, the product contains `2^k` copies of each state and edge, including stuttering edges. The default budget of 100,000 counts product states plus edges. It does not bound elapsed time. Use CTL for branching properties that it can express directly.

# Find mixtures beyond two choices
%%%
tag := "finite-find-mixtures-beyond-two-choices"
%%%

Import `Gamelib.Simulation.Equilibrium`.

```lean
namespace FiniteExamples.FindMixturesBeyondTwoChoices
open Gamelib

def cycleGame : Contest Nat Nat := ⟨[0,1,2],[0,1,2],fun a b =>
  if a == b then (0,0) else if (a+1)%3 == b then (1,-1) else (-1,1)⟩
private def checkResult1 : Bool :=
  cycleGame.equilibria.any fun (x,y) =>
    cycleGame.balancedNash x y 0 && x.probability (· == 0) == 1/3
#guard checkResult1
end FiniteExamples.FindMixturesBeyondTwoChoices
```

`equilibria` enumerates best-response vertices for each player independently. It accepts unequal support sizes and includes pure equilibria. The search grows exponentially with the number of actions. A degenerate game can have infinitely many equilibria between vertices. Use `nash` to check a particular mixture. `equilibria_sound` guarantees that each returned pair passes that check. `balancedNash` also checks the expected payoff gap.

The equilibrium and Markov solvers use `Linear.solve`. For an input with n rows, the first n columns contain the coefficient matrix and each remaining column supplies a right-hand side. The output has one row per variable and one column per right-hand side. The solver checks the result against the original equations using exact rationals. It returns `none` for singular systems or invalid dimensions and accepts the empty system.

# Separate successful runs from abandoned attempts
%%%
tag := "finite-separate-successful-runs-from-abandoned-attempts"
%%%

Import `Gamelib.Verification.Markov`.

```lean
namespace FiniteExamples.SeparateSuccessfulRunsFromAbandonedAttempts
open Gamelib

def attempt : Chain Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => .percent [(1,50),(3,50)]
  | 1 => .certain 2
  | _ => .certain s⟩
def won (s : Nat) := s == 2
#guard attempt.byStep 0 won 3 == some #[0,0,1/2,1/2]
#guard ((attempt.passage won).bind (·.lookup 0)) == some ⟨1/2,3/2,some 2⟩
#guard ((attempt.hitting won).bind (·.lookup 0)) == some ⟨1/2,none⟩
end FiniteExamples.SeparateSuccessfulRunsFromAbandonedAttempts
```

Half the attempts enter a permanent failure state after one step. The rest succeed after two. The mean time to a decision is 1.5 steps. Successful runs take two steps. The unconditional time to success has infinite expectation.

`byStep` includes step zero and records cumulative first hits even if the process leaves the goal later. `passage` stops the decision clock at the first goal or first state with no route to a goal. Its `onSuccess` field is absent when the success probability is zero.

Use `Chain.byStep_get` to rewrite entry `i` of a successful result as `Chain.within goal i start`. The recurrence returns 1 at a goal, 0 at any other state with no steps left, and the expected value for one fewer step otherwise. `byStep_iff` also proves that the array contains exactly the entries from zero through the deadline. Use `byStep` for computation. Evaluating `within` directly can expand the full tree of paths.

# Which outcome comes first?
%%%
tag := "finite-which-outcome-comes-first"
%%%

A match starts at state 0. A win ends play at 1. A loss at 2 allows a restart. State 3 loops forever without a result.

Import `Gamelib.Verification.Markov`.

```lean
namespace FiniteExamples.WhichOutcomeComesFirst
open Gamelib

def matchPlay : Chain Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => .percent [(1,30),(2,30),(3,40)]
  | 2 => .certain 0
  | _ => .certain s⟩

def result : Nat → Option Bool
  | 1 => some true
  | 2 => some false
  | _ => none

def win (s : Nat) := result s == some true
#guard (matchPlay.firstOutcome result).bind (·.lookup 0) ==
  some [(none,2/5),(some true,3/10),(some false,3/10)]
#guard (matchPlay.hitting win).bind (·.lookup 0) == some ⟨3/7,none⟩

def firstMatch := matchPlay.absorb (fun s => (result s).isSome)
#guard firstMatch.byStep 0 win 3 == some #[0,3/10,3/10,3/10]
end FiniteExamples.WhichOutcomeComesFirst
```

The first match has a 30% chance of a win. With restarts the chance of ever winning rises to 3/7. Use `absorb` to freeze the first terminal state before asking for a deadline or a conditional time.

Choose any label type with decidable equality. In the input, `none` means play continues at that state. In each output row, the `none` column measures the probability of never reaching any label. The remaining columns follow the order in which labels first appear in the state list. States with the same label contribute to one column. An outer `none` means validation or the linear solve failed.

`firstOutcome_total` proves that each row sums to one. `firstOutcome_terminal` gives the starting label probability one for a terminal state. Use `outcomeLaw_iff` to inspect the bounds, boundary values and one-step equations that `firstOutcome_sound` certifies.
