# Checking finite games

[Module guide](Modules.md) · [Verification guide](Verification.md)

## Commit an event cascade

```lean
import Gamelib.Simulation.Reaction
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
```

Each selector sees the state at the start of its event. Effects run in list order and receive previous effects' updates. Declare exclusive write keys for each handler. Two handlers claiming the same key on the same event abort the cascade. The caller must declare writes accurately. Lean functions do not expose their write sets.

New signals join the back of the queue. The limit counts every delivered event, including the original signals and events without subscribers. Use `Reaction.dispatch` to distinguish a conflict, a rejected effect and an exhausted budget. `System.react` treats all three as disabled transitions. Commit external effects only after success. The completion flag in the example prevents duplicate payment.

## Compare possible and inevitable progress

```lean
import Gamelib.Verification.Generation
open Gamelib

def lobby : Model Bool := ⟨[false,true],fun done => if done then [] else [false,true]⟩
#guard lobby.playable false id
#guard lobby.holds false (.af (.atom id)) == some false
#guard lobby.deadlocks id == []

def waiting : Lasso Bool := ⟨[],false,[]⟩
#guard waiting.follows lobby
#guard !waiting.holds (.eventually (.atom id))
#guard !waiting.weakFair (fun _ => true) id
```

Players can always finish from the lobby. They can also wait forever. `Model.playable` checks AG EF goal, meaning every reachable state has some route to a goal. AF goal requires every path to visit a goal.

Declare distinct states and include all successors. `holds` returns `none` for invalid graphs or undeclared starts. Use `System.model` to supply the state and action lists for an existing system. Include any relevant history in the state. Ensure equal states hash equally.

| CTL operator | Condition |
|---|---|
| `ex`, `ax` | Some or every successor satisfies the formula. |
| `ef`, `af` | Some or every path eventually satisfies it, possibly now. |
| `eg`, `ag` | Some or every path satisfies it at every position. |
| `eu`, `au` | On some or every path, the second formula eventually holds and the first holds until then. |

Temporal evaluation repeats the last state at dead ends. Call `deadlocks` separately to list nonterminal states with no outgoing edges, including unreachable ones. Until checks propagate backward from the goal set. The order of the result has no semantic meaning.

For LTL, supply a finite stem and a nonempty loop. `Lasso.follows` checks the edges, including the return to the loop start. `Lasso.holds` evaluates one infinite trace. `weakFair` requires recurring execution when continuously enabled on the loop. `strongFair` requires recurring execution when enabled anywhere on the loop. Encode execution in state labels. Fairness checks do not filter CTL paths.

Use `Lasso.evaluate` to check a formula at a specific tick. Here the run starts at 0 and repeats 1, 2, 3. At tick 3, the next state is 1. The until condition fails at tick 2 because neither operand holds there.

```lean
import Gamelib.Verification.Replay
open Gamelib

def route : Lasso Nat := ⟨[0],1,[2,3]⟩
def returnToOne : LTL Nat := .untilOp (.atom (· == 3)) (.atom (· == 1))

#guard !route.evaluate returnToOne 2
#guard route.evaluate returnToOne 3
example : returnToOne.Holds route.read 3 :=
  (route.evaluate_iff returnToOne 3).mp (by decide)
```

For each until expression, the evaluator scans backward over the stem and two copies of the loop. A later witness can move back one loop at a time until it fits in that window. `Lasso.evaluate_iff` covers arbitrary ticks, and `Lasso.holds_iff` specializes it to tick zero.

## Prove a bound for unbounded play

```lean
import Gamelib.Verification.Model
open Gamelib

def meter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s up => some ⟨if up then min 2 (s+1) else s-1,[]⟩⟩
def cap : Check Nat := ⟨"limit",fun n => n ≤ 2⟩

example (s : Nat) (h : meter.Reachable s) : s ≤ 2 := by
  have ok := meter.certified [0,1,2] [false,true] cap (by decide)
    (fun a => by cases a <;> decide) h
  exact of_decide_eq_true ok
```

The certificate checks initial membership, closure and the rule on the supplied states. The proof that the action list is exhaustive lets `System.certified` extend the result to arbitrary reachable states.

## Check a strategy profile

```lean
import Gamelib.Simulation.Strategy
open Gamelib

def duel : Contest Bool Bool := ⟨[false,true],[false,true],fun a b =>
  if a == b then (1,-1) else (-1,1)⟩
def coin := Distribution.percent [(true,50),(false,50)]
#guard duel.pureEquilibria.isEmpty
#guard duel.nash coin coin
#guard duel.balanced coin coin 0
```

Give each player a list of choices and an independent distribution. `nash_iff` checks support and rules out strictly profitable unilateral pure deviations. `interior` solves the nondegenerate two-by-two indifference equations. A missing result leaves boundary equilibria and degenerate games open. Use `balanced` only when utilities have a shared scale. Equal expected payoffs alone do not establish strategic fairness.

For private information, give `Bayesian.strategic` a common prior, observation functions and named plans mapping observations to actions. The resulting contest compares ex ante payoffs over those plans. Supply all admissible plans before interpreting the check as exhaustive.

## Compare rewards after a win

A player receives a bonus on three of four winning tickets and on two of six losing tickets. The table also records the player's net coin change. Each row contains the win flag, the bonus flag and the coin change.

```lean
import Gamelib.Core.Probability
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
```

`given` keeps matching rows in their original order and retains their weights. It returns `none` when their total weight is zero. A condition with no possible runs has no conditional mean. To replay ticket 3 from the winning table, use ticket 7 in the original table. `draw?_given` proves that the two lookups agree.

`probability_given` divides the joint probability by the probability of the condition. `expectation_given` applies the same rule to scores, counting excluded runs as zero in the numerator. `bayes` reverses the condition when both events have positive probability. `given_given` proves that two successive filters give exactly the table for their conjunction.

## Combine weighted draws

Compiled `Distribution.expectation` skips score evaluation on entries with zero weight. Those entries remain in the original table. This matters when scoring an outcome requires exploring further draws.

A chest has a 3 in 4 chance of using the common table. The common table awards a key on one of four tickets. The rare table awards a key on two of three tickets.

```lean
import Gamelib.Core.Probability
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
```

Use `bind` when the first result selects the next table. Each table normalizes its own weights. Pooling the raw tickets would give the common and rare tables different influence from the intended 3 to 1 ratio. Use `productWith` for independent draws, such as checking whether two chests both award a key.

`expectation_bind` and `expectation_productWith` give the same rules for rational scores. If you only need a mean, average each branch separately with `expectation` to avoid constructing the combined table.

### Prove a mean stays constant over time

A player holding one token can exchange it for zero or two tokens with equal odds. Both endpoints are final. The average token count stays the same after any fixed number of rounds.

```lean
import Gamelib.Core.Probability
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
```

The proof checks the mean for one transition from each state. Individual runs can lose the token. For a score whose mean changes, `expectation_evolve` expresses the final mean by averaging the score backward through the transitions.

## Find a ticket for a recorded outcome

A chest awards a map on tickets 3, 4 and 6. To exercise the second positive-weight map entry, request rank 2 among the matching tickets.

```lean
import Gamelib.Core.Tickets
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
```

Tickets and ranks start at zero. A rank counts matching tickets, so a row of weight two occupies two ranks. `ticketFor` skips zero weights and scans rows without expanding them. An omitted rank selects the first match. Use the same table and row order for replay.

`ticketFor_iff` proves that the returned ticket matches the event and that exactly the requested number of matches precede it. By `probability_pos_iff_draw`, an event has positive probability exactly when some valid ticket produces it. A generated ticket gives a reproducible test case. It does not tell you which ticket a player originally drew.

## Merge repeated outcomes

Two entries award the same item. Combine their weights before expanding the next draw.

```lean
import Gamelib.Core.Probability
open Gamelib

def prize : Distribution String :=
  ⟨[("key",0),("coin",6),("key",4),("coin",2),("map",0)],by decide⟩

#guard prize.compact.entries == [("key",1),("coin",2)]
#guard prize.compact.probability (· == "coin") == 2/3
example (score : String → Rat) :
    prize.compact.expectation score = prize.expectation score :=
  prize.expectation_compact score
```

`compact` orders outcomes by their first appearance, even if the first entry has weight zero. It drops outcomes with zero total weight and divides all remaining weights by their greatest common divisor. Keep the original table to replay recorded ticket numbers. In this example ticket zero selects a coin in the original table and a key in the smaller table.

`compact_nodup` and `compact_positive` prove that each remaining outcome occurs once with positive weight. `probability_compact`, `expectation_compact` and `variance_compact` prove that event probabilities, expected scores and variances stay the same for any event or rational score.

## Find the first success after repeated misses

A chest drops a key with probability 1/4 on the first attempt. After a miss the next chest has a 1/2 chance. A second miss guarantees a key on the third attempt.

```lean
import Gamelib.Core.FirstHit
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
```

Each table gives the odds conditional on missing every earlier attempt. The first hit stops the run. Use a [Markov chain](#separate-successful-runs-from-abandoned-attempts) when different kinds of misses change the next table or the process can restart.

`FirstHit.draw` returns a distribution of one-based attempt numbers. The final `none` entry counts runs that exhausted the schedule. The empty schedule has only this outcome. Zero-weight entries keep their positions, including attempts after a guaranteed hit. `expectedAttempts` counts the attempts spent on all runs, including those that never succeed.

The three tables above have 4, 2 and 1 tickets. Of the eight possible ticket sequences, two hit on the first attempt, three hit on the second and three hit on the third. `draw_total` proves that the weights sum to the product of the table totals. The calculation uses one entry per attempt plus the final miss. Large schedules can produce large integer weights.

`probabilityBy` uses only the tables up to the inclusive deadline. A deadline of zero gives zero and a deadline beyond the last table uses the full schedule. `probabilityBy_eq` proves agreement with summing the qualifying outcomes of `draw`. By `guarantee_iff`, the guarantee falls on or before a deadline exactly when the probability by then equals one. A missing guarantee means some positive-weight runs can exhaust all attempts.

### Find the earliest attempt for a target probability

A key has a 1/4 chance on the first attempt. The second attempt can only drop a map. The third gives another 1/2 chance at the key. The cumulative probability stays at 1/4 through attempt two, then rises to 5/8.

```lean
import Gamelib.Core.FirstHit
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
```

Use `firstAtLeast` for an inclusive target and `firstAbove` for a strict one. Both compare exact rational thresholds, starting at attempt zero with probability zero. Targets outside the unit interval follow the same comparisons. Negative targets pass immediately and targets above one never pass. The scan updates the total weight and the weight of all misses once per visited table. It stops at the first passing attempt.

`firstAtLeast_spec` and `firstAbove_spec` prove minimality on success. A result of `none` rules out every deadline, including deadlines beyond the schedule. `probabilityBy_mono` proves that allowing more attempts cannot reduce the probability. By `firstAtLeast_one`, a target of one gives exactly the same deadline as `guarantee`.

### Budget for a sequence of attempts

The first chest costs two keys. The second is free after a miss. The third costs five keys and guarantees a map. With two keys the player can try twice. Six keys give the same chance of success because the third chest requires five more keys.

```lean
import Gamelib.Core.FirstHit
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
```

For [multiple resources and refunds](Economy.md#fund-repeated-attempts-with-several-resources), use `FirstHit.StockAttempt`. Here each attempt charges a nonnegative integer cost in one resource before the draw. The player stops at the first success, the first unaffordable attempt or the end of the list. A missed draw adds no resources. A free attempt can follow a zero balance. The player cannot skip an unaffordable step to reach a later free one.

`minimumBudget` returns the smallest starting balance that reaches the target probability. A result of `none` rules out every budget. `minimumBudget_iff` proves that a balance covers this minimum exactly when `probabilityWithin` reaches the target.

`spending` gives the joint distribution of the first successful attempt and actual cost. An outcome of `(none,2)` means that the player spent two keys without finding a map. With seven keys available, only the 3/8 of runs that miss twice pay for the third chest. The expected cost is 2 + 5 × 3/8 = 31/8 keys. `spending_bound` proves that no entry exceeds the budget. `spending_probability` proves that the success probability agrees with `probabilityWithin`.

### Budget for several rewards after odds reset

A player needs two map fragments. Each chest costs two keys and has a one-half chance of giving a fragment. After a miss, three more keys guarantee the fragment. Each success resets the schedule.

```lean
import Gamelib.Core.CompletionCost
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
```

Two immediate hits cost four keys. One miss costs seven keys in total, regardless of which chest misses. Missing once on each fragment costs ten keys. In `oneChance`, the second fragment has no retry, so extra keys cannot raise the completion probability above one half.

Pass one schedule per required success. Use `List.replicate n fragment` for identical resets. Each stage starts independently of the previous outcomes. Within a stage, each attempt's table applies after all previous attempts missed. For different hit rules, combine individual `FirstHit.hitCost` distributions with `Distribution.plusCost`.

A `some n` outcome records the total cost to finish. A `none` outcome retains the probability that a stage runs out of attempts. Use [spending](#budget-for-a-sequence-of-attempts) to measure what a player pays on failed attempts within one stage. An empty list of stages finishes for free. An empty required stage makes completion impossible.

`chanceWithin_plusCost` proves that a first stage costing `n` leaves the remaining stages a budget of `budget - n`. Failed and unaffordable outcomes contribute zero. The calculation merges equal total costs after each stage. The number of distinct costs can still grow rapidly if stages have different prices.

`minimumCost_spec` proves that the returned budget is the least one meeting the target. A nonpositive target needs zero keys. A result of `none` rules out every budget. `completionCosts_single` proves agreement with `FirstHit.probabilityWithin` for a single stage.

### Change the next attempt after a draw

An expedition needs a map. The first search costs two keys and finds either a clue or a locked box. A clue leads to the map for one more key. Opening the box costs three keys. Half the boxes contain the map. The others contain a voucher for a free final search.

```lean
import Gamelib.Simulation.AttemptPlan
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
```

With four keys, half the players follow the clue and spend three. The rest spend two and cannot afford the box. The mean spend is 5/2 keys. Five keys guarantee the map in three attempts. The voucher still consumes an attempt, so two attempts leave a one-quarter chance of failure even with unlimited keys.

Use `AttemptPlan` when the next price or distribution depends on the current state. Include any relevant history in that state, such as the number of consecutive misses. Each transition charges a nonnegative price before the draw. Use [a policy](#choose-a-draw-using-the-remaining-budget) when the next choice depends on available funds. For [independent resets](#budget-for-several-rewards-after-odds-reset), a list of schedules suffices.

`outcomes` records the final state, actual spending and number of attempts. Call `stopReason` with the same budget and limit. It checks success first, then the attempt limit, then whether another attempt exists and whether it is affordable. `.insufficient` reports the next price. `none` means play can continue. `outcomes_spec` proves every final record has a stop reason and stays within both bounds.

`completionCosts` computes one table for a fixed attempt limit. `completionCosts_probability` proves that `chanceWithin` gives the same success probability as running `outcomes` with that budget. Equal records merge after each transition. The state space can still grow quickly when recorded histories differ.

### Choose a draw using the remaining budget

A player searches for a map twice. A search costs one key and succeeds half the time. On the last attempt, the player buys a guaranteed map if exactly two keys remain. With more keys, the player saves them for the next expedition and tries the cheaper search again.

```lean
import Gamelib.Simulation.AttemptPlan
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
```

After a miss with three starting keys, two remain and the player buys the map. With four starting keys, three remain and the player risks another miss. A larger budget can lower this policy’s success probability.

`choose` receives the current state, unspent funds and attempts remaining, including the current one. Return `none` to stop with `.exhausted`. An unaffordable choice stops immediately with `.insufficient`. A free draw uses one attempt. `outcomes_spec` proves that every returned record respects both limits and has a stop reason. `successChance_step` relates the success probability to the weighted chances after paying for the selected draw.

`minimumBudget start limit cap target` checks budgets from zero through the inclusive cap. `minimumBudget_spec` proves that a returned budget is the smallest passing one. A result of `none` excludes budgets only through the cap. To compare all available choices, [optimize a menu of draws](#choose-the-best-draw-after-each-result).

Use `AttemptPlan.toPolicy` for a [state-only plan](#change-the-next-attempt-after-a-draw). It preserves the full outcome distribution. For repeated budget queries on such a plan, compute its completion table once and use `Distribution.minimumCost`.

### Choose the best draw after each result

A map costs four keys. Searching costs one key and finds the map half the time. A miss gives the player a clue that reduces the purchase price to one key. With two attempts, the player can guarantee a map for at most two keys.

```lean
import Gamelib.Simulation.AttemptMenu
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
```

`best state budget attempts` returns the next action and the maximum success probability. `policy` makes a fresh decision after each draw. It stops at the goal, when the attempt limit runs out or when every affordable option has zero success probability. On a positive tie, the first listed action wins. The objective is success probability alone. Reordering tied choices can change expected spending.

`best_choice` proves that each selected action is available and affordable. `policy_successChance` proves that running the policy achieves the reported probability. `best_optimal` bounds every [policy](#choose-a-draw-using-the-remaining-budget) with the same goal that stops or uses a listed draw at each decision.

`minimumBudget start limit cap target` searches budgets from zero through the inclusive cap. Extra funds preserve every affordable choice, so `best_mono` allows binary search. `minimumBudget_spec` proves that no allowed policy can achieve the target with less money. If the search returns `none`, no allowed policy meets the target within the cap.

The direct search evaluates each affordable action and its successor branches recursively. It needs no list of states. Use [cached decisions](#reuse-decisions-across-repeated-draws) when different paths reach the same situation.

### Find budgets that improve success

Read each pair from `budgetCurve start limit cap` as a budget and its maximum success probability. In the map example above, with one attempt the second and third keys buy no improvement. The fourth key guarantees success. With two attempts the guarantee starts at two keys. The last probability holds through the inclusive cap.

`budgetCurve_spec` proves the list starts at zero and contains every strict increase in budget order. `budgetCurve_minimum` proves each budget is the least that attains its probability. Changes in the chosen action or expected spending alone do not add rows.

The search compares endpoint probabilities and skips intervals where they agree. Each tested budget uses a fresh decision cache. If every key improves success, the search visits every budget. For one target, use `minimumBudgetCached`.

For other functions on natural numbers, `Threshold.changePoints` uses the same search. Its guarantee requires equal endpoints to imply a constant value throughout the interval. A reward that rises and later returns to its initial value can hide changes from this search.

### Find the fewest attempts at a fixed budget

Each free draw succeeds half the time. The chance of missing all four draws is 1/16. Four attempts therefore suffice for a 15/16 target. Three attempts give only 7/8.

```lean
import Gamelib.Simulation.AttemptMenu
open Gamelib

def freeDraw : AttemptMenu Bool Unit where
  goal := id
  actions _ := [()]
  draw _ _ := ⟨0,⟨[(true,1),(false,1)],by decide⟩⟩

#guard freeDraw.minimumAttempts false 0 3 (15/16) == none
#guard freeDraw.minimumAttempts false 0 (10^12) (15/16) == some 4
#guard freeDraw.resourceFrontier false (10^12) 10 (15/16) == [(4,0)]
```

`minimumAttempts start budget cap target` uses `Threshold.findGrowing?` to try zero, one, two, four and so on up to the inclusive cap. Once a probe succeeds, binary search finds the first passing limit. Each probe uses cached decisions. `minimumAttempts_spec` proves the policy reaches the target at the returned limit and no allowed policy reaches it sooner. A result of `none` rules out every limit through the cap.

### Trade attempts for budget

Use `resourceFrontier start maxAttempts maxBudget target` to find every minimal pair of **(attempt limit, budget)** that reaches a probability target. Both caps are inclusive. The map example gives two ways to guarantee success.

| Attempts | Keys | Plan |
|---|---|---|
| 1 | 4 | Buy the map immediately. |
| 2 | 2 | Search once and buy the map after a miss. |

With one key, the list is empty. With a target of zero, the only row is `(0,0)`. A free draw can reduce the budget to zero while still consuming an attempt. To inspect the policy for a row `(n,b)`, run `solve start b n` or `solveEfficient start b n`. The budget caps spending on any path. Mean spending can be lower.

`resourceFrontier_spec` proves that the list is ordered by increasing attempts and contains exactly the feasible pairs where reducing either resource without increasing the other makes the target unreachable. `resourceFrontier_covers` proves every feasible allocation within the caps has a listed alternative that uses no more of either resource.

When a positive target requires a draw, the cheapest opening sets a lower bound on the budget. The search probes increasing attempt limits at that price. Once the target is reachable, extra attempts cannot lower the budget further. If the cheapest opening exceeds the cap, the result is empty.

For example, a player can pay nine keys to finish immediately or three keys for a draw with free retries. Each draw succeeds half the time. Four draws suffice for a 15/16 chance, so even a trillion-attempt cap only yields two choices.

```lean
import Gamelib.Simulation.AttemptMenu
open Gamelib

def entry : AttemptMenu Nat Bool where
  goal := (· == 2)
  actions s := if s == 0 then [true,false] else [false]
  draw s fast := if fast then ⟨9,.certain 2⟩
    else ⟨if s == 0 then 3 else 0,⟨[(2,1),(1,1)],by decide⟩⟩

#guard entry.resourceFrontier 0 (10^12) 10 (15/16) == [(1,9),(4,3)]
#guard entry.resourceFrontier 0 3 10 (15/16) == [(1,9)]
#guard entry.resourceFrontier 0 4 2 (15/16) == []
```

If the cheapest opening budget never reaches the target, the search can still reach the full attempt cap. Each probability query builds its own decision cache.

For other tests that stay true when either coordinate increases, use `Threshold.minimalPairs test maxX maxY`. It searches the second coordinate by binary search and skips stretches where the minimum stays constant. `Threshold.minimalPairsFrom test minY maxX maxY` restricts the second coordinate to the inclusive interval from `minY` to `maxY`. Its results are minimal within that interval.

### Compare first draws and their costs

Buying a map guarantees success for four keys. Searching costs one key. On a miss, a clue reduces the purchase price to one key. Compare the choices with one attempt left and again with two.

```lean
import Gamelib.Simulation.AttemptMenu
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
```

Each `.available` row lists the action, upfront price, probability of success and probability lost relative to the best first draw. The chance assumes optimal choices after the first draw. With one attempt, searching costs 50 percentage points of success probability. With two attempts, both choices guarantee success, but searching first saves 5/2 keys on average.

`actionValues` keeps menu order and uses one cache across the choices. An unaffordable draw gets an `.unavailable` row with its price. An affordable draw can have zero chance of success. If every chance is zero, every loss is zero and `best` recommends stopping. The list is empty at the goal or with no attempts left.

`startWith?` returns a policy for the requested opening draw. Use the same initial state, budget and attempt limit when running it. It returns `none` for an unlisted or unaffordable action or when the run has ended. `available_spec` proves that the policy attains the reported chance, that no allowed policy starting with that draw can do better, and that the loss is nonnegative.

### Minimize spending at maximum success

Use `efficient` when the order of equally successful actions should depend on their expected total cost. In this menu, buying comes first. With one attempt, buying is the only guaranteed win. With two attempts, searching guarantees success too. Half the runs finish after spending one key. The other half need one more key to buy the map.

```lean
import Gamelib.Simulation.AttemptEfficiency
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
```

The score pairs success probability with mean spending across **all** runs. With one key and one attempt, even a failed search costs one key. If both scores tie, stopping takes priority, then menu order.

`efficient_spec` proves that running `efficientPolicy` yields both reported means. `efficient_chance` proves that its success probability matches `best`. By `efficient_optimal`, no allowed policy with that probability spends less on average. For repeated states, use `solveEfficient` to cache both means.

### Reuse decisions across repeated draws

Two actions cost one key each. One has a one-half chance of success and the other a one-quarter chance. Both return the player to the same state on a miss. After any miss, both branches need the same decision for the remaining keys and attempts.

```lean
import Gamelib.Simulation.AttemptEfficiency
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
```

`solve` stores one decision per state, remaining balance and remaining attempt count. The example stores the initial decision and two entries for each draw, one for success and one for a miss. The cache includes terminal states and zero attempts. It skips unaffordable actions and zero-weight outcomes.

Use `result.first` for the initial action and probability. Use `result.policy` to compute the spending distribution or to make subsequent choices. When queried outside the prepared branches, it falls back to the direct search. `solve_spec` proves equality with both `best` and `policy`, including ties.

`solveEfficient` uses the same cache algorithm and breaks success ties by mean spending. In this example each draw costs one key. The chance of paying for the next draw halves after each attempt, so the expected cost is the sum of 1, 1/2, …, 1/2²⁵⁵. This equals twice the chance of winning within 256 draws. `solveEfficient_spec` proves that the initial decision and the entire policy match `efficient` and `efficientPolicy`.

The cache requires `Hashable` and `DecidableEq` for the state. It saves work when branches meet again. If every path leads to a distinct state or balance, the table can grow as fast as the decision tree. `minimumBudgetCached` starts a new table at each budget it tests. `minimumBudgetCached_eq` proves that it returns the same minimum as `minimumBudget`.

To cache a custom decision rule, define an `AttemptMenu.Recurrence`. Supply a direct function, a step that reads values with one fewer attempt, and a proof that the step agrees with the direct function away from the goal. `Recurrence.prepare` returns a lookup function and the entry count. It prepares all affordable positive-weight branches. `Recurrence.prepare_eq` proves that the lookup agrees with the direct function on every query.

## Draw cards without replacement

A four-card deck contains two keys and two maps. Draw two cards. Of the six pairs of positions, four contain one key and one contains both keys. The chance of finding at least one key is 5/6.

```lean
import Gamelib.Core.Deck
open Gamelib

def deck := ["key","map","key","map"]
def opening := Deck.draw (· == "key") deck 2

#guard Deck.probabilityAt (· == "key") deck 2 1 == some (2/3)
#guard Deck.probabilityAt (· == "key") deck 2 3 == some 0
#guard opening.map (·.entries) == some [(0,1),(1,4),(2,1)]
#guard opening.map (·.probability (· ≥ 1)) == some (5/6)
#guard opening.map (·.expectation (fun n => n)) == some 1
#guard (Deck.draw (· == "key") deck 5).isNone
```

Use `Deck.draw` for a uniformly chosen set of positions. Each position can appear once. Equal values in different positions count separately. The result is a `Distribution Nat` of match counts. Drawing zero cards yields zero matches with probability one. An overdraw returns `none`. The distribution counts matches without tracking draw order or returning the remaining cards.

`Deck.weights` keeps an entry for each count from zero through the hand size, including impossible counts with weight zero. For a valid hand of size H from N cards, let K = min(H, N − H). Compiled code uses O(N + H + 1) integer operations and O(K+1) working counters, plus the H+1 output entries. The cost of each multiplication and division grows with the size of the integers.

Use `Deck.probabilityAt test deck H k` for the probability of exactly k matches. It returns `some 0` for an impossible count and `none` for an overdraw. It skips building the distribution. `Deck.probabilityAt_eq` proves agreement with `Deck.draw` for every input.

Use `Deck.ways` for the number of hands with k matches. If M positions match and 0 ≤ k ≤ H, `Deck.ways_eq_binomial` gives the weight as C(M, k) × C(N − M, H − k), where C is `Deck.binomial`. For hands larger than half the deck, `Deck.weights` counts the positions left behind. By `Deck.complement_ways`, a hand with k matches leaves M − k matches when k ≤ M.

Use `Deck.hands` only for small examples. It enumerates hands in the original card order. `Deck.weights_sum` proves that the weights sum to the number of hands. `Deck.probability_eq` proves that a predicate on the match count gives the same probability as counting all qualifying hands and dividing by the total.

### Replay an ordered draw

Record a zero-based position in the remaining deck for each draw. Attach original positions with `zipIdx` when copies have the same value. Here the first ticket selects the second key. The next ticket selects the map, now at position one.

```lean
import Gamelib.Core.Deck
open Gamelib

def deck := ["key","map","key","coin"]
def log := [2,1]

#guard Deck.deal deck.zipIdx log ==
  some ⟨[("key",2),("map",1)],[("key",0),("coin",3)]⟩
#guard Deck.ticketsFor (List.range deck.length) [2,1] == some log
#guard Deck.ticketsFor deck ["key","map"] == some [0,0]
#guard Deck.deal deck [2,3] == none
#guard Deck.firstInvalid deck.length [2,3] == some (1,3)
```

`Deck.deal` consumes supplied tickets. For random draws, supply a uniform ticket from zero through the current deck length minus one on each step. A bad ticket rejects the whole log. `firstInvalid` returns the first failing draw index and its ticket, both zero-based.

`Deck.deal_spec` proves that drawn and remaining cards together form a permutation of the original deck and that the remaining cards keep their relative order. `Deck.deal_append` lets you resume a replay from the remaining deck. Carry the existing position tags across turns.

`Deck.ticketsFor` converts a requested draw order to tickets. For repeated values it takes the first available copy. A request for a missing or exhausted card returns `none`. Use original position IDs to recover the exact tickets, as proved by `Deck.recover_tickets`.

## Estimate progression and audit generated content

```lean
import Gamelib.Verification.Markov
import Gamelib.Verification.Generation
open Gamelib

def retry : Chain Bool := ⟨[false,true],fun done =>
  if done then .certain true else .percent [(true,25),(false,75)]⟩
#guard retry.hitting id == some [(false,⟨1,some 4⟩),(true,⟨1,some 0⟩)]
#guard retry.stationary == some [(false,0),(true,1)]

def maps := Distribution.percent [(0,20),(1,20),(2,20),(3,40)]
def valid : Check Nat := ⟨"nonempty",fun n => n > 0⟩
#guard maps.audit [valid] (· % 2) == ⟨[(0,["nonempty"])],4/5,2,3/8⟩
```

Use `Chain.hitting` for a fixed transition law. It identifies states with no route to the target, then solves rational linear equations for the remaining states. An outer `none` indicates an invalid model or failed solve. Inside a result, `expectedSteps = none` means the unconditional expected time is infinite because the hit probability is below one. The initial target takes zero steps. Only positive weights contribute edges.

`Chain.stationary` returns a unique stationary law when the normalized balance equations have a unique solution. A periodic chain can alternate forever. A chain with several absorbing classes can have many stationary laws. Use `Chain.invariantLaw` to check a proposed law. The dense solver uses quadratic storage and cubic arithmetic operations. Rational numerators and denominators can grow.

For generated content, feed the checks a finite weighted table. `Distribution.audit` lists failing positive-weight entries, passing probability, distinct passing signatures and the probability that two independent passing draws have different signatures. With no passing draws, diversity is zero and `passing` returns `none`. Use a check built from `Model.playable` to reject softlocks. The result covers only the supplied distribution.

## Replay a progress failure

```lean
import Gamelib.Verification.Witness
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
```

Use `shortest` to find a path to a predicate. The path omits the start and includes the endpoint. Ties follow successor order. Use `follow` to replay the steps.

A softlock witness gives a shortest path into a closed region without goals. Its region can include states outside the path. `Model.softlock_sound` proves that some reachable state has no path to a goal. An avoidance witness gives one infinite run that skips the goal, even if the player could choose an exit. `Model.avoiding_never` covers every position in that run. These searches return `none` for invalid inputs as well as absent witnesses. Check `indexedValid` and start membership first. `indexedValid_eq` proves agreement with `valid`.

## Search for an LTL violation

```lean
import Gamelib.Verification.LinearTime
open Gamelib

def queue : Model Bool := ⟨[false,true],fun done => if done then [] else [false,true]⟩
def eventuallyServed : LTL Bool := .eventually (.atom id)
def fair : LTL Bool := .weakFair (· == false) id

#guard match queue.countertrace false eventuallyServed with
  | .ok (some l) => l.loop == [false]
  | _ => false
#guard match queue.countertrace false (.implies fair eventuallyServed) with
  | .ok none => true
  | _ => false

example (run : Nat → Bool) (hr : queue.Run false run)
    (checked : queue.countertrace false (.implies fair eventuallyServed) = .ok none) :
    (fair.implies eventuallyServed).Holds run 0 :=
  queue.countertrace_complete checked run hr
```

Without a fairness assumption, waiting forever violates the requirement. To search only fair runs, use an implication whose premise describes fairness. Weak fairness covers continuous enablement. Strong fairness covers repeated enablement. Record the relevant action in the state when a state alone cannot show whether it occurred.

| Result | Interpretation |
|---|---|
| `.ok (some l)` | `Model.countertrace_run` proves that `l.read` is a legal infinite run from the start and that `p.Holds l.read 0` is false. |
| `.ok none` | `Model.countertrace_complete` proves `p.Holds run 0` for every `Model.Run` from the start, including runs that never repeat a fixed loop. |
| `.error .unknownStart` or `.error .invalidModel` | Fix the state list or transition table. |
| `.error (.budget n)` | The product requires a budget of at least `n`. |
| `.error .invalidWitness` | The internal search or replay check failed. Treat the result as inconclusive. |

For any successful result, `Model.countertrace_iff` relates the absence of a witness to validity on all runs. On a single trace, `Lasso.weakFair_iff_holds` and `Lasso.strongFair_iff_holds` connect the loop checks to the corresponding LTL formulas at any tick.

The algorithm assigns one truth bit to each occurrence of next or until after expanding operators. It computes predecessor bits from successor bits, then searches reachable strongly connected components for a cycle that can revisit every acceptance set. Each until obligation must either become false or reach its right operand.

Before returning `.ok none`, the checker verifies a rank for each reachable product node. Ranks cannot increase along edges. At a fixed rank, every edge must skip the same acceptance set. An infinite counterexample would eventually stay at one rank and still visit all acceptance sets, which contradicts that check. The theorem assumes a successful result. It does not rule out errors.

With `k` bits, the product contains `2^k` copies of each state and edge, including stuttering edges. The default budget of 100,000 counts product states plus edges. It does not bound elapsed time. Use CTL for branching properties that it can express directly.

## Find mixtures beyond two choices

```lean
import Gamelib.Simulation.Equilibrium
open Gamelib

def cycleGame : Contest Nat Nat := ⟨[0,1,2],[0,1,2],fun a b =>
  if a == b then (0,0) else if (a+1)%3 == b then (1,-1) else (-1,1)⟩
#guard cycleGame.equilibria.any fun (x,y) =>
  cycleGame.balancedNash x y 0 && x.probability (· == 0) == 1/3
```

`equilibria` enumerates best-response vertices for each player independently. It accepts unequal support sizes and includes pure equilibria. The search grows exponentially with the number of actions. A degenerate game can have infinitely many equilibria between vertices. Use `nash` to check a particular mixture. `equilibria_sound` guarantees that each returned pair passes that check. `balancedNash` also checks the expected payoff gap.

The equilibrium and Markov solvers use `Linear.solve`. For an input with n rows, the first n columns contain the coefficient matrix and each remaining column supplies a right-hand side. The output has one row per variable and one column per right-hand side. The solver checks the result against the original equations using exact rationals. It returns `none` for singular systems or invalid dimensions and accepts the empty system.

## Separate successful runs from abandoned attempts

```lean
import Gamelib.Verification.Markov
open Gamelib

def attempt : Chain Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => .percent [(1,50),(3,50)]
  | 1 => .certain 2
  | _ => .certain s⟩
def won (s : Nat) := s == 2
#guard attempt.byStep 0 won 3 == some #[0,0,1/2,1/2]
#guard ((attempt.passage won).bind (·.lookup 0)) == some ⟨1/2,3/2,some 2⟩
#guard ((attempt.hitting won).bind (·.lookup 0)) == some ⟨1/2,none⟩
```

Half the attempts enter a permanent failure state after one step. The rest succeed after two. The mean time to a decision is 1.5 steps. Successful runs take two steps. The unconditional time to success has infinite expectation.

`byStep` includes step zero and records cumulative first hits even if the process leaves the goal later. `passage` stops the decision clock at the first goal or first state with no route to a goal. Its `onSuccess` field is absent when the success probability is zero.

Use `Chain.byStep_get` to rewrite entry `i` of a successful result as `Chain.within goal i start`. The recurrence returns 1 at a goal, 0 at any other state with no steps left, and the expected value for one fewer step otherwise. `byStep_iff` also proves that the array contains exactly the entries from zero through the deadline. Use `byStep` for computation. Evaluating `within` directly can expand the full tree of paths.

## Which outcome comes first?

A match starts at state 0. A win ends play at 1. A loss at 2 allows a restart. State 3 loops forever without a result.

```lean
import Gamelib.Verification.Markov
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
```

The first match has a 30% chance of a win. With restarts the chance of ever winning rises to 3/7. Use `absorb` to freeze the first terminal state before asking for a deadline or a conditional time.

Choose any label type with decidable equality. In the input, `none` means play continues at that state. In each output row, the `none` column measures the probability of never reaching any label. The remaining columns follow the order in which labels first appear in the state list. States with the same label contribute to one column. An outer `none` means validation or the linear solve failed.

`firstOutcome_total` proves that each row sums to one. `firstOutcome_terminal` gives the starting label probability one for a terminal state. Use `outcomeLaw_iff` to inspect the bounds, boundary values and one-step equations that `firstOutcome_sound` certifies.
