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
