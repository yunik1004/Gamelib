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
