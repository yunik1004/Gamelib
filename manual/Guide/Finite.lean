import VersoManual
import Gamelib.Core.CompletionCost
import Gamelib.Core.Deck
import Gamelib.Core.FirstHit
import Gamelib.Core.Lineup
import Gamelib.Core.Probability
import Gamelib.Core.Probability.RatesIndexed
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
import Gamelib.Simulation.Prediction
import Gamelib.Simulation.Prediction.Stream
import Gamelib.Simulation.Prediction.Buffer
import Gamelib.Simulation.Reaction
import Gamelib.Simulation.Strategy
import Gamelib.Verification.AttemptPatch
import Gamelib.Verification.Generation
import Gamelib.Verification.LinearTime
import Gamelib.Verification.Markov
import Gamelib.Verification.Model
import Gamelib.Verification.Model.Softlock
import Gamelib.Verification.Model.SoftlockInputs
import Gamelib.Verification.Replay
import Gamelib.Verification.Save.Chain
import Gamelib.Verification.Witness.Search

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

# Correct a predicted multiplayer input
%%%
tag := "finite-correct-prediction"
%%%

The client predicts three hits. The server confirms the first hit, then reports that
the opponent blocked the second. Blocking resets the combo, so the third hit should
show a combo of one.

Import `Gamelib.Simulation.Prediction`.

```lean
namespace FiniteExamples.RemoteGuard
open Gamelib

structure Input where
  attack : Bool
  guardHeld : Bool

inductive Signal where
  | hit (combo : Nat)
  | blocked
  deriving DecidableEq

def duel : Gamelib.System Nat Input Signal where
  initial := 0
  step combo input :=
    if !input.attack then some ⟨combo,[]⟩
    else if input.guardHeld then some ⟨0,[.blocked]⟩
    else some ⟨combo+1,[.hit (combo+1)]⟩

def strike : Input := ⟨true,false⟩
def blocked : Input := ⟨true,true⟩
def client := duel.predict [strike] [strike,strike]
def server := client.bind fun p => p.correct 1 blocked

#guard client.toOption.any fun p =>
  p.output.state == 3 && p.output.signals == [.hit 1,.hit 2,.hit 3]
#guard server.toOption.any fun p =>
  p.output.state == 1 && p.output.signals == [.hit 1,.blocked,.hit 1] &&
    p.forecast.signals == [.blocked,.hit 1]

def packet := client.bind fun p => p.correctMany [(2,blocked),(1,blocked),(2,strike)]
#guard packet.toOption.any fun p =>
  p.output.state == 1 && p.output.signals == [.hit 1,.blocked,.hit 1]
end FiniteExamples.RemoteGuard
```

{name Gamelib.System.predict}`System.predict` records a checkpoint after the confirmed inputs.
Each input combines both players' commands for one tick. Tick numbers start at zero,
so tick 1 is the first provisional input. If you already have a checkpoint, pass its
input array, state and signals with a replay proof to
{name Gamelib.System.predictFrom}`System.predictFrom`.

{name Gamelib.System.Prediction.correct}`Prediction.correct` replaces one tick and replays
the provisional segment from the checkpoint. It keeps the confirmed boundary fixed.
Apply further corrections to the returned prediction, even if packets arrive out of order.
The caller decides which packets are authoritative.

{name Gamelib.System.Prediction.correct_replay}`Prediction.correct_replay` proves that
the corrected state and ordered signals equal a full replay of the revised inputs.
Replace the speculative event log with `forecast.signals`. Appending it to the old
log would keep the two stale hits. Delay irreversible effects such as awarding
currency until confirmation.

A correction to the confirmed prefix returns `.confirmed`. A tick past the final input
returns `.outOfRange`. If the new input or a later command becomes illegal, the result
is `.rejected` with the first rejected tick and its input. No partial prediction is returned.

Use {name Gamelib.System.Prediction.correctMany}`Prediction.correctMany` when a packet changes
several ticks together. It checks tick bounds in packet order before running the simulation.
The last update to tick 2 wins, so the packet above keeps the third strike.
The client replays the revised provisional inputs once. This also lets a packet replace
a combo and its finisher together when changing the combo alone would disable the finisher.

# Release events as the server confirms inputs
%%%
tag := "finite-confirm-prediction"
%%%

A client predicts a pickup worth five gems. The server corrects it to two.
The client updates its preview immediately and credits the wallet only when the server
confirms that tick. A repeated acknowledgement should credit nothing.

Import `Gamelib.Simulation.Prediction.Stream`.

```lean
namespace FiniteExamples.ConfirmPickup
open Gamelib

def gems : Gamelib.System Nat Nat Nat where
  initial := 0
  step total amount :=
    if amount > 5 then none
    else some ⟨total + amount, if amount == 0 then [] else [amount]⟩

def packets : Bool :=
  let result := do
    let client ← gems.predict [1] [5,0]
    let revised ← client.correct 1 2
    let live ← revised.extend [3]
    let (pending,first) ← live.confirmBefore 3
    let (same,duplicate) ← pending.confirmBefore 3
    let (done,last) ← same.confirmBefore 4
    return pending.checkpoint.state == 3 && pending.forecast.state == 6 &&
      first == [2] && duplicate == [] && last == [3] &&
      done.checkpoint.signals == [1,2,3] && done.provisional.isEmpty
  result.toOption == some true

#guard packets

private def pickupRejected : Bool :=
  match (gems.predict [1] [5,0]).bind (·.extend [3,6]) with
    | .error (.rejected 4 6) => true
    | _ => false

#guard pickupRejected
end FiniteExamples.ConfirmPickup
```

{name Gamelib.System.Prediction.extend}`Prediction.extend` runs the new inputs from the forecast.
A rejected input reports its absolute tick. The caller keeps the previous prediction.

{name Gamelib.System.Prediction.confirmBefore}`Prediction.confirmBefore` takes an exclusive
boundary. At boundary 3, tick 0 was already confirmed and tick 2 is silent. Only tick 1
contributes to the returned events. Keep the returned prediction for the next packet.
Moving the boundary backward gives `.confirmed`. Advancing past the input log gives
`.outOfRange`. Confirmation checks the local replay. The caller authenticates the server message.

{name Gamelib.System.Prediction.confirmBefore_trans}`confirmBefore_trans` proves that two
successful confirmations produce the same prediction and ordered events as one at the later
boundary. {name Gamelib.System.Prediction.extend_confirmBefore}`extend_confirmBefore` lets
you append accepted future inputs before confirming an existing prefix.

Extension appends to the provisional input list. When the boundary covers every pending
tick, both prediction types reuse the forecast state and signals without running the inputs
again. A partial confirmation runs only the newly confirmed inputs. Extension and
confirmation reuse the existing signal list when those inputs emit nothing.
Appending signals can copy the prior list, so batch updates when the log is long.

# Choose how much prediction history to keep
%%%
tag := "finite-pending-prediction"
%%%

A player reconnects at tick 500 with three charges. The client predicts two shots,
then learns that the first shot never happened. The server confirms tick 500 before
the client appends another shot.

Import `Gamelib.Simulation.Prediction.Buffer`.

```lean
namespace FiniteExamples.PendingShots
open Gamelib Gamelib.System.Prediction

def charges : Gamelib.System Nat Bool Nat where
  initial := 5
  step n fire :=
    if !fire then some ⟨n,[]⟩
    else if n == 0 then none
    else some ⟨n-1,[n-1]⟩

def reconnect : Bool :=
  let result := do
    let joined ← Live.start charges 500 3 [true,true]
    let revised ← joined.correct 500 false
    let (pending,quiet) ← revised.confirmBefore 501
    let longer ← pending.extend [true]
    let (done,released) ← longer.confirmBefore 503
    return quiet.isEmpty && pending.first == 501 && pending.base == 3 &&
      pending.provisional == [true] && released == [2,1] &&
      done.base == 1 && done.provisional.isEmpty && done.forecast.signals.isEmpty
  result.toOption == some true

#guard reconnect

private def shotRejected : Bool :=
  match (Live.start charges 500 1 [true]).bind (·.extend [false,true]) with
    | .error (.rejected 502 true) => true
    | _ => false

#guard shotRejected
end FiniteExamples.PendingShots
```

Use {name Gamelib.System.Prediction.Live.start}`Live.start` when the caller supplies a trusted
state and the first pending tick. Lean checks the forecast from that state. The discarded
history cannot establish the origin of the supplied state. With an existing prediction,
{name Gamelib.System.Prediction.compact}`Prediction.compact` keeps its checkpoint state,
absolute boundary, pending inputs and forecast. Save any confirmed history you need first.

{name Gamelib.System.Prediction.Live.confirmBefore}`Live.confirmBefore` returns newly
confirmed signals and a replacement window. Keep that window for the next update.
Tick numbers remain absolute. Confirming the same boundary twice releases nothing
the second time. The current window retains no separate list of earlier inputs or signals.
A caller that keeps old windows, or a state that itself records history, can retain those data.

{name Gamelib.System.Prediction.compact_correctMany}`compact_correctMany`,
{name Gamelib.System.Prediction.compact_extend}`compact_extend` and
{name Gamelib.System.Prediction.compact_confirmBefore}`compact_confirmBefore` prove that
the operations agree with keeping a full prediction and discarding its history afterward.
Corrections still replay pending inputs.

To save a replay, start with a full prediction and call
{name Gamelib.System.Prediction.journal}`Prediction.journal`. This time the player
starts with five charges and fires at tick 0. The server cancels the shot at tick 1.
The client keeps that silent tick in the replay. Each confirmed shot reports the
remaining charges. The two new confirmations report three charges and then two.

Continue in the same file.

```lean
namespace FiniteExamples.PendingShots
open Gamelib

def saveReplay : Bool :=
  let result := do
    let initial ← charges.predict [true] [true,true]
    let revised ← initial.journal.correctMany [(1,false)]
    let (pending,first) ← revised.confirmBefore 3
    let longer ← pending.extend [true,false]
    let (done,last) ← longer.confirmBefore 5
    let replay := done.toPrediction
    return first == [3] && last == [2] && done.live.first == 5 &&
      replay.confirmed == #[true,false,true,true,false] &&
      replay.checkpoint.signals == [4,3,2]
  result.toOption == some true

#guard saveReplay
end FiniteExamples.PendingShots
```

Use {name Gamelib.System.Prediction.Journal.live}`Journal.live` for the pending window.
The journal stores confirmed inputs and signals in reverse order. Call
{name Gamelib.System.Prediction.Journal.toPrediction}`Journal.toPrediction` once at
export to restore chronological order. If many ticks remain unconfirmed, batch new
inputs in one {name Gamelib.System.Prediction.Journal.extend}`Journal.extend` call.
Appending one tick at a time can copy the growing pending lists on each call.

When inputs arrive one tick at a time, open a buffer with
{name Gamelib.System.Prediction.Live.buffer}`Live.buffer`. This counts the pending
inputs once to locate the next tick. The player has one pending shot, waits a tick
and fires again. The client can read the remaining charges and the next tick
before confirming the shots.

Continue in the same file.

```lean
namespace FiniteExamples.PendingShots
open Gamelib

def bufferShots : Bool :=
  let result := do
    let initial ← charges.predict [true] [true]
    let log := initial.journal
    let quiet ← log.live.buffer.extend [false]
    let shot ← quiet.extend [true]
    let (done,released) ← (log.withBuffer shot).confirmBefore shot.nextTick
    return quiet.state == 3 && shot.state == 2 && shot.nextTick == 4 &&
      released == [3,2] && done.live.provisional.isEmpty
  result.toOption == some true

#guard bufferShots
end FiniteExamples.PendingShots
```

{name Gamelib.System.Prediction.Buffer.extend}`Buffer.extend` processes only new
inputs and signals. Keep the buffer between ticks. When you need the pending log,
call {name Gamelib.System.Prediction.Buffer.toLive}`Buffer.toLive`. To keep
confirmed history, use {name Gamelib.System.Prediction.withBuffer}`Prediction.withBuffer`
or {name Gamelib.System.Prediction.Journal.withBuffer}`Journal.withBuffer` on the
original prediction or journal. Converting a nonempty buffer takes time proportional
to the pending inputs and signals, without replaying the game.

# Compare possible and inevitable progress
%%%
tag := "finite-compare-possible-and-inevitable-progress"
%%%

Import `Gamelib.Verification.Model`.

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

Import `Gamelib.Verification.Model.System` for `System.model_path_iff_run`. Each graph path corresponds to an accepted input sequence using only the listed actions, and every such sequence yields a path. The list of states controls validation. It does not restrict which transitions the step function can compute.

With `Gamelib.Verification.Model`, use `System.model_playable_iff` to reason about continuations. On a valid graph with a declared initial state, every accepted recording must admit a continuation to the goal. Both sequences use the chosen actions. Omitting an action can hide a trap or remove an escape route.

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

# Compute a reward table’s mean and chance of loss
%%%
tag := "finite-weighted-reward"
%%%

A chest costs two coins to open. Three tickets return nothing, two return three coins each and one returns eight. The table records each payout after subtracting the cost.

Import `Gamelib.Core.Distribution`.

```lean
namespace FiniteExamples.WeightedReward
open Gamelib

def chest : Distribution Int :=
  ⟨[(-2, 3), (1, 2), (6, 1), (100, 0)], by decide⟩

#guard chest.matchingTickets (· < 0) == 3
#guard chest.probability (· < 0) == 1/2
#guard Distribution.weightedSum chest.entries (fun x => x) == 2
#guard chest.expectation (fun x => x) == 1/3
#guard chest.draw ⟨3, by decide⟩ == 1
end FiniteExamples.WeightedReward
```

The total net reward over six tickets is two coins. The mean is one third of a coin per opening, even though half the tickets lose money. Tickets start at zero. Ticket 3 selects the first one-coin gain.

A distribution requires positive total weight. Repeated outcomes contribute separately. Zero-weight rows occupy no tickets, and compiled queries skip their score and event functions. The calculation visits rows once, regardless of the number of tickets they represent.

# Compare rewards after a win
%%%
tag := "finite-compare-rewards-after-a-win"
%%%

A player receives a bonus on three of four winning tickets and on two of six losing tickets. The table also records the player's net coin change. Each row contains the win flag, the bonus flag and the coin change.

Import `Gamelib.Core.Probability.Conditional`.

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
#guard runs.probabilityGiven? won bonus == some (3/4)
#guard (runs.given bonus).map (·.probability won) == some (3/5)
#guard runs.expectationGiven? won net == some 4
#guard runs.probabilityGiven? won (fun r => r.2.2 > 6) == some 0
#guard runs.probabilityGiven? (fun r => r.2.2 > 6) won == none
#guard (runs.given (fun r => r.2.2 > 6)).isNone
#guard runs.ticketFor won 3 == some 7
end FiniteExamples.CompareRewardsAfterAWin
```

Use `expectationGiven?` or `probabilityGiven?` for one question. The first argument after the distribution selects the rows. No winning run pays more than six coins, so that probability is `some 0`. Conditioning on a payout above six returns `none` because there are no such tickets. The compiled queries skip zero weights and compute both totals without allocating a filtered table.

`given` keeps matching rows in their original order and retains their weights. It returns `none` when their total weight is zero. A condition with no possible runs has no conditional mean. To replay ticket 3 from the winning table, use ticket 7 in the original table. `draw?_given` proves that the two lookups agree.

`probability_given` divides the joint probability by the probability of the condition. `expectation_given` applies the same rule to scores, counting excluded runs as zero in the numerator. `bayes` reverses the condition when both events have positive probability. `given_given` proves that two successive filters give exactly the table for their conjunction.

# Combine weighted draws
%%%
tag := "finite-combine-weighted-draws"
%%%

Compiled `Distribution.expectation` skips score evaluation on entries with zero weight. Those entries remain in the original table. This matters when scoring an outcome requires exploring further draws.

A chest has a 3 in 4 chance of using the common table. The common table awards a key on one of four tickets. The rare table awards a key on two of three tickets.

Import `Gamelib.Core.Probability.Bind`.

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

Import `Gamelib.Core.Probability.Evolution`.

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

def initial := Distribution.certain Holding.one

example (extra : Nat) : initial.evolve trade (1 + extra) = initial.evolve trade 1 := by
  apply Distribution.evolve_add_of_stable
  decide +kernel

#guard (initial.evolve trade (10^20)).entries == [(.empty,1),(.two,1)]

def swap : Holding → Distribution Holding
  | .one => trade .one
  | .empty => .certain .two
  | .two => .certain .empty

example (extra : Nat) :
    initial.evolve swap (1 + extra) = initial.evolve swap (1 + extra % 2) :=
  initial.evolve_add_of_periodic swap 1 2 extra (by decide) (by decide +kernel)

#guard (initial.evolve swap (10^20)).entries == [(.two,1),(.empty,1)]
#guard (initial.evolve swap (10^20+1)).entries == [(.empty,1),(.two,1)]
end FiniteExamples.ProveAMeanStaysConstantOverTime
```

The first proof checks the mean for one transition from each state. Individual runs can lose the token. For a score whose mean changes, `expectation_evolve` expresses the final mean by averaging the score backward through the transitions.

The first trade changes the distribution even though the mean stays at one. The second trade leaves both rows unchanged. `evolve_add_of_stable` extends this equality to every later round. Use `evolve_add` to split a run at any tick.

With `swap`, the two outcomes exchange places every round after the first. Their probabilities stay equal, but the first ticket alternates between zero and two tokens. The ordered rows at rounds one and three match. By `evolve_add_of_periodic`, only the parity of the remaining round count matters.

Compiled `evolve` keeps one earlier distribution for comparison. It doubles the interval between checkpoints until it finds the same outcomes and integer weights in the same order or finishes the run. On a match it skips whole periods and computes the remaining rounds. A distribution whose weights keep changing may require every step.

# Find a ticket for a recorded outcome
%%%
tag := "finite-find-a-ticket-for-a-recorded-outcome"
%%%

A chest awards a map on tickets 3, 4 and 6. To exercise the second positive-weight map entry, request rank 2 among the matching tickets.

Import `Gamelib.Core.Tickets.Rank`.

```lean
namespace FiniteExamples.FindATicketForARecordedOutcome
open Gamelib

def chest : Distribution String :=
  ⟨[("map",0),("coin",3),("map",2),("coin",1),("map",1)],by decide⟩

def isMap (item : String) := item == "map"

#guard Distribution.countTickets chest.entries isMap == 3
#guard Distribution.drawFrom? [("map",0)] 0 == none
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

Use {name Gamelib.Distribution.countTickets}`Distribution.countTickets` and {name Gamelib.Distribution.drawFrom?}`Distribution.drawFrom?` on raw rows before constructing a distribution. If all weights are zero, the count is zero and every draw returns `none`. A `Distribution` requires a positive total.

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

Import `Gamelib.Core.TicketSource`, `Gamelib.Core.Tickets.Replay`.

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

`firstDifference` stops at the first changed or missing draw. If all rows agree and the terminal statuses differ, it returns the number of draws. It ignores the generator states so that two implementations can use different state types. For the same source and initial state, `run_eq_iff` proves that matching logs imply identical final states. `run_row` checks each ticket against its table. `run_state` relates the final state to the total number of words consumed.

Compiled `run` and `runWide` accumulate rows in reverse order and restore draw order
at the first failure or the end of the table list. The trace uses space proportional
to the number of successful draws. Summing the table weights and counting consumed
words use a running total.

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

Import `Gamelib.Core.Probability.RatesIndexed`.

```lean
namespace FiniteExamples.MergeRepeatedOutcomes
open Gamelib

def prize : Distribution String :=
  ⟨[("key",0),("coin",6),("key",4),("coin",2),("map",0)],by decide⟩

#guard Distribution.totalWeight prize.entries == 12
#guard (Distribution.ofEntries? [("key",0),("map",0)]).isNone
#guard (Distribution.ofEntries? prize.entries).map (·.entries) == some prize.entries
#guard prize.compactIndexed.entries == [("key",1),("coin",2)]
#guard prize.ratesIndexed == [("key",1/3),("coin",2/3)]
example : prize.ratesIndexed = prize.rates := prize.ratesIndexed_eq
#guard prize.compact.entries == [("key",1),("coin",2)]
#guard (prize.evolveIndexed Distribution.certain 1).entries == prize.compact.entries
#guard prize.compact.probability (· == "coin") == 2/3
example (score : String → Rat) :
    prize.compact.expectation score = prize.expectation score :=
  prize.expectation_compact score
end FiniteExamples.MergeRepeatedOutcomes
```

Use {name Gamelib.Distribution.ofEntries?}`ofEntries?` to validate rows loaded at runtime.
It returns `none` when {name Gamelib.Distribution.totalWeight}`totalWeight` is zero.
For a large table with many distinct hashable outcomes,
{name Gamelib.Distribution.compactIndexed}`compactIndexed` sums weights by key.
{name Gamelib.Distribution.compactIndexed_eq}`compactIndexed_eq` proves that the
result has exactly the same rows in the same order as `compact`.

Use {name Gamelib.Distribution.ratesIndexed}`ratesIndexed` for exact probabilities. The first key row has zero weight, but it fixes the key’s position ahead of the coin. The map has no positive weight, so it drops out. {name Gamelib.Distribution.ratesIndexed_eq}`ratesIndexed_eq` proves equality with `rates`, including row order.

For repeated draws, {name Gamelib.Distribution.evolveIndexed}`evolveIndexed` merges outcomes after each transition. Zero transitions leave the original rows intact. {name Gamelib.Distribution.evolveIndexed_eq}`evolveIndexed_eq` proves agreement with `evolve` for every number of transitions. Both implementations skip complete cycles when the ordered rows and weights repeat.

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
#guard ProbabilityText.labelsIndexed chest == ProbabilityText.labels chest
#guard ProbabilityText.audit chest [("coin","2/3"),("gem","1/3")] == none
#guard ProbabilityText.audit chest [("gem","1/2"),("coin","1/2")] ==
  some (.changed 0 "gem" "1/3" "1/2")
#guard ProbabilityText.audit chest [("coin","2/3")] == some (.missing "gem" "1/3")

example : (chest.rates.map Prod.snd).sum = 1 := chest.sum_rates

def bundle : Distribution String :=
  ⟨[("ruby",1),("coin",4),("opal",1)],by decide⟩

#guard ProbabilityText.auditOrdered bundle [("coin","2/3")] == some (.missing "ruby" "1/6")
#guard ProbabilityText.auditOrdered bundle [("coin","1/2")] ==
  some (.changed 0 "coin" "2/3" "1/2")
#guard ProbabilityText.auditOrdered bundle [("opal","1/6"),("coin","2/3"),("ruby","1/6")] == none

example (shown : List (String × String)) :
    ProbabilityText.auditOrdered bundle shown = none ↔ shown.Perm (ProbabilityText.labels bundle) :=
  ProbabilityText.auditOrdered_perm bundle shown (fun _ => toString)

def category (item : String) := if item == "coin" then "currency" else "gem"

#guard (bundle.map category).rates == [("gem",1/3),("currency",2/3)]
end FiniteExamples.CheckDisplayedRewardProbabilities
```

Use `rates` for calculations. `mem_rates_iff` identifies each positive outcome with its exact probability. `sum_filter_rates` proves that summing any selection of rows recovers the probability of that event. Use `map` before `rates` to group items by category. `mem_rates_map_iff` relates each group to the corresponding event in the original table.

For a table with many distinct hashable reward IDs, use {name Gamelib.ProbabilityText.labelsIndexed}`ProbabilityText.labelsIndexed` to group repeated rewards. {name Gamelib.ProbabilityText.labelsIndexed_eq}`ProbabilityText.labelsIndexed_eq` proves that you get the same text and first occurrence order as with {name Gamelib.ProbabilityText.labels}`ProbabilityText.labels`.

The compiled {name Gamelib.ProbabilityText.audit}`ProbabilityText.audit` starts by adding up weights in a list. The retired map counts as a distinct ID even though its zero weight leaves it off the display. If more rows follow the ninth distinct ID, the audit copies the accumulated weights, including zeros, into a hash table and continues with the next row. The hash table merge skips the original rows whose weights the list already contains.

Use stable IDs as keys when checking UI text. Both audits accept any display order and report the first changed, duplicate or unexpected row with a zero-based index. They check for missing IDs only after all supplied rows match.

When several IDs are missing, `audit` picks one in hash table traversal order. Use {name Gamelib.ProbabilityText.auditOrdered}`ProbabilityText.auditOrdered` to report the first missing ID in label order. A display with just the coin omits both ruby and opal. The audit reports ruby because it comes first in the bundle. {name Gamelib.ProbabilityText.auditOrdered_perm}`auditOrdered_perm` proves that the display passes exactly when its rows form a permutation of the expected labels.

For other UI tables, pass the expected rows and then the displayed rows to {name Gamelib.TableAudit.diagnoseOrdered}`TableAudit.diagnoseOrdered`. If an ID repeats in the expected rows, its first occurrence sets the order and its last occurrence sets the value.

The default formatter expects `1/3` even when the source weights give `2/6`. Pass a function of the outcome ID and exact probability to `labels`, `labelsIndexed`, `audit` or `auditOrdered` for localized text. `audit_iff` proves agreement with that formatter. If it rounds two probabilities to the same text, the audit cannot distinguish them.

# Find the first success after repeated misses
%%%
tag := "finite-find-the-first-success-after-repeated-misses"
%%%

A chest drops a key with probability 1/4 on the first attempt. After a miss the next chest has a 1/2 chance. A second miss guarantees a key on the third attempt.

Import `Gamelib.Core.FirstHit.Schedule`, `Gamelib.Core.Probability.Expectation`.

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

## Compare a fixed limit with a guaranteed next draw
%%%
tag := "finite-forced-draw-cost"
%%%

A player has two chances to find a key. The first chest gives a key with probability 1/4 and the second with probability 1/2 after a miss. Compare ending the event after two chests with offering a guaranteed third chest to players who missed twice.

Import `Gamelib.Core.FirstHit.Comparison`.

```lean
namespace FiniteExamples.ForcedDraw
open Gamelib FirstHit.Streak

def tables : List (Distribution Bool) :=
  [.percent [(true,25),(false,75)],.percent [(true,50),(false,50)]]
def found (s : FirstHit.Streak) := decide (0 < s.hits)

#guard FirstHit.probabilityBy id tables 3 == 5/8
#guard FirstHit.reached (step id tables) found ⟨0,0⟩ 2 == 5/8
#guard FirstHit.reached (step id tables) found ⟨0,0⟩ 3 == 1
#guard chance id tables 0 2 1 == 5/8
#guard chance id tables 0 3 1 == 1
#guard FirstHit.expectedAttempts id tables == 7/4
#guard FirstHit.expectedSteps (step id tables) found ⟨0,0⟩ 3 == 17/8

-- One previous miss leaves one ordinary draw before the guarantee.
#guard FirstHit.expectedSteps (step id tables) found ⟨0,1⟩ 2 == 3/2

example (carry n : Nat) (h : n ≤ (tables.drop carry).length) :
    FirstHit.expectedSteps (step id tables) found ⟨0,carry⟩ n =
      FirstHit.expectedAttempts id ((tables.drop carry).take n) :=
  expectedSteps_eq_expectedAttempts id tables carry n h
end FiniteExamples.ForcedDraw
```

The third chest costs 3/8 of an attempt on average because only 3/8 of players need it. The finite schedule ends after its last table. The streak forces a reward on the next draw. Further draws cannot change the first reward time.

The reward count can only increase or stay the same. Checking for at least one reward at the end gives the same probability as stopping at the first reward. {name Gamelib.FirstHit.Streak.chance_eq_reached}`Streak.chance_eq_reached` proves this for any target count. For other processes, {name Gamelib.FirstHit.reached_eq_evolve}`FirstHit.reached_eq_evolve` requires every positive-weight transition from a goal state to stay inside the goal set. A player who spends a key can have found one earlier and hold none at the deadline.

For a returning player, drop one table per carried miss and count new attempts from zero. When no tables remain, the finite schedule costs zero attempts and the streak needs one draw for its first reward. To keep counting after success, see {ref "finite-reset-after-each-hit"}[repeated rewards].

## Count rewards when each hit resets the schedule
%%%
tag := "finite-reset-after-each-hit"
%%%

A chest drops a key with probability 1/4. After one miss the chance rises to 1/2. After two consecutive misses the next chest always gives a key. Opening continues after each reward. The player wants two keys and carries one miss from the previous session.

Import `Gamelib.Core.FirstHit.Streak`.

```lean
namespace FiniteExamples.ResetRewards
open Gamelib FirstHit.Streak

def key (item : String) := item == "key"
def tables : List (Distribution String) :=
  [⟨[("key",1),("map",3)],by decide⟩,
   ⟨[("key",1),("coin",1)],by decide⟩]

-- Update a known result without drawing from a table.
#guard (FirstHit.Streak.mk 2 1).next true == ⟨3,0⟩
#guard (FirstHit.Streak.mk 2 1).next false == ⟨2,2⟩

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

Use {name Gamelib.FirstHit.Streak.advance}`FirstHit.Streak.advance` to retain prior rewards. {name Gamelib.FirstHit.Streak.advance_add}`advance_add` proves that evolving a session's distribution for more draws agrees with running both sessions together. For multiple draws, compiled `advance` and `advanceRewards` cache the reachable prefix of the schedule once per session. With three prior misses and two draws, they need at most the first five tables. Distinct states and integer ticket weights can still grow with the horizon.

{name Gamelib.FirstHit.Streak.chance}`FirstHit.Streak.chance` appends a target reward count to the arguments of `outcomes`. {name Gamelib.FirstHit.Streak.minimumDraws}`minimumDraws` takes carried misses, target count and required probability after the tables. It returns zero draws for a nonpositive rate and `none` for a rate above one. {name Gamelib.FirstHit.Streak.chance_one}`chance_one` gives a sufficient bound from forced rewards. A table with certain success can bring the minimum forward.

Compiled `chance` returns zero when the target exceeds the draw count and one when the target is zero. For one reward, {name Gamelib.FirstHit.Streak.chance_first}`chance_first` reduces the calculation to the remaining schedule. Once the cumulative hit probability reaches one, the calculation skips the remaining table weights. If every table allows a miss, the player can still miss on the last one. The next draw guarantees a reward. For larger targets, `chance` skips the state distribution when forced rewards suffice.

## Track individual drops across guaranteed draws
%%%
tag := "finite-record-guaranteed-drops"
%%%

A chest gives either a ruby or dust with equal probability. Dust counts as a miss. After one miss the next chest gives a ruby or a sapphire, each with probability 1/2. Both gems reset the miss counter. The inventory tracks sapphires and dust.

Import `Gamelib.Core.FirstHit.Rewards`.

```lean
namespace FiniteExamples.GemDrops
open Gamelib FirstHit.Streak

def gem (item : String) := item == "ruby" || item == "sapphire"
def ordinary : Distribution String := ⟨[("ruby",1),("dust",1)],by decide⟩
def guaranteed : Guaranteed gem :=
  ⟨⟨[("ruby",1),("sapphire",1)],by decide⟩,by decide⟩

#guard (Guaranteed.check gem ordinary).isNone
#guard (Guaranteed.check gem ⟨[("ruby",1),("dust",0)],by decide⟩).isSome

example (d : Distribution String) : (Guaranteed.check gem d).isSome ↔ d.probability gem = 1 :=
  Guaranteed.check_iff_probability gem d

structure Bag where
  sapphires : Nat
  dust : Nat
  deriving DecidableEq, Hashable

def add (bag : Bag) (item : String) : Bag :=
  ⟨bag.sapphires + (item == "sapphire").toNat, bag.dust + (item == "dust").toNat⟩

def drops := rewards gem [ordinary] guaranteed add ⟨0,0⟩ 0 2
#guard (rewardsIndexed gem [ordinary] guaranteed add ⟨0,0⟩ 0 2).entries == drops.entries
#guard drops.probability (fun x => x.1.hits ≥ 1) == 1
#guard drops.probability (fun x => x.2.sapphires ≥ 1) == 1/4
#guard drops.probability (fun x => x.2.dust == 1 && x.1.misses == 0) == 1/2

-- The last chest gave dust. Resume with the guaranteed draw due.
def resumed := advanceRewards gem [ordinary] guaranteed add (⟨0,1⟩,⟨0,1⟩) 1
#guard resumed.probability (fun x => x.2 == ⟨1,1⟩) == 1/2
example (n : Nat) :
    advanceRewardsIndexed gem [ordinary] guaranteed add (⟨0,1⟩,⟨0,1⟩) n =
      advanceRewards gem [ordinary] guaranteed add (⟨0,1⟩,⟨0,1⟩) n := by simp
end FiniteExamples.GemDrops
```

A guaranteed gem does not guarantee a sapphire. {name Gamelib.FirstHit.Streak.Guaranteed.check}`Guaranteed.check` accepts a table exactly when every positive-weight item passes the hit test. A zero-weight miss is harmless. The check leaves weights and ticket order intact.

{name Gamelib.FirstHit.Streak.rewards}`FirstHit.Streak.rewards` passes every item to the recorder, including ordinary misses. Use a set for unique collectibles, counts for inventory or a list for an ordered history. Equal counter and inventory pairs merge after each draw. Keeping complete histories can make the number of states grow exponentially.

When many different bags survive a draw, derive `Hashable` for the bag and use {name Gamelib.FirstHit.Streak.rewardsIndexed}`rewardsIndexed` or {name Gamelib.FirstHit.Streak.advanceRewardsIndexed}`advanceRewardsIndexed`. The index speeds up merging equal pairs. It still stores every distinct pair. If only the counters matter, use `Streak.outcomes` to avoid building inventories.

{name Gamelib.FirstHit.Streak.advanceRewards}`advanceRewards` continues from observed counters and inventory. The recorder cannot change the draw odds. {name Gamelib.FirstHit.Streak.rewards_probability}`rewards_probability` proves agreement with the {ref "finite-reset-after-each-hit"}[counter model] for every event on the counters. Use {name Gamelib.FirstHit.Streak.rewards_preserves}`rewards_preserves` to prove an inventory rule by checking the initial bag and one update.

## Track ownership without storing every drop
%%%
tag := "finite-project-ownership"
%%%

In the {ref "finite-record-guaranteed-drops"}[gem chest example], the player wants to know whether any chest gave a sapphire. Keep the hit and miss counters and a single ownership flag. After twelve draws the full history has 4,096 possible values. The counters and flag together have 24.

Import `Gamelib.Core.FirstHit.Rewards`.

```lean
namespace FiniteExamples.Ownership
open Gamelib FirstHit.Streak

def gem (item : String) := item == "ruby" || item == "sapphire"
def ordinary : Distribution String := ⟨[("ruby",1),("dust",1)],by decide⟩
def guaranteed : Guaranteed gem :=
  ⟨⟨[("ruby",1),("sapphire",1)],by decide⟩,by decide⟩

def history (items : List String) (item : String) := item :: items
def owned (items : List String) := items.any (· == "sapphire")
def update (seen : Bool) (item : String) := seen || item == "sapphire"
def flag (n : Nat) := rewardsIndexed gem [ordinary] guaranteed update false 0 n

#guard (rewardsIndexed gem [ordinary] guaranteed history [] 0 12).entries.length == 4096
#guard (flag 12).entries.length == 24
#guard (flag 12).probability Prod.snd == 3719/4096

example (n : Nat) :
    (rewardsIndexed gem [ordinary] guaranteed history [] 0 n).probability (fun x => owned x.2) =
      (flag n).probability Prod.snd := by
  simp only [flag, rewardsIndexed_eq]
  exact rewards_probability_project gem [ordinary] guaranteed history owned update
    (by intro xs a; unfold owned history update; rw [List.any_cons, Bool.or_comm]) [] 0 n Prod.snd
end FiniteExamples.Ownership
```

{name Gamelib.FirstHit.Streak.rewards_probability_project}`rewards_probability_project` asks for a one-item proof. Reading the flag after adding the item must agree with updating the previous flag directly. This proves equal probabilities for every draw count. The flag cannot tell you how many sapphires the player found. For a score that depends only on the flag and counters, use {name Gamelib.FirstHit.Streak.rewards_expectation_project}`rewards_expectation_project`.

If inventory changes the odds, {name Gamelib.FirstHit.Streak.RewardPolicy.outcomes_probability_project}`RewardPolicy.outcomes_probability_project` also requires both policies to select the same table for every corresponding inventory and counter state. The initial miss counts must agree after each policy applies its limit. Use {name Gamelib.FirstHit.Streak.RewardPolicy.outcomes_expectation_project}`RewardPolicy.outcomes_expectation_project` for scores. The {ref "finite-inventory-odds"}[next example] changes the ordinary odds after a ruby, so tracking only sapphire ownership would lose information needed for the next draw.

## Change drop rates after collecting an item
%%%
tag := "finite-inventory-odds"
%%%

A player collects a ruby first and a sapphire second. An ordinary chest gives the next gem with probability 1/2 before the ruby and 1/4 afterward. A miss gives dust. The next chest after dust always gives the next gem. Once the player owns both gems, further gem drops give sapphires.

Import `Gamelib.Core.FirstHit.Rewards`.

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

#guard (chests.outcomesIndexed [] 0 2).entries == (chests.outcomes [] 0 2).entries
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

{name Gamelib.FirstHit.Streak.RewardPolicy.outcomes}`RewardPolicy.outcomes` selects both tables from the inventory before the draw. The ordinary table also receives the current miss count. A zero limit skips ordinary draws. {name Gamelib.FirstHit.Streak.RewardPolicy.outcomesIndexed}`RewardPolicy.outcomesIndexed` uses the same policy and merges equal pairs by hash and equality.

{name Gamelib.FirstHit.Streak.RewardPolicy.chance_one}`RewardPolicy.chance_one` counts hits, including duplicates. To prove a rule about the collection itself, use {name Gamelib.FirstHit.Streak.RewardPolicy.preserves}`RewardPolicy.preserves` to check the starting inventory and every positive-weight item in each selected table.

## Stop when a collection is complete
%%%
tag := "finite-stop-collection"
%%%

Each chest has a 1/2 chance to give the next missing gem. After a miss the next chest always gives it. The player stops after collecting two gems or opening four chests. How many chests does the player open on average?

Import `Gamelib.Core.FirstHit.Rewards`, `Gamelib.Core.FirstHit.Reach`.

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
#guard FirstHit.expectedSteps chests.step completeBag start 4 == 3
#guard FirstHit.expectedSteps chests.step completeBag start 3 == 11/4
#guard FirstHit.expectedSteps chests.step completeBag start 0 == 0
#guard (List.range 5).map (FirstHit.atStep chests.step completeBag start) ==
  [0,0,1/4,1/2,1/4]
#guard FirstHit.reached chests.step completeBag start 3 == 3/4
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

Use {name Gamelib.FirstHit.expectedSteps}`FirstHit.expectedSteps` to estimate how many chests players open. With a limit of three, the mean is 11/4. A quarter of players still need the fourth chest, so raising the limit to four adds 1/4 to the mean. The compiled calculation stops once every run has succeeded. See {name Gamelib.FirstHit.expectedSteps_succ}`expectedSteps_succ` for the cost of one more attempt.

Half the players finish on chest three. Three quarters finish by then. Use {name Gamelib.FirstHit.atStep}`FirstHit.atStep` for the first figure and `reached` for the second. A timeout contributes zero to both. If the starting state already meets the goal, all the first hits occur at step zero. {name Gamelib.FirstHit.sum_atStep}`FirstHit.sum_atStep` proves that summing the individual probabilities through a deadline gives the cumulative probability.

For long deadlines, use `reached` when you only need the probability. Compiled code merges all successful runs into one outcome. For a positive step, `atStep` takes the difference between consecutive cumulative probabilities and reuses the distribution from the earlier step. `minimumDeadline` advances the remaining states once per step and stops at the first qualifying probability. The cost still depends on how many distinct unfinished states remain and the size of the exact weights.

Compiled `minimumDeadline` and `expectedSteps` compare the ordered states and weights of unfinished runs, with all successful runs grouped together. If the same distribution recurs, no additional runs can succeed. The search returns `none` for an unmet threshold. The mean adds the remaining step count times the probability of still waiting. Equal success probabilities alone do not establish a cycle. A delayed reward can follow several steps with no wins.

## Stop at the first key pickup
%%%
tag := "finite-first-key"
%%%

Each search has a 1/2 chance to find a key. On the next turn the player spends it. To measure the wait for the first key, drop the turn counter and keep a flag that stays true after pickup.

Import `Gamelib.Core.FirstHit.Reach`.

```lean
namespace FiniteExamples.FirstKey
open Gamelib FirstHit

def searchKey : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩

def play (s : Nat × Bool) : Distribution (Nat × Bool) :=
  if s.2 then .certain (s.1+1,false)
  else searchKey.map fun found => (s.1+1,found)

def seen (found : Bool) : Distribution Bool :=
  if found then .certain true else searchKey

def holds (s : Nat × Bool) := s.2

theorem waiting (s : Nat × Bool) (h : holds s = false) (score : Bool → Rat) :
    (play s).expectation (fun x => score (holds x)) = (seen (holds s)).expectation score := by
  change s.2 = false at h
  simp [play, seen, holds, h, Distribution.expectation_map]

example (n : Nat) :
    reached play holds (0,false) n = reached seen id false n :=
  reached_project play holds holds seen id (fun _ => rfl) waiting (0,false) n

#guard reached seen id false 2 == 3/4
#guard atStep seen id false 2 == 1/4
#guard expectedSteps seen id false 2 == 3/2
#guard minimumDeadline seen id false (3/4) 2 == some 2
#guard ((Distribution.certain (0,false)).evolve play 2).probability holds == 1/4
end FiniteExamples.FirstKey
```

By turn two, 3/4 of players have found a key. Only 1/4 still hold one. {name Gamelib.FirstHit.reached_project}`reached_project` requires both models to recognize the same goal. The proof of `waiting` compares transitions only while the key is missing. After pickup both stopped runs have already finished.

Use {name Gamelib.FirstHit.atStep_project}`atStep_project` for a particular first pickup time, {name Gamelib.FirstHit.expectedSteps_project}`expectedSteps_project` for the capped mean and {name Gamelib.FirstHit.minimumDeadline_project}`minimumDeadline_project` for the earliest qualifying deadline. {name Gamelib.FirstHit.runUntil_probability_project}`runUntil_probability_project` and {name Gamelib.FirstHit.runUntil_expectation_project}`runUntil_expectation_project` cover events and scores that use both elapsed time and the summarized state at the stop.

## Find the earliest attempt for a target probability
%%%
tag := "finite-find-the-earliest-attempt-for-a-target-probability"
%%%

A key has a 1/4 chance on the first attempt. The second attempt can only drop a map. The third gives another 1/2 chance at the key. The cumulative probability stays at 1/4 through attempt two, then rises to 5/8.

Import `Gamelib.Core.FirstHit.Schedule`, `Gamelib.Core.Probability.Expectation`.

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

Import `Gamelib.Core.FirstHit.Budget`.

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

Import `Gamelib.Verification.AttemptPatch.Search`.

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
#guard live.followTickets 4 2 opening [2,0] == some ⟨prize,3,2⟩
#guard live.followTickets 4 2 opening [0,2] == none
end FiniteExamples.FindAPolicyChangeOnAnUnrecordedBranch
```

`followTickets` reads the log from left to right. The log `[2,0]` wins on the second draw. The log `[0,2]` fails because the first draw already won. Use `followTickets_snoc` to reason about one more draw after a known prefix.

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

Import `Gamelib.Verification.AttemptPatch.Replay`.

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

## Compare save upgrade paths
%%%
tag := "finite-compare-save-upgrade-paths"
%%%

A player has missed six draws in a row. Version 2 keeps the miss count. Version 3 grants a guaranteed reward after five misses. Compare upgrading directly from version 1 to version 3 with saving in version 2 first.

Import `Gamelib.Verification.Save.Chain`.

```lean
namespace FiniteExamples.CompareSaveUpgradePaths
open Gamelib

def counts : SaveCodec Nat Nat := ⟨id,some⟩
def bonus : SaveCodec Bool Bool := ⟨id,some⟩
def keep : Migration Nat Unit Unit Nat Unit Unit :=
  ⟨some,List.singleton,List.singleton,(· == ·)⟩
def grant : Migration Nat Unit Unit Bool Unit Unit :=
  ⟨fun n => some (5 ≤ n),List.singleton,List.singleton,fun n flag => flag == decide (5 ≤ n)⟩

def direct := (keep.thenUpgrade grant).convertSave counts bonus
def staged (middle : SaveCodec Nat Nat) (n : Nat) :=
  (keep.convertSave counts middle n).bind (grant.convertSave middle bonus)

#guard direct 6 == some true
#guard staged counts 6 == some true
#guard staged ⟨fun n => min n 4,some⟩ 6 == some false
#guard staged ⟨id,fun n => if n ≤ 4 then some n else none⟩ 6 == none

example (n : Nat) : direct n = staged counts n := by
  apply keep.convertSave_chain grant counts counts bonus
  simp [counts]
end FiniteExamples.CompareSaveUpgradePaths
```

Both routes run the same loaders. Only the staged route writes and reads a version 2 record. Capping the stored count at four loses the reward. Rejecting counts above four stops conversion.

`Migration.convertSave_chain` requires the intermediate codec to restore the state reached from the supplied record. The proof above covers every miss count for `counts`. Use `Migration.resume_converted_chain` to check later play when both upgrades are compatible and the initial states align.

## Choose the best draw after each result
%%%
tag := "finite-choose-the-best-draw-after-each-result"
%%%

A map costs four keys. Searching costs one key and finds the map half the time. A miss gives the player a clue that reduces the purchase price to one key. With two attempts, the player can guarantee a map for at most two keys.

Import `Gamelib.Simulation.AttemptMenu.Budget`, `Gamelib.Simulation.AttemptMenu.Frontier`.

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

def buyFirst : AttemptMenu State Action := { expedition with actions := fun _ => [.buy,.search] }

#guard expedition.best .start 4 2 == ⟨some .search,1⟩
#guard buyFirst.best .start 4 2 == ⟨some .buy,1⟩
#guard expedition.policy.expectedSpend .start 4 2 == 3/2
#guard buyFirst.policy.expectedSpend .start 4 2 == 4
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

`best state budget attempts` returns the next action and the maximum success probability. `policy` makes a fresh decision after each draw. It stops at the goal, when the attempt limit runs out or when every affordable option has zero success probability. On a positive tie, the first listed action wins.

With four coins and two attempts, either opening guarantees the map. Searching first costs one coin plus another coin half the time. Buying first costs four coins every time. `best_choice_eq_find` proves that the menu takes the first action with the highest positive success probability.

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

Import `Gamelib.Simulation.AttemptMenu.Budget`, `Gamelib.Simulation.AttemptMenu.Frontier`.

```lean
namespace FiniteExamples.FindTheFewestAttemptsAtAFixedBudget
open Gamelib

def freeDraw : AttemptMenu Bool Unit where
  goal := id
  actions _ := [()]
  draw _ _ := ⟨0,⟨[(true,1),(false,1)],by decide⟩⟩

#guard freeDraw.reaches false 0 4 (15/16)
#guard !freeDraw.reachesCached false 0 (10^12) (3/2)
#guard freeDraw.minimumAttempts false 0 (10^12) (3/2) == none
#guard freeDraw.minimumAttempts false 0 3 (15/16) == none
#guard freeDraw.minimumAttempts false 0 (10^12) (15/16) == some 4
#guard freeDraw.resourceFrontier false (10^12) 10 (15/16) == [(4,0)]
end FiniteExamples.FindTheFewestAttemptsAtAFixedBudget
```

Use `reaches` or `reachesCached` to check a fixed budget and attempt limit. A nonpositive target always passes. A target above one always fails. Both functions skip the decision tree in these cases. The theorem `best_bounds` proves that optimal success lies in the closed interval from zero to one. A target of exactly one can still require examining the full horizon.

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

Import `Gamelib.Simulation.AttemptMenu.Frontier`.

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

Import `Gamelib.Simulation.AttemptMenu.Actions`.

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

Import `Gamelib.Simulation.AttemptEfficiency`, `Gamelib.Simulation.AttemptMenu.Budget`.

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

def requests := [(false,3,3),(false,2,2),(true,1,1),(false,3,3)]
#guard draws.solveMany requests ==
  ([⟨some false,7/8⟩,⟨some false,3/4⟩,⟨none,1⟩,⟨some false,7/8⟩],7)
#guard (draws.solveEfficientMany requests).1.map (fun d => d.score.spend) ==
  [7/4,3/2,0,7/4]
#guard (draws.successRule.prepareMany requests).1 false 1 5 == ⟨some false,1/2⟩

def threeDraws := draws.successRule.prepareOnDemand false 3 3
#guard threeDraws.1 false 4 4 == ⟨some false,15/16⟩
#guard threeDraws.1 false 3 3 == ⟨some false,7/8⟩
#guard threeDraws.2 == 7

def countdown : AttemptMenu Nat Unit where
  goal s := s == 0
  actions _ := [()]
  draw s _ := ⟨0,.certain (s-1)⟩

#guard countdown.solveMany [(20000,0,20000),(10000,0,10000)] ==
  ([⟨some (),1⟩,⟨some (),1⟩],20001)

def prepared := countdown.successRule.prepareOnDemand 10000 0 10000
#guard prepared.2 == 10001
#guard prepared.1 20000 0 20000 == ⟨some (),1⟩
#guard prepared.1 20000 0 19999 == ⟨none,0⟩
#guard prepared.1 0 0 0 == ⟨none,1⟩

example : prepared = countdown.successRule.prepare 10000 0 10000 :=
  countdown.successRule.prepareOnDemand_eq 10000 0 10000
end FiniteExamples.ReuseDecisionsAcrossRepeatedDraws
```

`solve` stores one decision per state, remaining balance and remaining attempt count. The example stores the initial decision and two entries for each draw, one for success and one for a miss. The cache includes terminal states and zero attempts. It skips unaffordable actions and zero-weight outcomes.

Use `result.first` for the initial action and probability. Use `result.policy` to compute the spending distribution or to make subsequent choices. Queries outside the prepared branches leave the stored decisions and their count unchanged. `solve_spec` proves equality with both `best` and `policy`, including ties.

`solveEfficient` uses the same cache algorithm and breaks success ties by mean spending. In this example each draw costs one key. The chance of paying for the next draw halves after each attempt, so the expected cost is the sum of 1, 1/2, …, 1/2²⁵⁵. This equals twice the chance of winning within 256 draws. `solveEfficient_spec` proves that the initial decision and the entire policy match `efficient` and `efficientPolicy`.

The cache requires `Hashable` and `DecidableEq` for the state. It saves work when branches meet again. If every path leads to a distinct state or balance, the table can grow as fast as the decision tree. `minimumBudgetCached` starts a new table at each budget it tests. `minimumBudgetCached_eq` proves that it returns the same minimum as `minimumBudget`.

To compare several starts, pass `solveMany` a list of triples in the order (state, balance, attempts remaining). The first result contains the decisions in request order, including duplicates. The second gives the number of distinct cache entries. The first request for `draws` stores seven entries. Its branches already cover the next two requests, and the last repeats the first. All four answers together still need only seven entries. Use `solveEfficientMany` for the same comparison with spending as a tiebreaker.

In `countdown`, each free draw reduces the state and the remaining attempts by one. The first request prepares 20,001 entries including the goal. The second starts halfway down the same path and adds no entries. Compiled cache preparation keeps pending decisions on a work list and evaluates each parent after its children. A long chain can grow the work list without adding a call frame per draw.

Choose how to handle queries outside the prepared branches.

* `prepareOnDemand` and `prepareManyOnDemand` follow a single successor until they reach a prepared key, a stop or a fork. Several positive outcomes count as one successor when they lead to the same state and balance. At a fork, the lookup still checks the prepared table at each descendant. Only missing decisions go into a temporary table shared by the branches. Both `solve` and `solveEfficient` use this approach. Include frequent queries in the initial batch to share work.
* `prepare` and `prepareMany` call the direct rule on a miss. This suits a custom rule with a cheap formula. For `draws`, the query with one key and five attempts gives a success probability of `1/2`. A recursive direct rule can still consume a call frame per draw.

The `threeDraws` example prepares three attempts with three keys. A query for four attempts with four keys has two possible successors. A win ends the run. A miss returns to the prepared state with three keys and three attempts. The optimal chance is `1/2 + (1/2) * (7/8) = 15/16`. The original table still holds seven entries.

The `prepared` example stores the last 10,000 draws and the goal. Starting from 20,000 with 20,000 attempts reaches the prepared key `(10000,0,10000)` halfway through. With one fewer attempt, the state and balance match but the remaining attempt count differs. The lookup continues and finds that the player cannot reach the goal in time.

`prepareOnDemand_eq` and `prepareManyOnDemand_eq` prove that the lookup results and retained counts agree with the direct fallback. `Recurrence.prepareMany_repeat` proves that repeating an earlier request during preparation preserves both the lookup and the entry count.

To cache a custom decision rule, define an `AttemptMenu.Recurrence`. Supply a direct function, a step that reads values with one fewer attempt, and a proof that the step agrees with the direct function away from the goal. `Recurrence.prepare` returns a lookup function and the entry count. It prepares all affordable positive-weight branches. If a custom step asks for another state or budget during preparation, it uses the direct rule even with an on-demand lookup. `Recurrence.prepare_eq` proves that the lookup agrees with the direct function on every query.

# Draw cards without replacement
%%%
tag := "finite-draw-cards-without-replacement"
%%%

A four-card deck contains two keys and two maps. Draw two cards. Of the six pairs of positions, four contain one key and one contains both keys. The chance of finding at least one key is 5/6.

Import `Gamelib.Core.Deck.Probability`.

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

Import `Gamelib.Core.Deck.Replay`.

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

def failure (tickets : List Nat) :=
  match Deck.dealChecked deck tickets with
  | .ok _ => none
  | .error bad => some bad

#guard (Deck.dealChecked deck log).toOption == some ⟨["key","map"],["key","coin"]⟩
#guard failure [2,3,99] == some (1,3)
#guard Deck.ticketsFor deck ["key","coin","key"] == some [0,2,1]
#guard Deck.ticketsFor deck ["key","key","key"] == none
end FiniteExamples.ReplayAnOrderedDraw
```

`Deck.deal` consumes supplied tickets. For random draws, supply a uniform ticket from zero through the current deck length minus one on each step. A bad ticket rejects the whole log. Use `Deck.dealChecked` to get either the complete deal or the first failing draw index and its ticket in one pass. Both numbers are zero-based. After ticket 2 removes a key, only positions 0 through 2 remain. Ticket 3 fails at draw index 1, so the replay stops before ticket 99.

Use `Deck.firstInvalid` to validate a log with just the initial deck size. `dealChecked_error_iff` proves that both checks report the same error. `dealChecked_toOption` proves that discarding the diagnostic gives the result of `deal`.

`Deck.deal_spec` proves that drawn and remaining cards together form a permutation of the original deck and that the remaining cards keep their relative order. `Deck.deal_append` lets you resume a replay from the remaining deck. Carry the existing position tags across turns.

`Deck.ticketsFor` converts a requested draw order to tickets. For repeated values it takes the first available copy. A request for a missing or exhausted card returns `none`. Use original position IDs to recover the exact tickets, as proved by `Deck.recover_tickets`.

`ticketsFor_iff` proves that a sequence can be encoded exactly when the deck contains enough copies of each value. `ticketsFor_exists_iff` proves that choosing the first available copy succeeds whenever any log can produce the requested sequence.

Compiled replay starts with list operations. Once the sum of zero-based tickets exceeds the original deck length, replay indexes the remaining cards if more tickets follow. A log of front draws never builds the index. For N cards and M valid tickets, replay takes O(N + M log(N + 1)) work in the worst case.

`ticketsFor` searches by value. Repeated searches near the end can still take quadratic work. Import `Gamelib.Core.Deck` for both replay and {ref "finite-draw-cards-without-replacement"}[uniform hand probabilities].

## Keep an indexed deck between turns
%%%
tag := "finite-indexed-deck"
%%%

Use `Deck.prepare` when the next ticket depends on a player's decision. Each successful draw returns the selected card and the next deck. Keep the original index to explore another choice from the same position.

Import `Gamelib.Core.Deck.Index`.

```lean
namespace FiniteExamples.IndexedDeck
open Gamelib

def initial := Deck.prepare ["map","key","key","coin","bell"].zipIdx

def branch := do
  let (first,afterFirst) ← initial.draw? 2
  let (second,afterSecond) ← afterFirst.draw? 2
  return (first,second,afterSecond.size,afterSecond.toList)

#guard branch == some (("key",2),("coin",3),3,[("map",0),("key",1),("bell",4)])
#guard (initial.draw? 2).map Prod.fst == some ("key",2)
#guard (initial.draw? initial.size).isNone
end FiniteExamples.IndexedDeck
```

The second ticket selects the coin that shifted into position 2. The original index still holds the second key there. `Index.draw?_result` proves that a successful draw removes exactly one occurrence and preserves survivor order. `Index.draw?_none_iff` characterizes the upper boundary.

Building the index takes linear work. Each draw follows one path through a balanced tree with counts of remaining cards. The path length is at most logarithmic in the original deck size. Read `size` directly and call `toList` only when you need the entire remaining deck. Materializing the survivors after each draw can take quadratic work over a full game.

## Encode long draw requests by card value
%%%
tag := "finite-encode-by-value"
%%%

Use `Deck.ticketsForIndexed` for hashable cards when many draws come from deep in the deck. For short requests or repeated front draws, `Deck.ticketsFor` avoids building an index.

Import `Gamelib.Core.Deck.Encoding`.

```lean
namespace FiniteExamples.EncodeByValue
open Gamelib

def cards := ["map","key","coin","key"]

#guard Deck.ticketsForIndexed cards ["key","key"] == some [1,2]
#guard Deck.ticketsForIndexed cards ["key","key","key"] == none

example (wanted : List String) :
    Deck.ticketsForIndexed cards wanted = Deck.ticketsFor cards wanted :=
  Deck.ticketsForIndexed_eq cards wanted

end FiniteExamples.EncodeByValue
```

The first key occupies position 1. Removing it shifts the second key from position 3 to position 2. Both encoders choose the first remaining copy and return `none` if any request fails.

The index stores each card's original positions in draw order. With constant expected time per hash table operation, encoding M draws from N cards takes O(N + M log(N + 1)) expected work. Hash collisions can slow lookups without changing the result.

`Deck.Index.partitionPoint` finds the current position of a card from its original position. For a custom predicate, all false entries must precede all true entries. Under that condition, `Deck.Index.partitionPoint_eq` proves that the result equals the first matching index, or the deck size if no entry matches.

## Pick one event per group and shuffle the schedule
%%%
tag := "finite-pick-one-event-per-group-and-shuffle-the-schedule"
%%%

Schedule one event from each of four groups in weeks 2, 4, 6 and 9. Each group offers three cards. There are 81 ways to choose the four cards and 24 orders, giving 1,944 tickets.

Import `Gamelib.Core.Lineup.Schedule`, `Gamelib.Core.Lineup.Slot`.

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
#guard pickAt? events 2 1375 == some ⟨0,1,"fog"⟩
#guard matchesSlot (· == "fog") events 2 1375
#guard pickAt? events 4 1375 == none
#guard pickAt? events 2 1944 == none
#guard preview 1375 == some [(2,"exam"),(4,"blackout"),(6,"fog"),(9,"fair")]
#guard (schedule events weeks 1375).bind (ticketForSchedule events weeks) == some 1375
#guard scheduleIssue events [2,4,6] 0 == some (.slotCount 4 3)
#guard scheduleIssue events [2,4,4,9] 0 == some (.duplicate 4)
#guard scheduleIssue events weeks 1944 == some (.invalidTicket 1944 1944)
end FiniteExamples.PickOneEventPerGroupAndShuffleTheSchedule
```

Supply a uniform ticket from zero up to but excluding `count events`. Each ordered selection of positions then has probability 1/1944. With no groups and no slots, ticket zero produces the empty schedule.

Use `schedule` with one distinct key per group. Keys can identify weeks, rooms or player seats. The result preserves the supplied key order. Save the full record before projecting it to display values. `ticketForSchedule_iff` proves that a recovered ticket reproduces every key and pick in order.

To preview week 6, pass its zero-based position 2 to `pickAt?`. Ticket 1375 places entry 1 of group 0 there. Use `matchesSlot` to test the value directly. Both functions check the entire ticket without constructing the shuffled list. An invalid ticket or slot gives `none` from `pickAt?` and `false` from `matchesSlot`. The theorem `pickAt_eq` relates the lookup to indexing the full draw.

If `schedule` returns `none`, `scheduleIssue` checks the slot count first, then reports the first key that appears again later, the first empty group by zero-based index or a ticket outside the valid range. `scheduleIssue_spec` verifies the reported details. For a draw without keys, use `draw` and `ticketFor`.

`draw_iff` proves the ticket bounds. `draw_exists_iff` and `draw_unique` prove that every order containing one valid pick from each group has exactly one ticket. Equal values at different positions count separately. Keep each pick's zero-based group and entry indices for replay. `ticketFor_iff` proves that recovery succeeds exactly when the ticket reproduces the full record.

The decoder reads groups in input order. For each group it divides the ticket by the group size and uses the remainder as the entry index. It divides the quotient by the number of groups still to process, including this one. That remainder is the insertion position in the shuffled tail. Keep group and entry order stable when replaying saved tickets.

## Calculate event odds for one week
%%%
tag := "finite-calculate-event-odds-for-one-week"
%%%

A schedule places one event from each group in a uniformly shuffled order. One group has two rain entries and one fog entry. The other always gives rain. Either group is equally likely to occupy the first week, so the probability of rain is `(2/3 + 1)/2 = 5/6`.

Import `Gamelib.Core.Lineup.Probability`.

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

Import `Gamelib.Core.Lineup.Probability`.

```lean
namespace FiniteExamples.UpdateEventOddsAfterAnObservation
open Gamelib.Lineup

def weather := [["rain","fog","rain"],["rain"]]
def rain (s : String) := s == "rain"
def fog (s : String) := s == "fog"

#guard slotProbability fog weather 1 == some (1/6)
#guard jointProbability rain fog weather 0 1 == some (1/6)
#guard jointProbability fog rain weather 1 0 == some (1/6)
#guard jointProbability rain fog weather 0 0 == some 0
#guard jointProbability (· == "snow") rain weather 0 1 == some 0
#guard pairCount rain fog weather == 1
#guard conditionalProbability rain fog weather 0 1 == some (1/5)
#guard conditionalProbability fog rain weather 0 1 == some 1
#guard conditionalProbability fog fog weather 0 1 == some 0
#guard conditionalProbability (· == "snow") rain weather 0 1 == none
end FiniteExamples.UpdateEventOddsAfterAnObservation
```

Use `jointProbability` to ask how often both events happen. One of six tickets gives rain followed by fog. Swapping the two tests together with their slot indices preserves this probability, as `jointProbability_swap` proves. Snow never occurs, so the joint probability of snow followed by rain is zero.

For `conditionalProbability`, the first predicate and slot describe the observation. The second predicate and slot describe the event to predict. If the slots coincide, the same card must pass both tests. An impossible observation or invalid slot returns `none`. A possible observation that rules out the target returns `some 0`.

`pairCount` counts tickets satisfying both tests for any two distinct valid slots. The calculation tracks both individual counts and their joint count as each group enters the schedule. It needs no list of tickets. `pairCount_eq`, `jointProbability_eq` and `conditionalProbability_eq` prove agreement with testing every ticket under the uniform draw rule.

# Estimate progression under a fixed transition law
%%%
tag := "finite-estimate-progression-and-audit-generated-content"
%%%

Import `Gamelib.Verification.Markov.Passage`, `Gamelib.Verification.Markov.Stationary`.

```lean
namespace FiniteExamples.EstimateProgression
open Gamelib

def retry : Chain Bool := ⟨[false,true],fun done =>
  if done then .certain true else .percent [(true,25),(false,75)]⟩
#guard retry.hitting id == some [(false,⟨1,some 4⟩),(true,⟨1,some 0⟩)]
#guard retry.stationary == some [(false,0),(true,1)]
#guard retry.invariantLaw (fun done => if done then 1 else 0)
#guard !retry.invariantLaw (fun _ => 1/2)
end FiniteExamples.EstimateProgression
```

Use `Chain.hitting` for a fixed transition law. It identifies states with no route to the target, then solves rational linear equations for the remaining states. An outer `none` indicates an invalid model or failed solve. Inside a result, `expectedSteps = none` means the unconditional expected time is infinite because the hit probability is below one. The initial target takes zero steps. Only positive weights contribute edges.

`Chain.stationary` returns a unique stationary law when the normalized balance equations have a unique solution. A periodic chain can alternate forever. A chain with several absorbing classes can have many stationary laws. Use `Chain.invariantLaw` to check a proposed law. The dense solver uses quadratic storage and cubic arithmetic operations. Rational numerators and denominators can grow.

# Audit generated content
%%%
tag := "finite-generator-screen"
%%%

The generator assigns each map a weight. Map 0 fails the size check. The remaining maps have three distinct identifiers but only two layouts when the layout depends on parity.

Import `Gamelib.Verification.Generation.Audit`.

```lean
namespace FiniteExamples.GeneratorScreen
open Gamelib

def maps := Distribution.percent [(0,20),(1,20),(2,20),(3,40),(4,0)]
def valid : Check Nat := ⟨"nonempty",fun n => n > 0⟩
def checkedMaps := maps.screen [valid]

#guard checkedMaps.rejected == [(0,["nonempty"])]
#guard checkedMaps.acceptance == 4/5
#guard checkedMaps.accepted.map (·.entries) == some [(1,20),(2,20),(3,40)]
#guard checkedMaps.audit (· % 2) == ⟨[(0,["nonempty"])],4/5,2,3/8⟩
#guard checkedMaps.audit id == ⟨[(0,["nonempty"])],4/5,3,5/8⟩
#guard maps.audit [valid] id == checkedMaps.audit id
end FiniteExamples.GeneratorScreen
```

`screen` runs every rule once per positive-weight row. Rejected rows retain all messages in rule order. Repeated rows remain separate. `accepted` skips map 4 because its weight is zero. Use `maps.passing [valid]` to keep all matching rows when their combined weight is positive. `screen_expectation` proves that dropping zero weights preserves every conditional mean.

Reuse the screen to compare signatures without rerunning the checks. Among passing tickets, odd maps have probability `3/4` and even maps have probability `1/4`. Two independent draws have different parity with probability `3/8`. Comparing map IDs instead gives `5/8`. `audit_diversity` proves agreement with independent draws. With no passing tickets, `accepted` is `none`, and both the kind count and diversity are zero.

The audit covers the supplied table. For a rule that rejects softlocks, import `Gamelib.Verification.Model` and use {ref "finite-compare-possible-and-inevitable-progress"}[`Model.playable`].

# Replay a progress failure
%%%
tag := "finite-replay-a-progress-failure"
%%%

Find a shortest path to a room with no route to the exit.

Import `Gamelib.Verification.Model.Softlock`.

```lean
namespace FiniteExamples.ReplayAProgressFailure
open Gamelib

def fork : Model Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => [1,3]
  | 1 => [2]
  | 2 => [1]
  | _ => []⟩
def finish (s : Nat) := s == 3

#guard fork.playable? 0 finish == some false
#guard fork.playable? 9 finish == none
#guard fork.trapRegion? finish == some [1,2]
#guard fork.shortest 0 finish == some [3]
#guard (fork.softlock 0 finish).any fun w => w.path == [1] && fork.trapped 0 finish w
end FiniteExamples.ReplayAProgressFailure
```

The fork has an exit at state 3. Taking the other branch leaves the player cycling between 1 and 2. `Model.playable?` returns `some false` for that choice of starting state and `none` for an invalid graph or unknown start. `Model.playable` returns `false` in both cases.

`Model.trapRegion?` lists every state with no route to the goal in declaration order, including unreachable states. It returns `none` for an invalid model. `Model.mem_trapRegion` characterizes membership using paths.

Import `Gamelib.Verification.Model.Shortest` for `shortest` and `follow` alone. A path omits the start and includes the endpoint. Ties follow successor order. `Model.shortest_minimal` compares the edge count with any route that replays to a target.

On a valid model with a declared start, `Model.softlock_none_iff` proves that the search returns `none` exactly when `playable` passes. A witness gives the full trap region and a shortest path into it. `Model.softlock_minimal` compares the path with routes to any trapped state.

Now add a door from room 2 to the exit. The player can finish from every reachable room.
They can also keep choosing room 1 each time they return to room 2.

Import `Gamelib.Verification.Witness.Search`.

```lean
namespace FiniteExamples.OptionalLoop
open Gamelib

def rooms : Model Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => [1,3]
  | 1 => [2]
  | 2 => [1,3]
  | _ => []⟩
def finish (s : Nat) := s == 3

#guard rooms.playable? 0 finish == some true
#guard (rooms.avoiding 0 finish).any fun l => l.stem == [0] && l.loop == [1,2]
#guard (rooms.avoiding 3 finish).isNone

example (l : Lasso Nat) (found : rooms.avoiding 0 finish = some l) (i : Nat) :
    l.read i ≠ 3 := by
  simpa [finish] using Model.avoiding_never found i

end FiniteExamples.OptionalLoop
```

Use {name}`Gamelib.Model.avoiding` to find one infinite run that skips the goal.
The player visits room 0 once and then repeats rooms 1 and 2. The proof uses
{name}`Gamelib.Model.avoiding_never` to check every position in that run.
A trap would require a room with no route to the exit.
Both witness searches return `none` for an invalid model or an unknown start.

Import `Gamelib.Verification.Model.SoftlockInputs`.

```lean
namespace FiniteExamples.ReplayTrapInputs
open Gamelib

def rooms : Gamelib.System Nat String String :=
  ⟨0,fun s a => match s,a with
    | 0,"walk" | 0,"dash" => some ⟨1,[a]⟩
    | 1,"drop" => some ⟨2,["fall"]⟩
    | 1,"leave" => some ⟨3,["exit"]⟩
    | _,_ => none⟩
def buttons := ["dash","walk","drop","leave"]
def inputs := rooms.softlockInputs [0,1,2,3] buttons (· == 3)

#guard rooms.inputsForPath buttons 0 [1,2] == some ["dash","drop"]
#guard inputs == some ["dash","drop"]
#guard (inputs >>= rooms.replay).any fun c => c.state == 2 && c.signals == ["dash","fall"]

def menu : Nat → List String
  | 0 => ["walk"]
  | 1 => ["leave"]
  | _ => []

#guard rooms.inputsForPathBy menu 0 [1,3] == some ["walk","leave"]
#guard rooms.inputsForPathBy menu 0 [1,2] == none
#guard (rooms.modelBy [0,1,3] menu).playable? 0 (· == 3) == some true
#guard rooms.softlockInputsBy [0,1,3] menu (· == 3) == none
#guard rooms.certifiesBy [0,1,3] menu ⟨"avoid the drop",(· != 2)⟩
#guard !rooms.certifies [0,1,3] buttons ⟨"avoid the drop",(· != 2)⟩
end FiniteExamples.ReplayTrapInputs
```

Both `dash` and `walk` reach room 1. `inputsForPath` chooses the first matching button at each step. The recording reproduces every intermediate state. Its signals depend on the chosen buttons. An impossible step returns `none`.

`softlockInputs` returns `some []` when the player starts trapped. It returns `none` for an invalid model, an unknown start or a playable game. Use `playable?` on the same model to distinguish those cases. `System.softlockInputs_sound` rules out every successful escape using the supplied buttons. `System.softlockInputs_minimal` proves that no shorter recording can trap the player.

The menu offers only `walk` in room 0 and `leave` in room 1. The system still accepts `drop` in room 1. Omitting that button hides a trap. `modelBy`, `inputsForPathBy` and `softlockInputsBy` consult the menu at each step. They skip inputs the system rejects and preserve the order of the remaining choices.

`System.certifiedBy_replay` applies to recordings that obey the menu and replay successfully. To apply `System.certifiedBy` to every reachable state, prove that each reachable state offers every input the system accepts there. Use {ref "planning-find-a-missing-menu-input"}[a menu audit] to obtain this proof from an exhaustive search and a complete candidate list. With the same coverage proof, `System.modelBy_playable_iff_of_coverage` in `Gamelib.Verification.Model` characterizes playability over unrestricted runs.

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

Import `Gamelib.Verification.Markov.Deadline`, `Gamelib.Verification.Markov.Passage`.

```lean
namespace FiniteExamples.SeparateSuccessfulRunsFromAbandonedAttempts
open Gamelib

def attempt : Chain Nat := ⟨[0,1,2,3],fun s => match s with
  | 0 => .percent [(1,50),(3,50)]
  | 1 => .certain 2
  | _ => .certain s⟩
def won (s : Nat) := s == 2
#guard attempt.byStep 0 won 3 == some #[0,0,1/2,1/2]
#guard FirstHit.expectedSteps attempt.step won 0 3 == 5/2

example (out : Array Rat) (h : attempt.byStep 0 won 3 = some out) :
    (out.toList.dropLast.map (fun p => 1 - p)).sum =
      FirstHit.expectedSteps attempt.step won 0 3 :=
  attempt.byStep_expectedSteps h

#guard ((attempt.passage won).bind (·.lookup 0)) == some ⟨1/2,3/2,some 2⟩
#guard ((attempt.hitting won).bind (·.lookup 0)) == some ⟨1/2,none⟩
#guard ({attempt with states := [0,1,2]}).byStep 0 won 0 == none
#guard ({attempt with states := [0,1,2,3,3]}).byStep 0 won 0 == none

example (out : Array Rat) (h : attempt.byStep 0 won 3 = some out) :
    out.toList.Pairwise (· ≤ ·) := attempt.byStep_mono h

example (out : Array Rat) (h : attempt.byStep 0 won 3 = some out)
    (p : Rat) (mem : p ∈ out) : 0 ≤ p ∧ p ≤ 1 := attempt.byStep_bounds h mem

example (out : Array Rat) (h : attempt.byStep 0 won 3 = some out) (next : 2 < out.size) :
    out[2] - out[1] = FirstHit.atStep attempt.step won 0 2 :=
  attempt.byStep_increment h (i := 1) next
end FiniteExamples.SeparateSuccessfulRunsFromAbandonedAttempts
```

Half the attempts enter a permanent failure state after one step. The rest succeed after two. The mean time to a decision is 3/2 steps. Successful runs take two steps. The unconditional time to success has infinite expectation.

If the game keeps running until a win or step three, the failed runs use all three steps. The mean rises to 5/2. To calculate it from the cumulative table, add the probabilities of needing steps one, two and three. These are 1, 1 and 1/2. Omit the final table entry because the game ends before a fourth step. {name Gamelib.Chain.byStep_expectedSteps}`Chain.byStep_expectedSteps` proves this calculation for every valid table returned by `byStep`.

`byStep` includes step zero and records cumulative first hits even if the process leaves the goal later. `passage` stops the decision clock at the first goal or first state with no route to a goal. Its `onSuccess` field is absent when the success probability is zero.

The table rises from 0 to 1/2 at step two. The next entry stays at 1/2, so no run wins for the first time at step three. Use `byStep_increment` to read an exact first-hit probability from two adjacent entries without rerunning the process.

Even at step zero, `byStep` checks the start and the entire state list. Removing state 3 leaves a positive-weight exit from state 0. Listing state 3 twice also invalidates the table. A zero-weight exit would be harmless. See {name Gamelib.Chain.support_valid_iff}`Chain.support_valid_iff` and {name Gamelib.Chain.byStep_eq_none_iff}`Chain.byStep_eq_none_iff` for the exact conditions.

Use `Chain.byStep_get` to rewrite entry `i` of a successful result as `Chain.within goal i start`. The recurrence returns 1 at a goal, 0 at any other state with no steps left, and the expected value for one fewer step otherwise. `byStep_iff` also proves that the array contains exactly the entries from zero through the deadline. Evaluating `within` directly can expand the full tree of paths.

For a table of probabilities, use `byStep`. With a positive deadline, compiled code looks up each transition destination once per call. Each step then reads the previous probabilities by array index. The initial lookups still scan the state list. Repeated destinations keep their individual weights. Lean proves that this implementation agrees with the list calculation for every input.

# Which outcome comes first?
%%%
tag := "finite-which-outcome-comes-first"
%%%

A match starts at state 0. A win ends play at 1. A loss at 2 allows a restart. State 3 loops forever without a result.

Import `Gamelib.Verification.Markov.Deadline`, `Gamelib.Verification.Markov.Passage`.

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
