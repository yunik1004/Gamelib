# Checking interacting systems

[Module guide](Modules.md) · [Verification guide](Verification.md) · [Finite models](Finite.md)

Run each example in its own file with `lake env lean Check.lean`.

## Replay a failing input

Suppose a counter can reach three but the display can show at most one. Search for the shortest input that violates the display constraint.

```lean
import Gamelib
open Gamelib

def counter : Gamelib.System Nat Bool Unit :=
  ⟨0, fun n inc => some ⟨if inc then min 3 (n+1) else n, []⟩⟩

def display : Check Nat := ⟨"display capacity", (· ≤ 1)⟩
def failure := counter.violation [false, true] 3 [display]

#guard failure.map Trace.actions == some [true, true]
#guard (counter.replay [true, true]).map Change.state == some 2
#guard Check.failures [display] 2 == ["display capacity"]
```

Use `Check.on` to apply a rule to a field of a larger state and `Check.when` to restrict it to a mode. Use `Check.solution` to find a state that passes every rule. With `Check.inconsistent_iff`, a failed search proves inconsistency over the supplied domain. Include every legal state if you need a global conclusion.

For systems that share actions, `left.sync right` accepts an action only when both sides accept it. Signals from the left precede signals from the right. Use `left.disagreement right actions limit` to find an accepted prefix followed by an action that only one side accepts. The limit counts the prefix. Use `System.breach` to get a failing input sequence and the first failed contract on an accepted run.

### Scope and cost

`System.counterexample` checks the initial state, then successful runs in order of increasing length. Ties follow the order of the supplied actions. Distinct histories survive even if they end in the same state. With two always-available actions, length 20 alone yields 1,048,576 traces. Prefer a small bound for event histories. For a finite state graph, use `Transitions.audit` to check reachability without enumerating histories.

- `counterexample_sound` proves that replay reproduces the outcome and the predicate fails.
- `safe_replay` proves that a clean search covers every successful replay within the bound over the given actions. Rejected actions lie outside that guarantee.

## Diagnose circular prerequisites

```lean
import Gamelib.Logic.Unlock
open Gamelib

def gates : List (Unlock String) :=
  [⟨["badge"], "quest"⟩, ⟨["quest"], "badge"⟩]

#guard Unlock.blocked gates [] == [("quest", ["badge"]), ("badge", ["quest"])]
example : ¬ Unlock.Obtainable gates [] "quest" :=
  Unlock.unreachable gates [] [] (by simp) (by decide) (by decide)

#guard (Unlock.blocked gates ["badge"]).isEmpty
```

Facts persist. Each producer requires all its prerequisites, and multiple producers for one fact offer alternatives. For consumable keys, model the inventory with a `System` instead. In the proof above, the empty set contains the starting facts and remains closed under every producer.

## Check deadlines and eventual progress

Use `Response.obligations now log` to inspect each trigger observed through tick `now`. The delay interval includes both endpoints. A response may discharge multiple triggers. Include a request identifier in the matching predicate when requests need separate acknowledgements. A missed deadline assumes a complete log through that tick.

```lean
import Gamelib.Verification.Temporal
open Gamelib

def reply : Response Bool :=
  ⟨(!·), fun _ event => event, ⟨1, 3, by decide⟩⟩

def log : Timeline Nat Bool := [⟨2, false⟩, ⟨5, true⟩, ⟨6, false⟩]
#guard (reply.obligations 4 log).map Prod.snd == [.pending]
#guard (reply.obligations 9 log).map Prod.snd == [.met, .missed]

def roundEnd : Progress Nat :=
  ⟨[0, 1, 2], fun n => [n-1], (· == 0), id⟩

example : roundEnd.Inevitable 2 := roundEnd.mustFinish 2
def withWait := { roundEnd with next := fun n => [n, n-1] }
example : withWait.SoftlockFree 2 := withWait.canFinish 2
#guard withWait.stalls == [1, 2]
```

`canFinish` requires a path to a goal from each reachable state. For `mustFinish`, every listed non-goal needs at least one successor, and every successor must stay in the list and decrease the rank. The proof stops at the first goal. Both helpers use `decide` on concrete inputs. A failed rank check may reflect the choice of rank.

## Find repeatable gains

```lean
import Gamelib.Verification.Balance
open Gamelib

def shop : Gamelib.System Bool Bool Int :=
  ⟨false, fun owned buy =>
    if owned == buy then none else some ⟨buy, [if buy then -4 else 5]⟩⟩

#guard (shop.profitable [true, false] 2 3).isNone
#guard (shop.profitable [true, false] 2 4).map Trace.actions == some [true, false]
```

Use signed signals for cash changes in settlement order. Include inventory, remaining stock, cooldowns and other constraints in the state. The model assumes cash affects feasibility only through solvency. The search requires a return to the initial state. Use `opportunity` with separate setup and cycle limits when a purchase or unlock must come first.

`profitable_sound` proves that the first run stays solvent and repeating the same actions yields a positive gain multiplied by the repetition count. `Budget.solvent_repeat` proves that every repetition stays solvent given the same cash flows.

`Growth.firstJump` reports the first destination level where the value drops or the increase exceeds the cap. `dominates` checks weak dominance over the listed opposing choices. One strategy must do at least as well on each and better on at least one.

## Check assets and controls

- Use `Assembly.appearance` after checking `Assembly.issues`. It follows a mounting path and compares the material and color on the same part.
- Define persistent music and effects in `Presentation.active` and one-shot animations in `cues`. The contract expects stops in old list order, starts in new list order, then one-shot events. Shared tracks continue. It checks asset and channel bindings on both sides. Use `Presentation.missingCues` to check required channels across declared transitions, including edges outside a test run. Use `System.breach` to locate the first missing stop or cue.
- Supply a widget ID, control, point and action to `Panel.diagnose`. A disabled overlay can block another widget. `diagnose_sound` connects a passing probe to the real input binding. Use `Panel.accessible` to search for a state where a required target fails.
- Use `Panel.unnamed` for blank labels and `Panel.focusAudit` for keyboard or controller routes. The audit respects first-match priority before excluding edges through hidden or disabled widgets. These checks cover the supplied probes, labels and focus graph. They leave screen reader behavior and rendered contrast for separate tests.
