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

### Bound cash over any number of trades

Use `System.auditCash` to check all finite sequences of the supplied actions. In this shop action 0 pays an unlock fee of 2. Action 1 buys an item for 4 and action 2 sells it for 5.

```lean
import Gamelib.Verification.Economy
open Gamelib

def market : Gamelib.System Nat Nat Int :=
  ⟨0,fun s a => match s,a with
    | 0,0 => some ⟨1,[-2]⟩
    | 1,1 => some ⟨2,[-4]⟩
    | 2,2 => some ⟨1,[5]⟩
    | _,_ => none⟩

#guard market.auditCash [0,1,2] 5 3 == .bounded 5 []
#guard market.auditCash [0,1,2] 6 3 == .gain [0] [1,2]
#guard market.auditCash [0,1,2] 6 2 == .stateLimit
```

Starting with 5, the player cannot afford the first item after unlocking the shop. The empty path attains the maximum balance of 5. Starting with 6, the player can pay the fee once and repeat the buy and sell cycle for a gain of 1 each time.

| Result | Guarantee |
|---|---|
| `.bounded ceiling path` | Every solvent sequence ends at or below the ceiling. The supplied path reaches it. See `auditCash_bounded` and `auditCash_peak`. |
| `.gain setup cycle` | Run the setup once, then repeat the cycle. `auditCash_unbounded` proves that a solvent sequence can exceed any proposed ceiling. |
| `.stateLimit` | The search exhausted its allowance of distinct states, including the initial state. The result is inconclusive. |
| `.negativeCash` | The opening balance violates the solvency rule. |
| `.invalidCertificate` | Replay or the upper balance check failed. The result is inconclusive. |

The search keeps the highest funded balance found at each state. Include every condition that changes prices, availability or rewards in the state. Cash outside the state can affect only the ability to pay. Solvency applies after each signed signal in order. The maximum balance applies between actions. For example, receiving 50 and paying 50 in the same action requires no opening cash and leaves the balance unchanged.

Use `gainLoop` to check a proposed setup and cycle. `gainLoop_sound` proves the final balance formula and solvency for every repetition count. `opportunity_sound` connects a successful bounded `opportunity` search to the same check.

### Check crafting and exchanges across several resources

An exchange pays all costs before crediting any output. In this example, smelting takes three ore and a tool. It returns the tool along with one bar. Salvaging the bar yields four ore.

```lean
import Gamelib.Verification.Production
open Gamelib

inductive Material where
  | ore | tool | bar
  deriving DecidableEq

open Material

def smelt : Exchange Material := ⟨[(ore,3),(tool,1)],[(tool,1),(bar,1)]⟩
def salvage : Exchange Material := ⟨[(bar,1)],[(ore,4)]⟩
def stock : Stock Material := fun k => match k with
  | ore => 3
  | tool => 1
  | bar => 0

#guard [ore,tool,bar].map (Exchange.required [smelt,salvage]) == [3,1,0]
#guard match Exchange.audit [smelt,salvage] stock 2 with
  | .growth .ore setup cycle => setup.isEmpty && cycle == [smelt,salvage]
  | _ => false

def consumeTool := {salvage with costs := [(bar,1),(tool,1)]}
#guard match Exchange.audit [smelt,consumeTool] stock 3 with
  | .bounded cap => [ore,tool,bar].map cap == [4,1,1]
  | _ => false
```

Returning the tool lets the player gain one ore per cycle forever. Consuming it instead leaves at most four ore. The three bounds apply separately. A player cannot hold four ore, a tool and a bar together in this example.

Use `Exchange.required` to calculate the minimum opening inventory for a fixed sequence. `run_iff` proves that the sequence succeeds exactly when the player has enough of each kind. Duplicate costs add together. A returned tool still counts toward the opening requirement.

`Exchange.audit` assumes every recipe remains available whenever its costs are affordable. Model one-use rights and limited stock as additional resources. Include the initial inventory in the search budget. The search skips inventories covered by an earlier one with at least as much of every relevant kind.

- `.growth kind setup cycle` gives a funded sequence. `grows_sound` gives the quantities after any number of repetitions. `audit_unbounded` proves that the chosen kind can exceed any proposed cap.
- `.bounded upper` gives per-kind bounds for all sequences. `audit_bounded` also covers kinds absent from every recipe.
- `.stateLimit` means the search needed another inventory. `.invalidCertificate` means the independent check failed. Both leave the result undecided.

## Check assets and controls

- Use `Assembly.appearance` after checking `Assembly.issues`. It follows a mounting path and compares the material and color on the same part.
- Define persistent music and effects in `Presentation.active` and one-shot animations in `cues`. The contract expects stops in old list order, starts in new list order, then one-shot events. Shared tracks continue. It checks asset and channel bindings on both sides. Use `Presentation.missingCues` to check required channels across declared transitions, including edges outside a test run. Use `System.breach` to locate the first missing stop or cue.
- Supply a widget ID, control, point and action to `Panel.diagnose`. A disabled overlay can block another widget. `diagnose_sound` connects a passing probe to the real input binding. Use `Panel.accessible` to search for a state where a required target fails.
- Use `Panel.unnamed` for blank labels and `Panel.focusAudit` for keyboard or controller routes. The audit respects first-match priority before excluding edges through hidden or disabled widgets. These checks cover the supplied probes, labels and focus graph. They leave screen reader behavior and rendered contrast for separate tests.

## Follow controller focus across screens

This menu keeps the background button visible while a dialog is open. The confirm key toggles the dialog. Opening it must move focus from widget 0 to widget 1. Closing it must restore focus to widget 0.

```lean
import Gamelib.Interaction.Focus
open Gamelib

def menu : Panel Nat Bool Unit Bool where
  viewport := ⟨0,0,80,40⟩
  widgets := [
    { id := 0, frame := ⟨0,0,80,40⟩, handle := fun _ _ => none },
    { id := 1, frame := ⟨0,0,80,40⟩, visible := id, handle := fun _ _ => none }]

def dialog : Gamelib.System Bool Bool Bool :=
  ⟨false,fun _ showDialog => some ⟨showDialog,[showDialog]⟩⟩

def keys : FocusPlan Nat Bool Unit Bool where
  moves := fun _ => []
  activate := fun shown _ _ => some (!shown)
  inScope := fun shown i => !shown || i == 1
  restore := fun _ _ _ shown => if shown then 1 else 0

#guard match menu.controller dialog keys 0 with
  | .ok ui => (ui.replay [(),()]).any fun out =>
      out.state == (false,0) && out.signals == [true,false]
  | .error _ => false

def stale := {keys with restore := fun _ i _ _ => i}
#guard match menu.focusStep dialog stale (false,0) () with
  | .error (.lostFocus 0) => true
  | _ => false
```

Choose the key type independently of the pointer control type. The controller checks panel validity and initial focus. Each key follows the first matching movement edge. A blocked move prevents fallback to later edges or activation. Without a move, the key can trigger a game action. By default focus stays on the same widget. Use `restore` to choose a new target in the resulting state.

`Panel.controller_reachable` proves that each reachable controller state pairs a reachable game state with a visible, enabled widget inside the focus scope. `Panel.controller_replay` relates successful key sequences to game actions with the same final game state and ordered events.

Rejected keys produce no transition. To find a broken control, supply `Panel.requiredKeys` to `System.violation` and search for the state just before the failing key. Call `focusStep` there to inspect the cause. A required key only needs to succeed. Use a contract to require a particular destination or event.
