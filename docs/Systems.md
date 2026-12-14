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

## Check a save format for lost progress

Supply a `SaveCodec` with an encoder and decoder for the data the game actually stores. Use `findLoss` to check whether a permitted save restores exactly. Use `findCollision` to see which two distinct states encode to the same data.

This game saves a room number after leaving room 0. Keeping only the low bit restores room 2 as room 0. Rooms 1 and 3 also produce identical saves.

```lean
import Gamelib.Verification.Save
open Gamelib

def rooms : Gamelib.System Nat Unit Unit :=
  ⟨0, fun room _ => if room < 3 then some ⟨room + 1, []⟩ else none⟩

def canSave (room : Nat) := decide (0 < room)
def oneBit : SaveCodec Nat Nat := ⟨(· % 2), some⟩

#guard oneBit.findLoss rooms canSave [()] 2 == .found [(), ()]
#guard oneBit.diagnose 2 == some (.changed 0 0)
#guard oneBit.findCollision rooms canSave [()] 3 == .cutoff
#guard match oneBit.findCollisionIndexed rooms canSave [()] 4 with
  | .found left right =>
    let a := rooms.endpoint rooms.initial left
    let b := rooms.endpoint rooms.initial right
    (a == some 1 && b == some 3) || (a == some 3 && b == some 1)
  | _ => false

def full : SaveCodec Nat Nat := ⟨id, some⟩
#guard full.findLoss rooms canSave [()] 3 == .unreachable
```

`findLoss_sound` proves that a found path is shortest. `diagnose` returns the encoded data and either the changed state or an unreadable-data error. States outside `canSave` can still appear on the way to a checkpoint.

Both collision searches minimize the **sum** of the two path lengths. A limit of three in this example can reach any room individually. It takes four inputs in total to exhibit the collision. `findCollision_sound` and `findCollisionIndexed_sound` prove the same guarantees. The order of the paths and the choice among ties can differ.

- `findCollision` explores pairs of states and can stop at an early collision. It needs only equality on the stored representation. The number of pairs can grow quadratically.
- `findCollisionIndexed` also requires `Hashable` for the stored representation. It explores the single game graph through the limit and keeps one nearest state per encoding. The number of stored entries grows linearly with the number of discovered states. The checker replays the winning paths and uses the recorded depths to exclude a shorter collision.

Both searches compare encoded data only. An injective encoder can still have a faulty decoder, so check restoration too. If restoration already passes for every eligible state, `SaveCodec.injective` rules out collisions without running either search.

For all three searches, `.unreachable` covers paths over the supplied actions. `.cutoff` covers only paths within the limit. `.invalidCertificate` gives no guarantee. With all reachable enabled actions listed, `lossless_of_unreachable`, `injective_of_unreachable` and `injective_of_indexed_unreachable` extend the guarantees to all permitted reachable saves.

`Migration.convertSave` decodes the old data, upgrades the state and encodes the result in the target format. `Migration.resume_converted` proves that the new save supports the translated continuation when the migration is compatible and both codecs restore their respective states. The check covers data produced by the supplied encoder. Test corrupt files and external inputs separately.

## Check gameplay after a partial save

A save can omit a cache or a visual timer. Use `SaveCodec.findDrift` to test whether the omitted state changes later play. An `Observation` selects the state values and signals to compare. Its event function can omit an event with `[]` or translate one event into several.

Here a counter cycles through three phases. Saving resets the counter. The first game uses the counter only for display. The second also grants a reward on every third tick.

```lean
import Gamelib.Verification.Save
open Gamelib

def timer : Gamelib.System Nat Unit String :=
  ⟨0, fun n _ => some ⟨(n + 1) % 3, []⟩⟩

def rewards : Gamelib.System Nat Unit String :=
  ⟨0, fun n _ => some ⟨(n + 1) % 3, if n == 2 then ["reward"] else []⟩⟩

def reset : SaveCodec Nat Unit := ⟨fun _ => (), fun _ => some 0⟩
def view : Observation Nat String Unit String := ⟨fun _ => (), fun event => [event]⟩
def anywhere (_ : Nat) := true

def logCommands : List (SaveCodec.Command Unit) := [.input (), .reload, .input (), .input ()]
#guard reset.singleRepairs rewards anywhere view logCommands == [2]
#guard reset.repairRecord rewards anywhere view (· == 2) logCommands ==
  view.record (SaveCodec.reference rewards anywhere) logCommands
#guard reset.firstLoss rewards anywhere logCommands == some ⟨2, 1, .changed () 0⟩
#guard view.diagnose view (SaveCodec.reference rewards anywhere)
    (reset.withReload rewards anywhere) logCommands ==
  some (.step 4 (.input ()) (some ((), ["reward"])) (some ((), [])))

#guard reset.findLoss timer anywhere [()] 1 == .found [()]
#guard reset.findDrift timer anywhere view [()] 9 == .unreachable
#guard reset.findDrift rewards anywhere view [()] 3 == .cutoff
#guard match reset.findDrift rewards anywhere view [()] 4 with
  | .found path =>
    view.diagnose view (SaveCodec.reference rewards anywhere)
      (reset.withReload rewards anywhere) path ==
        some (.step 4 (.input ()) (some ((), ["reward"])) (some ((), [])))
  | _ => false
```

The reference game leaves the state unchanged at a permitted reload. The other game encodes and decodes its current state. Both reject reloads where saving is disabled. A failed decode rejects the reload in the second game. Each gameplay input and each reload costs one step, including consecutive reloads.

`Observation.record` collects the initial observation and a separate entry for each accepted input up to the first rejection. Each entry contains the resulting state projection and that step's ordered events. A difference in acceptance, event timing or a projected value distinguishes two runs. Both games rejecting the same input ends the comparison.

In `logCommands`, command two saves counter value 1 as `()` and restores 0. At command four only the reference game pays a reward. `SaveCodec.firstLoss` reports the first failed round trip on the supplied log, including the position, original state, stored data and restored state or decode failure. It stops at a rejected input or a disallowed reload. `findLoss` searches for a checkpoint across possible paths.

`record_eq_of_no_loss` proves that a log with no failed round trip preserves every observation. `loss_of_drift` places the first failed round trip at or before the first visible change. An earlier loss can be harmless, as in the timer example. The report alone cannot establish which reload caused a later change.

Use `singleRepairs` on a log with visible drift to find every reload that restores the entire observed record when corrected alone. Here the result `[2]` identifies the reload at command two. The check tries each reload through the first visible difference and compares the full log each time. An empty result means the original records agree or no single correction suffices.

To test several corrections together, pass `repairRecord` a predicate on one-based command positions. For example, `fun i => i == 2 || i == 5` restores the current state exactly at those reloads. Gameplay inputs and save permissions stay in effect. The result covers only the supplied log and observation.

`Observation.diagnose` compares a supplied path in one pass. It returns `none` for matching records, `.initial` for a difference at position zero or `.step` with the one-based input position, action and both outcomes. Inside a step, `none` means that side rejected the action.

`diagnose_first` proves that every shorter prefix agrees and every prefix reaching the reported position differs. `findDifference_diagnose` proves that a shortest witness ends at that position.

Use `Observation.findDifference` directly to compare two games with the same input type. Their internal state and event types can differ. `findDifference_sound` and `findDrift_sound` prove shortest distinguishing paths. A cutoff excludes differences through the supplied limit. An unreachable result covers every length over the supplied inputs. This guarantee depends on the projections. Include every value and event that matters to the player. A failed certificate gives no guarantee.

## Check saves across game versions

Use `Migration` when a release changes the state type, controls or events. Supply a loader for old states, translations for old actions and events, and a predicate for the progress a player must retain. The loader receives the modeled save state. Use [SaveCodec](#check-a-save-format-for-lost-progress) to check the stored representation.

This game records whether a player has unlocked a room. The update stores the unlock as a number. It accidentally removes the reset action. Loading a completed save still succeeds.

```lean
import Gamelib.Verification.Migration
open Gamelib

def oldGame : Gamelib.System Bool Bool String where
  initial := false
  step unlocked request :=
    if unlocked == request then none else some ⟨request, ["changed"]⟩

def patch : Gamelib.System Nat String String where
  initial := 0
  step room action :=
    if room == 0 && action == "unlock" then some ⟨1, ["changed"]⟩ else none

def upgrade : Migration Bool Bool String Nat String String where
  load unlocked := some unlocked.toNat
  action request := [if request then "unlock" else "reset"]
  event e := [e]
  preserves unlocked room := unlocked.toNat == room

#guard upgrade.findFailure oldGame patch [true, false] 0 == .cutoff
#guard upgrade.findFailure oldGame patch [true, false] 1 == .found [true]
#guard upgrade.diagnose oldGame patch [true, false] true == some (.rejected false)

def fixedGame : Gamelib.System Nat String String :=
  {patch with step := fun room action =>
    if room == 1 && action == "reset" then some ⟨0, ["changed"]⟩
    else patch.step room action}

example : upgrade.Compatible oldGame fixedGame := by
  apply upgrade.compatible_of_unreachable oldGame fixedGame
    (actions := [true, false]) (limit := 1)
  · native_decide
  · intro _ _ a _ _
    cases a <;> simp
```

`findFailure` returns a shortest old input sequence reaching a failing save. The depth limit counts inputs to reach the save. At depth zero, the checker already tries every listed action from the initial save. A cutoff excludes failures through the limit. An unreachable result covers all depths over the supplied actions. A failed certificate gives no guarantee.

`diagnose` first checks whether the save loads and passes `preserves`. For each enabled old action it runs the translated input sequence from the loaded state. The resulting state must equal the conversion of the old successor. Events must match the translated list in order. The check allows new actions and ignores inputs the old game rejected. A translation can emit zero, one or several actions or events. Intermediate states within a translated action can differ.

With full action coverage, `compatible_of_unreachable` establishes compatibility for all reachable saves. `Migration.resume` extends that guarantee to any accepted continuation. The proof concerns the conversion and progress checks you supplied. Include every field whose loss would matter to players.

For two releases, `first.thenUpgrade second` composes the loaders, translations and progress checks. `compatible_chain` requires the first loader to produce states reachable in the intermediate game. `compatible_chain_initial` derives that condition when the first upgrade maps the initial state to the intermediate game's initial state.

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
def goal := [(ore,1),(tool,1),(bar,1)]
#guard Exchange.plan [smelt,salvage] stock goal 2 == .cutoff
#guard Exchange.plan [smelt,salvage] stock goal 3 == .found [smelt,salvage,smelt]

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

Use `Exchange.requiredFor goal steps` when the player must keep specific items after the last step. To find the steps, call `Exchange.plan rules stock goal limit`. The first smelt uses all three ore. Salvaging the bar gives four ore, so the second smelt leaves one ore alongside the tool and bar.

`Exchange.plan_spec` proves that a returned plan uses the fewest recipes. The search works backwards from the combined goal, adding duplicate quantities. At each depth it can discard a sequence if another needs no more opening stock of any kind. If no new requirements survive and no plan fits the stock, `.unreachable` rules out every length. A `.cutoff` rules out plans up to and including the recipe limit. The limit counts recipe applications, so a single depth can still contain many competing inventories.

### Find the smallest grants that unlock crafting

A player has two ore. Smelting a bar costs three ore and requires a reusable tool. The designer can grant one ore and one tool, or give the player a bar directly.

```lean
import Gamelib.Verification.Production
open Gamelib

def smelt : Exchange String :=
  ⟨[("ore",3),("tool",1)],[("bar",1),("tool",1)]⟩

def grants := Exchange.supplies [smelt] (Exchange.amount [("ore",2)]) [("bar",1)] 1
#guard grants.length == 2
#guard grants.any fun x => x.extra == [("bar",1)] && x.steps.isEmpty

def budget := Exchange.amount [("ore",1),("tool",1)]
#guard (grants.filter (·.fits budget)).map (·.steps) == [[smelt]]
#guard !(grants.any (·.fits (Exchange.amount [("ore",10)])))
```

`Exchange.supplies` returns one recipe sequence per minimal grant. A grant is minimal if reducing any quantity makes the goal impossible within the step limit unless another quantity increases. The sequence can be longer than the shortest one. When the player already has a feasible route, the only grant is empty.

`supplies_sound` proves that each sequence works. `supplies_cover` proves that every feasible grant covers a returned grant, and `supplies_pairwise` rules out duplicates and dominated grants. `supplies_minimal` proves that a feasible grant bounded by a returned grant must equal it in every kind. `supplies_fit_iff` lets you test many budgets against the same list. Set a kind's budget to zero to exclude it.

For other design tradeoffs, pass a reflexive, transitive comparison to `Pareto.frontier`. It keeps incomparable choices in input order and retains the last of several equivalent choices.

### Trade off grants against crafting steps

Use `Exchange.supplyFrontier` when a faster route can justify a larger grant. A player can gather one token per action and spend two tokens on a pass. With no starting inventory, granting one token saves one action.

```lean
import Gamelib.Verification.Production
open Gamelib

def gather : Exchange String := ⟨[],[("token",1)]⟩
def redeem : Exchange String := ⟨[("token",2)],[("pass",1)]⟩
def routes := Exchange.supplyFrontier [gather,redeem] (fun _ => 0) [("pass",1)] 3

def fits (tokens actions : Nat) :=
  routes.any fun x =>
    x.fits (Exchange.amount [("token",tokens)]) && x.steps.length ≤ actions

#guard !fits 0 2
#guard fits 0 3
#guard fits 1 2
#guard fits 2 1
#guard routes.any fun x => x.extra == [("token",1)] && x.steps == [gather,redeem]
```

The list also includes the zero-action grant of a pass. The token-only budget in `fits` excludes it. Each retained sequence is shortest for its grant. Reducing any quantity or the step count requires increasing another quantity or the step count (`supplyFrontier_minimal`).

`supplyFrontier_fit_iff` proves the budget check for any action limit up to the original search limit. Each recipe counts as one action, even when recipes have different durations. Use `supplies` if only the grant matters. It can discard earlier routes as soon as a later route needs fewer resources.

### Compare crafting time with recipe count

A workshop can turn a log into a chair in nine ticks. Cutting the log into boards and assembling them takes two ticks per step. With a nine-tick deadline the direct recipe takes the fewest actions. The two-step route finishes first.

```lean
import Gamelib.Verification.RecipeCost
open Gamelib

def direct : Exchange String := ⟨[("log",1)],[("chair",1)]⟩
def cut : Exchange String := ⟨[("log",1)],[("boards",1)]⟩
def assemble : Exchange String := ⟨[("boards",1)],[("chair",1)]⟩
def recipes := [direct,cut,assemble]
def stock := Exchange.amount [("log",1)]
def goal := [("chair",1)]
def ticks (e : Exchange String) := if e == direct then 9 else 2

#guard Exchange.planWithin recipes stock goal ticks 9 2 == .found [direct]
#guard Exchange.planWithin recipes stock goal ticks 4 2 == .found [cut,assemble]
#guard Exchange.planWithin recipes stock goal ticks 4 1 == .cutoff
#guard Exchange.leastCost recipes stock goal ticks 2 == some [cut,assemble]
#guard Exchange.totalCost ticks [cut,assemble] == 4
```

Use a fixed natural number per recipe for time, stamina or fees. Zero is allowed. Costs add across sequential actions. Identical exchanges share a price. Model a resource that recipes can replenish as an inventory kind.

- `planWithin` minimizes actions under an inclusive cost budget. The last argument limits the number of actions searched. Under the given budget, `.unreachable` rules out every length and `.cutoff` rules out lengths through the limit (`planWithin_spec`).
- `leastCost` minimizes cost through the action limit. Equal costs can yield different lengths. `none` excludes all routes within the limit (`leastCost_spec`).
- `leastCost_global` extends the cost guarantee to every length when the returned cost is at most `(limit + 1) * minimum` and each recipe costs at least `minimum`. Here, every route with three or more actions costs at least six ticks, so four is the global minimum.

### Check for unlimited production

`Exchange.audit` assumes every recipe remains available whenever its costs are affordable. Model one-use rights and limited stock as additional resources. Include the initial inventory in the search budget. The search skips inventories covered by an earlier one with at least as much of every relevant kind.

- `.growth kind setup cycle` gives a funded sequence. `grows_sound` gives the quantities after any number of repetitions. `audit_unbounded` proves that the chosen kind can exceed any proposed cap.
- `.bounded upper` gives per-kind bounds for all sequences. `audit_bounded` also covers kinds absent from every recipe.
- `.stateLimit` means the search needed another inventory. `.invalidCertificate` means the independent check failed. Both leave the result undecided.

## Check assets and controls

- Use `Assembly.appearance` after checking `Assembly.issues`. It follows a mounting path and compares the material and color on the same part.
- Define persistent music and effects in `Presentation.active` and one-shot animations in `cues`. The contract expects stops in old list order, starts in new list order, then one-shot events. Shared tracks continue. It checks asset and channel bindings on both sides. Use `Presentation.missingCues` to check required channels across declared transitions, including edges outside a test run. Use `System.breach` to locate the first missing stop or cue.
- Supply a widget ID, control, point and action to `Panel.diagnose`. A disabled overlay can block another widget. `diagnose_sound` connects a passing probe to the real input binding. Use `Panel.accessible` to search for a state where a required target fails.
- Use `Panel.unnamed` for blank labels and `Panel.focusAudit` for keyboard or controller routes. The audit respects first-match priority before excluding edges through hidden or disabled widgets. These checks cover the supplied probes, labels and focus graph. They leave screen reader behavior and rendered contrast for separate tests.

## Check opaque sRGB colors

Use `SRGB.contrast` for two opaque 8-bit sRGB colors. At a minimum ratio of 4.5, changing all three channels by one can change the result.

```lean
import Gamelib.Interaction.SRGB
open Gamelib

def white : RGB := ⟨255,255,255⟩
def gray (v : UInt8) : RGB := ⟨v,v,v⟩

#guard SRGB.contrast (gray 118) white (9/2) == .pass
#guard SRGB.contrast (gray 119) white (9/2) == .fail
#guard SRGB.contrast (gray 118) white (9/2) 2 == .uncertain
```

The last argument controls precision and defaults to 24 bisections. The [sRGB conversion in the W3C contrast definition](https://www.w3.org/WAI/WCAG22/Understanding/contrast-minimum.html) raises a normalized value to the power 2.4. `SRGB.channel` bounds that result by comparing fifth powers against a twelfth power. `channel_spec` proves both bounds, and `luminance_width` bounds the width of the weighted interval by `1 / 2^iterations`.

`SRGB.contrast_spec` proves that a pass or failure holds for every pair of rational luminances inside the computed intervals. Increase the iteration count if the result is `.uncertain`. An exact boundary may remain unresolved. A threshold below one returns `.invalid`. For a translucent backplate, use the linear-light model below.

## Repair a shared UI palette

A menu uses the same text color on idle and focused buttons. The existing gray fails on both white backgrounds. Recoloring the text once fixes both states. Changing both backgrounds would take two edits.

```lean
import Gamelib.Interaction.Palette
open Gamelib

inductive Role where
  | text | idle | focused
  deriving DecidableEq, Repr

open Role

def white : RGB := ⟨255,255,255⟩
def black : RGB := ⟨0,0,0⟩
def gray : RGB := ⟨119,119,119⟩

def menu : Palette Role where
  pairs := [(text,idle,9/2),(text,focused,9/2)]
  original := fun role => if role == text then gray else white
  choices := fun role => if role == text then [gray,black] else [white,black]

#guard (menu.issues menu.original).length == 2
#guard match menu.repair with
  | some xs => menu.changed xs == [text] && menu.resolve xs text == black &&
      (menu.issues (menu.resolve xs)).isEmpty
  | none => false
```

Each requirement gives two roles and an inclusive minimum contrast ratio. Reuse a role to share one color across widgets or states. Include the original color in its choices to allow keeping it, or supply only that color to lock it. Roles absent from all pairs keep their original colors.

`Palette.issues` reports each failed, unresolved or invalid comparison in declaration order. `repair` selects only definite passes at the configured precision. A result of `none` excludes every assignment with definite passes among the supplied choices. Increasing `iterations` can resolve uncertain comparisons. Empty candidate lists for referenced roles and invalid thresholds also prevent a solution.

`repair_spec` proves that the chosen assignment minimizes the number of changed roles. Equal-cost assignments can differ in hue. `repair_contrast` proves that the resolved colors satisfy each declared comparison throughout their computed luminance bounds. The search can grow exponentially with the number of roles.

### Isolate conflicting palette requirements

Three roles must contrast with one another, but only black and white are available. Each pair works alone. All three pairs together require a third color. A separate caption requirement plays no part in the conflict.

```lean
import Gamelib.Interaction.Palette
open Gamelib

def triangle : Palette String where
  pairs := [("caption","sky",3),("text","fill",3),
            ("fill","outline",3),("outline","text",3)]
  original := fun _ => ⟨0,0,0⟩
  choices := fun _ => [⟨0,0,0⟩,⟨255,255,255⟩]

#guard triangle.diagnose == .conflict
  [("text","fill",3),("fill","outline",3),("outline","text",3)]
```

`Palette.diagnose` checks for an invalid ratio first, then an empty candidate list for a referenced role. It returns the first such pair or role in declaration order. Otherwise it reports one of three outcomes.

- `.ready xs` gives a minimum-edit selection with definite passes.
- `.uncertain xs` gives a provisional assignment. No selection has definite passes for every pair. Inspect `p.issues (p.resolve xs)` and increase `iterations` before using it.
- `.conflict core` gives a subsequence that remains impossible even if every uncertain comparison is allowed. Removing any one requirement from the core admits an assignment under that same assumption. Other independent conflicts may remain in the full palette.

`Palette.diagnose_spec` proves these assignment and conflict properties. Input order can affect which conflict appears. The core is minimal under deletion and may be longer than another conflict.

## Check HUD contrast over a changing scene

A caption can disappear during a fade even if it passes at both ends. For opaque text, the worst background in a closed luminance interval is the point closest to the text luminance. `Contrast.passes_iff` proves that checking this point covers every rational luminance in the interval.

```lean
import Gamelib.Interaction.Contrast
open Gamelib

def caption : Contrast := ⟨1,0,1,9/2⟩
#guard !caption.passes
#guard caption.firstOpacity 0 [0,4/5,49/60,1] == some (49/60)

def hud : Panel String Bool Unit Unit where
  viewport := ⟨0,0,800,600⟩
  widgets := [{id := "caption",frame := ⟨100,480,600,80⟩,handle := fun _ _ => none}]

def style (backplate : Bool) (_ : String) :=
  if backplate then caption.overlay 0 (49/60) else some caption

#guard hud.contrastIssues style false == [.low "caption" 1 1 (9/2)]
#guard (hud.readable style).test true
```

The four inputs are foreground luminance, darkest scene, brightest scene and minimum ratio. White text over a black backplate at opacity `49/60` reaches exactly `4.5` against the brightest scene. `firstOpacity` tries the supplied choices in order and skips invalid values. Supply ascending choices for the smallest passing value on that list.

`Contrast.ratio` and `RGB.relativeLuminance` use the [W3C contrast and luminance formulas](https://www.w3.org/WAI/WCAG22/Understanding/contrast-minimum.html). Supply a decoder from bytes to linear-light channels in the sRGB primaries. Dividing by 255 works only for bytes already in linear light. The ratio comparison uses exact fractions without rounding. Choose a threshold for each control.

`Panel.contrastIssues` reports missing styles, invalid ranges and low ratios for all visible widgets, including disabled ones. A low-ratio issue carries the widget ID, worst background, actual ratio and threshold. Use `Panel.readable` with `System.violation` to find actions that expose a failing state.

`Contrast.overlay_passes` covers a uniform panel composited in linear light over the declared scene range. Check the range against rendered frames, especially with post-processing, translucent text or a different blending space.

## Find ambiguous controls after translation

A translation table can pass its own checks while two controls acquire the same name after substitution. Use `LabelPlan.audit` on the controls a player needs to distinguish together. Use `findFailure` to search a panel's visible, enabled widgets in focus order.

Here two save slots have distinct names until the second slot displays the first slot's number. Only the French labels collide.

```lean
import Gamelib.Interaction.Labels
import Gamelib.Presentation.Localization
open Gamelib

def messages : Localization String Nat Unit where
  locales := ["en", "fr"]
  keys := [0, 1]
  parameters := fun _ => [()]
  entries := [
    (("en", 0), [.literal "Open ", .slot ()]),
    (("en", 1), [.literal "Resume ", .slot ()]),
    (("fr", 0), [.literal "Charger ", .slot ()]),
    (("fr", 1), [.literal "Charger ", .slot ()])]

def labels : LabelPlan Bool Nat String (TextError Unit) :=
  let table := messages.prepare
  { locales := messages.locales
    render := fun copied locale widget =>
      let number := if copied || widget == 0 then "1" else "2"
      table.render locale widget (fun _ => some number) String.length 9 }

def panel : Panel Nat Bool Unit Unit where
  viewport := ⟨0, 0, 200, 40⟩
  widgets := [
    { id := 0, frame := ⟨0, 0, 90, 40⟩, handle := fun _ _ => some () },
    { id := 1, frame := ⟨100, 0, 90, 40⟩, handle := fun _ _ => some () }]

def game : Gamelib.System Bool Bool Unit :=
  ⟨false, fun _ copy => some ⟨copy, []⟩⟩

#guard messages.issues == []
#guard labels.audit false (panel.focusOrder false) == []
#guard labels.findFailure panel game [false, true] 1 == .found [true]
#guard labels.audit true (panel.focusOrder true) ==
  [.collision "fr" 0 1 "Charger 1"]
```

The default comparison trims ASCII whitespace and preserves case. Supply `normalize` for locale-specific comparisons. A blank normalized name gives `.blank`. A rendering failure gives `.invalid` with the original error. An empty locale list gives `.noLocales`. Repeated IDs count as separate occurrences. `collision_iff` proves that both controls in each reported pair have the same nonblank normalized name.

`passes` stops at the first error. `audit_iff` and `passes_iff` prove that both checks accept the same screens. `findFailure_sound` gives a shortest failing path over the supplied actions. A cutoff excludes failures only through the input limit. With complete action coverage, `valid_reachable` extends an unreachable result to every reachable screen.

The comparison uses the supplied strings and metric. It cannot detect similar pronunciation or visual overlap. For controls in separate groups where repeated names are intentional, call `audit` once per group.

## Check a playback log

Use `Playback.transition before after cues` to generate stops, starts and one-shot commands from two lists of persistent tracks. `Playback.run_transition` proves that duplicate-free lists produce the requested final tracks even if the initial tracks appear in a different order.

Use `Playback.run` to find the first repeated start or inactive stop. Event positions start at 1 and count one-shot cues. Use `Playback.audit` when you also know which tracks should remain active. It rejects duplicate initial tracks before reading the log and duplicate target tracks after a successful run.

```lean
import Gamelib.Presentation.Playback
open Gamelib

def rain : Track String Nat := ⟨"particles", 7⟩
def wind : Track String Nat := ⟨"music", 8⟩
def chime : Track String Nat := ⟨"sound", 9⟩

#guard Playback.audit [rain, wind] [wind] [.once chime] ==
  some (.mismatch [] [rain])
#guard Playback.audit [rain, wind] [wind] [.once chime, .stop rain] == none
#guard Playback.audit [rain] [] [.stop rain, .once chime, .stop rain] ==
  some (.inactive 3 rain)
```

`.mismatch missing unexpected` lists missing tracks in target order and unexpected tracks in playback order, with the newest starts first. `Playback.audit_iff` proves that an audit passes exactly when the run succeeds and its result is a permutation of the target. One-shot cues leave persistent tracks unchanged. Import `Gamelib.Presentation.Lifecycle` to use `Presentation.contract` to check the catalog, exact command order and required cues at each step.

Given unique initial tracks, `Presentation.monitor_audit` proves that a trace accepted by `System.monitor` with the presentation contract passes the playback audit. If that contract holds for every step, `Presentation.contract_replay` covers every successful replay.

## Measure peak load during playback

Two music changes can leave the same track playing but need different numbers of voices. Assign each track a cost. Use zero for channels outside the budget.

```lean
import Gamelib.Presentation.Playback
open Gamelib

def oldTheme : Track String Nat := ⟨"music", 1⟩
def newTheme : Track String Nat := ⟨"music", 2⟩
def voices (t : Track String Nat) := if t.channel == "music" then 1 else 0

#guard (Playback.peak voices [oldTheme] [.start newTheme, .stop oldTheme]).toOption ==
  some ⟨1, 2⟩
#guard (Playback.peak voices [oldTheme] [.stop oldTheme, .start newTheme]).toOption ==
  some ⟨0, 1⟩
```

`Playback.peak` returns the first index with the highest load. Index 0 measures the initial tracks. Later indices count commands. The first log needs two voices at command 1. The second needs only one. An invalid command anywhere in the log returns the same error as `Playback.run`.

A one-shot cue adds its cost only at its own command, even if the same track is already playing. For clips with start and end times, use [Capacity.peak](Modeling.md#limit-overlapping-sounds-and-effects).

`Playback.peak_sound` proves the reported index reaches the maximum first. `Playback.peak_le_iff` proves that comparing the peak with a budget covers every prefix, including the empty one.

## Find the heaviest reachable transition

Use `System.stepPeak` when two actions can leave the game in the same state but consume different resources. Give it an initial measurement, a function of the source state, action and actual output, the available inputs and an action limit. The limit includes the action being measured.

In this scene, input `true` briefly plays a second track. Both inputs leave the original track playing. Checking just the final state would count one voice every time.

```lean
import Gamelib.Presentation.Lifecycle
import Gamelib.Verification.Branch
open Gamelib

def theme : Track String Nat := ⟨"music", 1⟩
def layer : Track String Nat := ⟨"music", 2⟩
def scene : Presentation Unit Bool String Nat where
  catalog := ⟨[(1, ["music"]), (2, ["music"])]⟩
  active := fun _ => [theme]

def game : Gamelib.System Unit Bool (Playback String Nat) where
  initial := ()
  step _ extra := some ⟨(), if extra then [.start layer, .stop layer] else []⟩

def voices (t : Track String Nat) := if t.channel == "music" then 1 else 0
def search := game.stepPeak (scene.stateLoad voices game.initial) (scene.stepLoad voices)

#guard search [false, true] 0 == .throughLimit (.valid 1) []
#guard search [false, true] 1 == .exact (.valid 2) [true]
#guard search [false] 1 == .exact (.valid 1) []

#guard match search [false, true] 1 with
  | .exact _ path =>
    match scene.explainLoad game voices path with
    | some (.ok snap) =>
      snap.peak == ⟨1, 2⟩ && snap.active == [layer, theme] &&
        snap.command == some (.start layer)
    | _ => false
  | _ => false
```

`Presentation.stepLoad` checks the emitted commands against the persistent tracks at both ends. A playback error or a mismatch scores `.invalid`, which outranks every numeric load. Pass the witness path to `Presentation.explainLoad`. It inspects the last transition of an accepted path. An empty path checks the initial tracks.

- `some (.ok snap)` gives the earliest peak within that transition, its persistent tracks and the command at that index. A one-shot cue contributes to the load through `snap.command`. It leaves `snap.active` unchanged. Index 0 has no command.
- `some (.error issue)` gives the playback error from `Playback.audit`.
- `none` means the game rejected an input on the path.

Use `Playback.explain` directly for a supplied log and `Presentation.contract` for catalog bindings and exact cue order. For other transition scores, `System.inspectLast` runs the setup without retaining its signals. `System.stepScore_iff_inspectLast` connects the result to the search score for paths over the supplied actions.

The search keeps a separate entry for each reachable pair of game state and last score. Choose a total order for the scores. `System.stepPeak_sound` proves that the reported path is a shortest witness. An `.exact` result bounds every accepted path over the supplied inputs. A `.throughLimit` result bounds paths up to the limit. An `.invalidCertificate` result gives no bound.

If the inputs cover all enabled actions at reachable states, `System.stepPeak_le` extends an exact bound to every reachable transition. For playback, `Playback.load_le_iff` turns a numeric bound into a successful audit and a bound on every command prefix.

## Rebind controls across contexts

A game can share a button between jump and menu confirmation because the two actions run in different contexts. Pause needs one button that works in both. Give each required control a `Keymap.Slot` with its contexts, action and allowed keys. For a second binding to the same action, add another slot.

```lean
import Gamelib.Interaction.Rebinding
open Gamelib Gamelib.Keymap

def controls : List (Slot String String String) := [
  ⟨["play"], "jump", ["A", "B"]⟩,
  ⟨["menu"], "confirm", ["A", "B"]⟩,
  ⟨["play", "menu"], "pause", ["A", "B"]⟩]

def saved : List (Entry String String String) := [
  ⟨["play"], "A", "jump"⟩,
  ⟨["menu"], "A", "confirm"⟩,
  ⟨["play", "menu"], "B", "pause"⟩]

#guard conflicts saved == []
#guard missing controls (binding saved) == []

def keepKeys : List (Request String) :=
  [⟨0, "A", 1⟩, ⟨1, "A", 2⟩, ⟨2, "B", 1⟩]

#guard match rebind controls [⟨2, "A", 0⟩] keepKeys with
  | .assigned entries displaced cost =>
    let input := binding entries
    input.resolve "play" "B" == some "jump" &&
      input.resolve "menu" "B" == some "confirm" &&
      input.resolve "menu" "A" == some "pause" &&
      displaced == keepKeys && cost == 4
  | _ => false
```

Each request names a zero-based slot, key and weight. The lock moves pause to A. Jump and confirm must both move to B. Locks ignore weight. Each displaced preference adds its weight to the total. Use equal weights and one preference per saved slot to minimize the number of changes. An out-of-range request gives `.invalidRow`. An empty choice list or incompatible locks give `.impossible`.

For imported settings, `conflicts` lists ambiguous context and key pairs. Use `owners` to see the entries involved. `binding` returns no action for an unbound or ambiguous key. `missing` checks any `Binding` for slots that lack a single working key across all listed contexts. Include a context for each combination of screens that can handle input together. Keys can represent complete chords if the caller supplies a type with equality for those chords.

`rebind_sound` proves minimum penalty among assignments that satisfy all locks. `rebind_resolves` proves that each required slot gets a working key in every listed context. The solver searches combinations of keys and can take exponential time when many slots compete for the same controls.

## Reduce the number of physical controls

A player can reach Tab and Escape separately or use a shared switch. The switch opens the menu during play and closes it while the menu is visible. Each key costs one unit regardless of how many contexts use it.

```lean
import Gamelib.Interaction.Keymap
open Gamelib Gamelib.Keymap

def menu : Gamelib.System Bool String String where
  initial := false
  step visible action :=
    if action == (if visible then "close" else "open") then some ⟨!visible,[action]⟩ else none

def controls : List (Slot Bool String String) :=
  [⟨[false],"open",["Tab","Switch"]⟩,⟨[true],"close",["Esc","Switch"]⟩]

def available := ["Tab","Esc","Switch"]

#guard match compact controls [] available (fun _ => 1) with
  | some (entries,keys,total) =>
    keys == ["Switch"] && total == 1 &&
      (Binding.direct.remap (binding entries) menu id keys ["open","close"]).toOption ==
        some ["Switch","Switch"]
  | none => false

#guard (compact controls [] available (fun k => if k == "Switch" then 3 else 1)).map Prod.snd ==
  some (["Tab","Esc"],2)
#guard (compact controls [⟨0,"Tab",1⟩] ["Switch"] (fun _ => 1)).isNone
```

Pass the controls the player can reach as `available`. For a weighted layout, give less accessible keys higher costs. The result contains the entries, the distinct keys they use in availability order and the total cost. Repeating a key in the input does not increase its cost. A missing choice, an invalid lock or a conflict that prevents filling all slots gives `none`.

`compact_spec` proves minimum cost under the supplied locks. With unit costs, `compact_fewest` proves minimum key count. The search ignores keys outside the slot choices and can take exponential time in the remaining keys and slots.

`compact_resolves` proves that each slot has one allowed key that works across all its contexts. `compact_covers` extends this guarantee to every enabled action if the slots cover all reachable game states. The check treats each key as a single input. It does not measure the effort of repeated presses or simultaneous holds.

## Replay the same actions after rebinding

Use `Binding.remap` to migrate a recorded input sequence between devices or control layouts. Supply a function that reads the current input context from the game state. The converter checks the source input and the game step, then chooses the first target key that triggers the same action. The context can change after every input.

Here the controller uses A to open and close a menu. The keyboard uses separate keys. The game state also serves as the input context, so the context function is `id`.

```lean
import Gamelib.Interaction.Remap
open Gamelib

def menu : Gamelib.System Bool String String where
  initial := false
  step visible action :=
    if action == (if visible then "close" else "open") then
      some ⟨!visible, [action]⟩
    else none

def pad : Binding Bool String String :=
  ⟨fun visible key =>
    if key == "A" then some (if visible then "close" else "open") else none⟩

def keyboard : Binding Bool String String :=
  ⟨fun visible key => match visible, key with
    | false, "Tab" => some "open"
    | true, "Esc" => some "close"
    | _, _ => none⟩

#guard (pad.remap keyboard menu id ["Tab", "Esc"] ["A", "A"]).toOption ==
  some ["Tab", "Esc"]

#guard match pad.remap keyboard menu id ["Tab"] ["A", "A"] with
  | .error (.unavailable 2 true "close") => true
  | _ => false

#guard match (keyboard.controller menu id).replay ["Tab", "Esc"] with
  | some out => !out.state && out.signals == ["open", "close"]
  | none => false
```

Import `Gamelib.Interaction.Keymap` to combine the converter with `Keymap.binding` and `Keymap.rebind_covers`. For a recorded action sequence, use `Binding.direct` as the source. Each input must represent one action. Represent a chord as a single input if the game resolves it in one step.

Failures include the one-based input index and the state before that input. `.unmapped` identifies an unresolved source key. `.disabled` means the game rejected the source action. `.unavailable` means no listed target key triggers that action in the current context.

`Binding.remap_iff` proves that conversion succeeds exactly when a sequence over the supplied keys can replay the same actions. `Binding.remap_replay` proves that both controllers produce the same final state and ordered signals. If every enabled action at every reachable state has a declared slot in its context, `Keymap.rebind_covers` and `Binding.remap_of_covers` guarantee conversion of every accepted recording after a successful rebind. Supply `entries.map Keymap.Entry.key` as the target keys.

## Minimize effort across a replay

A player can advance dialogue with B or C and confirm only with A. Repeated presses of the same button are forbidden. Choose the cheaper sequence for the entire recording.

```lean
import Gamelib.Interaction.Remap
open Gamelib

def dialogue : Gamelib.System Unit String String :=
  ⟨(), fun _ action => some ⟨(),[action]⟩⟩
def buttons : Binding Unit String String :=
  ⟨fun _ key => match key with
    | "A" => some "confirm"
    | "B" | "C" => some "advance"
    | _ => none⟩

def effort (previous : Option String) (key : String) : Option Nat :=
  match previous with
  | none => some (if key == "C" then 2 else 1)
  | some prior => if prior == key then none else some (if prior == "B" then 5 else 1)

def translate := Binding.direct.remapCheapest buttons dialogue id ["A","B","C"] effort
#guard translate ["advance","confirm"] == some (["C","A"],3)
#guard translate ["confirm","confirm"] == none
#guard translate [] == some ([],0)
```

The first press costs 1 on B and 2 on C. Moving to A costs 5 from B and 1 from C. The minimum total is 3. A previous key of `none` marks the first press. Returning `none` from the cost function forbids that press. Here the player cannot confirm twice in a row.

`remapCheapest_spec` proves minimum cost among recordings over the supplied keys that execute the same actions in the same states. `remapCheapest_replay` proves equal final states and ordered signals. When translation fails, run `remap` to check for a rejected action or missing key. If ordinary translation succeeds, the cost function has ruled out every translation.

The cost function sees only the previous and current target keys. It cannot measure hold duration or cumulative fatigue. For a recording of length `n` and `k` target keys, the algorithm compares at most `k²` adjacent choices per step. It stores the best continuation for each choice and favors earlier keys on ties. `Assignment.cheapestPath` applies the same search to arbitrary rows of choices.

## Find actions blocked by input restrictions

Two buttons advance dialogue, but only one confirms. A player who cannot press the same button twice in a row can keep advancing by alternating buttons. Two consecutive confirmations expose a gap.

```lean
import Gamelib.Interaction.Policy
open Gamelib

def dialogue : Gamelib.System Unit String Unit :=
  ⟨(),fun _ _ => some ⟨(),[]⟩⟩

def buttons : Binding Unit String String :=
  ⟨fun _ k => match k with
    | "A" | "B" => some "advance"
    | "C" => some "confirm"
    | _ => none⟩

def press (previous : Option String) (key : String) : Option Nat :=
  if previous == some key then none else some 1

def search (policy : Gamelib.System (Option String) String Empty) :=
  Binding.direct.findPolicyGap buttons dialogue id ["A","B","C"] policy

#guard search (Binding.transitionPolicy press) ["advance"] 3 == .unreachable
#guard search (Binding.transitionPolicy press) ["advance","confirm"] 2 ==
  .found ["confirm","confirm"]
#guard Binding.direct.findPolicyGap buttons dialogue id ["A","B","C"]
  (Binding.effortPolicy press 2) ["advance"] 3 == .found ["advance","advance","advance"]
```

`transitionPolicy` checks whether each press is allowed. `effortPolicy` also charges the first press and every transition against an inclusive total budget. `canFollow_transitions` and `canFollow_effort` connect these checks to [minimum-cost conversion](#minimize-effort-across-a-replay).

For other restrictions, supply a `System` whose state records the necessary input history and whose step rejects a forbidden key. Policy signals do not affect the game. The search tracks every policy state reachable by translating the prefix. It discards a source input if the game rejects it. Many possible policy states can make this search expensive.

`findPolicyGap_sound` proves that a found path is a shortest accepted source recording with no permitted translation. A cutoff rules out gaps through the supplied depth. An invalid certificate leaves the question open. With `.unreachable`, `replay_of_no_policy_gap` guarantees a translation for every accepted recording over the supplied inputs. Different recordings may need different translations of a shared prefix. This guarantee assumes the full recording is available when choosing keys.

## Choose controls during live play

A recording can have several translations. During live play the controller must choose a key before it sees the next action. Use `Binding.live` to build a response game over pairs of game and input policy states.

Here A and B both advance a line. A leaves the switch interface locked, so a later confirmation could fail. B leaves both actions available.

```lean
import Gamelib.Interaction.Policy
open Gamelib

def dialogue : Gamelib.System Unit String Unit :=
  ⟨(),fun _ _ => some ⟨(),[]⟩⟩

def buttons : Binding Unit String String :=
  ⟨fun _ k => match k with
    | "A" | "B" => some "advance"
    | "C" => some "confirm"
    | _ => none⟩

def controls : Gamelib.System Bool String Unit :=
  ⟨false, fun locked key => if locked then none else some ⟨key == "A",[]⟩⟩

def live := Binding.direct.live buttons dialogue id ["A","B","C"] controls ["advance","confirm"]
def start := (dialogue.initial,controls.initial)

#guard match live.synthesize start 0 with
  | .ready region =>
    live.reply region start "advance" == some ("B",start) &&
    live.respond region start ["advance","confirm"] == some (["B","C"],start)
  | _ => false

-- You can also supply a state list directly.
def states := [((),false),((),true)]
def safe := live.region states

#guard live.closed states
#guard safe == [((),false)]
#guard live.reply safe ((),false) "advance" == some ("B",((),false))
#guard live.respond safe ((),false) ["advance","confirm"] == some (["B","C"],((),false))
```

Run `synthesize` once from the initial state pair. Its limit counts input and response rounds. At depth zero this example already has a solution. Both B and C return to the initial state, so the controller can avoid the unexplored locked state indefinitely.

| Result | What the search established |
|---|---|
| `.ready region` | Every listed, enabled input has a response that stays inside the region. The guarantee holds for recordings of any length. |
| `.impossible` | No safe invariant contains the initial state, even allowing every valid transition to an unexplored state. |
| `.cutoff` | Success depends on whether responses can continue outside the explored states. Increase the limit to investigate. |

`ResponseGame.synthesize_spec` proves these cases. `cutoff_not_closed` proves that a cutoff requires a transition outside the explored states. `Binding.synthesized_replay` connects a ready region to the original game and policy. Each search round considers every listed input and target key, so a large control set can be expensive.

For a ready result, pass the region, current pair and current input to `reply`. Use the returned key and retain the returned pair for the next call. The first key in list order that keeps the pair in the region wins. An unlisted input, a disabled action or a state outside the region gives `none`.

If you already have a list of states, compute `region` directly and check that the initial pair belongs to it. `ResponseGame.region_safe` proves that each listed, enabled input has a response in the region. States with no enabled inputs qualify automatically. `mem_region_iff` proves that the region contains every safe subset of the supplied states. If the initial pair is absent from the region, check that it was included in the supplied states and that `closed` passes on that list. Under those conditions `closed_region_iff` rules out any safe invariant containing the initial pair. With an incomplete list, a missing successor can hide a valid response.

`Binding.live_replay` proves that the responses preserve the source actions, final game state and ordered signals while obeying the policy. `ResponseGame.respond_append` proves that appending inputs cannot change the keys already chosen. These guarantees cover the listed source inputs. They assume the controller knows the current game and policy states.

## Explain why live controls fail

A player must choose the left or right branch before seeing the next prompt. Each choice prepares only one follow-up. A fixed recording tells the player which branch to prepare. A live controller must handle either prompt.

```lean
import Gamelib.Verification.Response
open Gamelib

inductive Screen where
  | start | left | right
  deriving DecidableEq, Hashable

def prompts : ResponseGame Screen String Bool where
  inputs := ["prepare","left","right"]
  keys := [false,true]
  enabled s i := if s == .start then i == "prepare" else i != "prepare"
  step s i k :=
    match s, i with
    | .start, "prepare" => some (if k then .right else .left)
    | .left, "left" | .right, "right" => some .start
    | _, _ => none

#guard prompts.synthesize .start 0 == .cutoff
#guard prompts.synthesize .start 1 == .impossible

def table := prompts.challenges (prompts.explored .start 1)
def challenge (s : Screen) :=
  (table.find? (·.state == s)).map fun c => (c.input,c.rounds)

#guard challenge .start == some ("prepare",2)
#guard challenge .left == some ("right",1)
#guard challenge .right == some ("left",1)
```

Read the row for the initial state and supply its input. After a legal response, look up the row for the successor state. Preparing left leaves the controller unable to answer right. Preparing right leaves it unable to answer left. The failing input sequence depends on the response.

`challenges_spec` proves that every row names an enabled input and every legal response leads to a row with a strictly smaller positive round count. A row with count one has no legal response. The count bounds the rounds through the unanswered input. It can exceed the exploration depth, which counts successful transitions.

Use the same initial state and depth for `synthesize` and `explored`. By `impossible_iff`, the initial state appears in this table exactly when synthesis reports `.impossible`. An unexamined successor never counts as a failure. For a game built with `Binding.live`, use the game and policy state pair as the lookup key.

## Find an action lost after rebinding

Use `Binding.findGap` to find a shortest accepted recording that a second control layout cannot reproduce. Supply the target keys first, then the source inputs and a limit that includes the failing input.

This keyboard can open a menu with Tab. The target key list omits Esc, so the player can enter the menu and lose the ability to close it.

```lean
import Gamelib.Interaction.Keymap
open Gamelib

def menu : Gamelib.System Bool String String where
  initial := false
  step visible action :=
    if action == (if visible then "close" else "open") then
      some ⟨!visible, [action]⟩
    else none

def pad : Binding Bool String String :=
  Keymap.binding [⟨[false], "A", "open"⟩, ⟨[true], "A", "close"⟩]

def keyboard : Binding Bool String String :=
  Keymap.binding [⟨[false], "Tab", "open"⟩, ⟨[true], "Esc", "close"⟩]

#guard pad.findGap keyboard menu id ["Tab"] ["A"] 1 == .cutoff
#guard match pad.findGap keyboard menu id ["Tab"] ["A"] 2 with
  | .found path =>
    match pad.remap keyboard menu id ["Tab"] path with
    | .error (.unavailable 2 true "close") => path == ["A", "A"]
    | _ => false
  | _ => false

#guard Binding.direct.findGap keyboard menu id ["Tab", "Esc"] ["open", "close"] 2 ==
  .unreachable
```

`findGap_sound` proves that a found path is shortest among accepted source recordings that fail conversion. `findGap_found` proves that the entire setup converts successfully and the last input produces `.unavailable`. The search ignores inputs the source controller rejects.

A `.cutoff` rules out failures through the limit. An `.unreachable` result rules them out at every length over the supplied source inputs. An `.invalidCertificate` gives no guarantee. A source device can already lack a required action. To check the game itself, use `Binding.direct` with all enabled actions. Under that coverage assumption, `findGap_covers` turns `.unreachable` into a proof of `Binding.Covers` for the target keys.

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

## Restore focus through nested dialogs

A player opens settings from button 1 and then opens a confirmation dialog from button 3. Closing the dialogs should return to 3 and then 1. The screen alone cannot distinguish which button opened it.

```lean
import Gamelib.Interaction.Focus
open Gamelib

inductive Key where
  | next | enter | back
  deriving DecidableEq
open Key

def menu : Panel Nat Nat Unit Bool where
  viewport := ⟨0,0,80,40⟩
  widgets := (List.range 6).map fun i =>
    { id := i, frame := ⟨0,0,40,40⟩, handle := fun _ _ => none }

def dialogs : Gamelib.System Nat Bool Nat where
  initial := 0
  step depth opening :=
    if opening && depth == 2 then none
    else
      let dest := if opening then depth + 1 else depth - 1
      some ⟨dest,[dest]⟩

def keys : FocusPlan Nat Nat Key Bool where
  moves d := [⟨2*d,next,2*d+1⟩]
  inScope d i := i / 2 == d
  activate _ _ k := match k with
    | enter => some true
    | back => some false
    | next => none
  restore _ _ _ d := 2*d

def history (_ : Nat) (opening : Bool) (_ : Nat) : FocusEffect :=
  if opening then .push else .pop

#guard match menu.modalController dialogs keys history 0 with
  | .error _ => false
  | .ok ui =>
    let openBoth := [next,enter,next,enter]
    (ui.replay openBoth).any (fun c => c.state == (⟨2,[3,1]⟩,4)) &&
    (ui.replay (openBoth ++ [back])).any (fun c => c.state == (⟨1,[1]⟩,3)) &&
    (ui.replay (openBoth ++ [back,back])).any (fun c =>
      c.state == (⟨0,[]⟩,1) && c.signals == [1,2,1,0])
```

Choose a `FocusEffect` from the previous screen, accepted action and resulting screen. Use `.push` to save the current widget, `.pop` to restore the most recent caller, `.stay` to preserve history and `.clear` to discard it when leaving the menu. Navigation moves leave the stack untouched.

On a pop, the saved widget must be visible, enabled and in scope on the destination screen. If it fails any check, the controller tries `FocusPlan.restore`. Other effects use `restore` directly. Use `Panel.modalStep` to inspect a failed key. A pop with no caller returns `.rejected`. An unavailable fallback returns `.lostFocus`. A failed step commits no state or events.

`modalStep_push` and `modalStep_pop` prove how successful opens and returns affect the stack when their targets are available. `modalController_replay` proves that successful key sequences end on a live widget and preserve the underlying game state and event order. The controller starts with an empty stack. Repeated pushes can produce infinitely many states even with a finite set of screens. Limit nesting in the game rules or use bounded search.

## Detect unbounded dialog nesting

A help button opens another copy of the same screen. Focus returns to the same button, so repeated presses can grow the caller stack without changing anything visible.

```lean
import Gamelib.Verification.Modal
open Gamelib

def help : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,80,40⟩
  widgets := [{ id := 0, frame := ⟨0,0,80,40⟩, handle := fun _ _ => none }]

def game : Gamelib.System Unit Unit Unit :=
  ⟨(),fun _ _ => some ⟨(),[]⟩⟩

def nav : FocusPlan Nat Unit Unit Unit where
  moves _ := []
  activate _ _ _ := some ()

def push (_ _ _ : Unit) := FocusEffect.push

#guard match help.modalController game nav push 0 with
  | .error _ => false
  | .ok ui =>
    ui.focusOverflow [()] 2 2 == .cutoff &&
    ui.focusOverflow [()] 3 2 == .found [(),(),()] &&
    help.findFocusGrowth game nav push ui [()] 0 1 == some ([],[()]) &&
    help.nesting game nav push ui [()] 0 1 == .unbounded [] [()] &&
    help.nesting game nav push ui [()] 2 0 == .throughLimit 2 [(),()] &&
    help.nesting game nav push ui [] 0 0 == .bounded 0 []
```

Use `Panel.nesting` with the matching controller for a combined check. Supply the permitted keys, a search limit and a loop limit. The search limit also bounds the setup for a loop. The theorem `nesting_sound` requires the controller construction as evidence.

| Result | Guarantee for the supplied keys |
|---|---|
| `.bounded depth path` | The depth is the exact maximum over all finite replays. The path is a shortest witness. |
| `.unbounded setup loop` | Repeating the loop after the setup reaches arbitrarily large depths. |
| `.throughLimit depth path` | The depth is the maximum through the inclusive search limit. Longer paths remain undecided. |
| `.invalidCertificate` | Verification failed. The result gives no bound. |

Use `ui.focusOverflow keys limit depth` to find the shortest sequence that leaves **more than** `depth` saved callers. The initial screen has zero callers. The key limit is inclusive. A cutoff excludes overflow through that limit, while `.unreachable` excludes overflow at every depth for the supplied keys. Treat `.invalidCertificate` as inconclusive. See `System.focusOverflow_spec`.

Use `findFocusGrowth` with the controller from the same panel, game, plan and effect. The last two arguments bound the setup and loop lengths separately. A successful result contains both key lists. The setup reaches a screen and widget. Starting there with an empty stack, the loop must return to that screen and widget with at least one saved caller. It can close dialogs it opened, but cannot clear the stack or pop an earlier caller.

`findFocusGrowth_sound` proves that returned sequences meet both limits and pass `checkFocusGrowth`. Given the matching controller construction, `checkFocusGrowth_unbounded` proves that the setup followed by any number of loop repetitions succeeds. After `n` repetitions the stack holds at least `n` callers. A search that returns `none` leaves unbounded growth open. The search can explore a separate loop from each candidate entry point.
