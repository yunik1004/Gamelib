# Modeling game systems

[Module guide](Modules.md) · [Verification guide](Verification.md) · [Interacting systems](Systems.md)

Run each example in its own file with `lake env lean Check.lean`.

[Model rules and check assumptions](#model-rules-and-check-assumptions) · [Movement and collision](#movement-and-collision) · [Sessions and interaction](#sessions-and-interaction) · [Placement and constraints](#placement-and-constraints) · [Related guides](#related-guides)

## Model rules and check assumptions

### Give content a checked type

Use a channel type for the kinds of output your game supports. A slot accepts an identifier only when the catalog lists it once and includes the requested channel.

```lean
import Gamelib
open Gamelib

inductive Channel where
  | icon | sound
  deriving DecidableEq

def catalog : Catalog String Channel :=
  ⟨[("bell", [.sound]), ("coin", [.icon])]⟩

structure Reward where
  icon : SlotRef catalog .icon
  cue : SlotRef catalog .sound
  amount : Nat

def reward : Template Nat Reward :=
  ⟨fun n => ⟨{ id := "coin" }, { id := "bell" }, n⟩⟩

def bonus := reward.derive fun _ r => { r with amount := 2 * r.amount }
def amounts := Distribution.percent [(1,75), (3,25)]
#guard (bonus.sample amounts [74,75,100]).map (·.amount) == [2,6,2]
```

Each `derive` applies its edit after the parent builds the value. Use `adapt` to change the input type. Use `generate` to retain the full distribution. For reproducible samples, `sample` reduces each supplied number modulo the total weight. Uniform sampling requires uniform residues.

For a known value, use `rule.certify` with evidence that the check passes. For values loaded at runtime, `rule.validate` returns an optional `Checked rule`. A `Ref scope` proves membership only. Use `SlotRef` when duplicate identifiers must fail. An `Inventory Item n` counts list entries, including duplicates.

### Combine stat modifiers

A runner starts at 8 cells per second. Equipment can add 4, terrain changes the result by a factor of 3/4 or 3/2, and a final speed cap limits movement to 16. The fastest combination reaches 18 before the cap. Its trace shows where the extra speed is lost.

```lean
import Gamelib.Core.Modifier
open Gamelib

inductive Effect where
  | plain | boots | mud | downhill | cap
  deriving DecidableEq

def speed : Tuning := ⟨"speed","cells/s",0,8,16⟩
def options : List (Modifier.Stage Effect) :=
  [[⟨.plain,[]⟩, ⟨.boots,[.add 4]⟩],
   [⟨.mud,[.multiply (3/4)]⟩, ⟨.downhill,[.multiply (3/2)]⟩]]

def capped := options ++ [[⟨.cap,[.atMost 16]⟩]]

#guard !speed.validWith options
#guard speed.validWith capped
#guard match Modifier.bounds speed.initial capped with
  | none => false
  | some b =>
    b.low.value == 6 && b.high.value == 16 &&
    b.high.trace.map (fun x => (x.1.id,x.2)) == [(.boots,12),(.downhill,18),(.cap,16)]
```

`Modifier.run` applies a list of changes from left to right. Use `add`, `multiply`, `set`, `atLeast` and `atMost` for exact rational arithmetic. Place `round .down` or `round .up` at the point where the design requires a floor or ceiling. For example, rounding −1.5 down gives −2.

Each stage selects one alternative independently. Put mutually exclusive options in the same stage. Use an empty change list for an optional effect and a single choice for a mandatory step. To keep several changes together, put them in one choice. An empty stage makes the table infeasible. With no stages, the only result is the base value.

`Modifier.bounds` keeps two attainable results per stage. Each choice preserves or reverses order, so applying it to both endpoints suffices even for negative multipliers. `bounds_spec` proves both extremes occur in `Modifier.outcomes` and enclose every outcome. Intermediate values can be unreachable. Use `outcomes` to enumerate small tables and `outcomes_trace` to verify each step of a returned path.

`Tuning.validWith_iff` checks the base and every final result against the inclusive limits and requires a choice at every stage. Temporary values may exceed the limits, as the speed of 18 does here.

### Schedule temporary stat changes

A runner starts at speed 8. A bonus adds 2 for ten ticks. At tick 3, a shorter bonus replaces it and doubles the base speed. When the replacement ends at tick 5, speed returns to 8.

```lean
import Gamelib.Time.TimedModifier
open Gamelib Gamelib.TimedEffect

def bonuses : List (TimedEffect String (List Modifier)) :=
  [⟨"pace", { start := 0, stop := 10 }, [.add 2]⟩,
   ⟨"pace", { start := 3, stop := 5 }, [.multiply 2]⟩]

def pace := compile (fun _ => .replace) bonuses

#guard value pace 8 2 == 10
#guard value pace 8 3 == 16
#guard value pace 8 5 == 8
#guard firstFailure? pace 8 (· ≥ 10) == some 5
#guard firstFailure? pace 8 (· ≤ 16) == none
#guard total pace 8 2 4 == 50
#guard uptime pace 8 (· ≥ 10) 8 == 5
```

Choose a rule per key. Include the source in the key if two sources should act independently.

| Rule | What happens at the start tick |
| --- | --- |
| `.stack` | Add the new effect alongside all active effects. |
| `.replace` | End all active effects with this key and append the new effect. |
| `.limit n` | Admit the effect if fewer than n effects with this key remain active. Drop any excess request permanently. |

Use one tick unit. Each window includes its start and excludes its stop. `compile` sorts by start time and preserves input order for ties. `value` applies the active lists in that order to the base. With `.stack`, the example would give 20 at tick 3 and 10 at tick 5. With `.limit 1`, the second request would never take effect.

Use `active` to inspect original requests. The booking's `slot` records its effective lifetime after replacements. `count_limit` proves the cap at every tick. `firstFailure_spec` proves that a returned tick is the earliest failure and that `none` covers all ticks, including tick zero and the time after all effects expire. The check evaluates the stat at zero and at window boundaries. Its cost depends on the number of bookings and distinct boundaries.

The compiled implementation of `compile` groups consecutive expired bookings and unrestricted stacks. It keeps their output order and skips the group contents during later admission checks. Lean proves that this produces the same booking list as applying `admit` in order. When many limited or replaceable effects remain active together, compilation can still take quadratic time. This optimization applies to building the plan. A single `active` query scans the resulting bookings. The compiled versions of `total`, `uptime`, `firstFailure?` and `timeTo?` each reuse a [booking index](Transitions.md#query-one-calendar-at-many-ticks) across the boundaries they check.

For a rate in units per tick, use `total plan base start duration`. In the example, ticks 2 through 5 contribute 10 + 16 + 16 + 8 = 50 distance units. If speeds use units per second and the clock runs at 60 ticks per second, divide the sum by 60 to get distance. The sum keeps signed fractions. Use `uptime plan base ok stop` to count ticks in [0, stop) where the stat meets a condition.

`total_eq` and `uptime_eq` prove agreement with tick-by-tick evaluation. `total_split` lets you add adjacent intervals. For a rate derived from an arbitrary list of active tasks, use `Capacity.integralRatOn owner bookings start duration rate`. The rate function also receives the empty list during gaps.

### Explain a blocked or replaced effect

Use `TimedEffect.audit` when several requests share a key. Each entry pairs the original zero-based input index with the decision at admission. The log follows start time and keeps input order for ties. In this example, request 1 starts first. Request 0 arrives while it still occupies the only slot. Request 2 arrives at the exact tick when request 1 expires.

```lean
import Gamelib.Time.TimedModifier
open Gamelib Gamelib.TimedEffect

def boosts : List (TimedEffect String (List Modifier)) :=
  [⟨"pace", { start := 2, stop := 7 }, [.add 3]⟩,
   ⟨"pace", { start := 0, stop := 4 }, [.add 3]⟩,
   ⟨"pace", { start := 4, stop := 8 }, [.add 3]⟩]

def limited := audit (fun _ => .limit 1) boosts
#guard limited.entries == [(1,.accepted),(0,.blocked 1 [1]),(2,.accepted)]
#guard value (mapPlan Prod.snd limited.plan) 8 4 == 11

def refreshed := audit (fun _ => .replace) boosts
#guard refreshed.entries == [(1,.accepted),(0,.replaced [1]),(2,.replaced [0])]
#guard refreshed.plan.map (fun b => (b.task.payload.1,b.slot.stop)) ==
  [(1,2),(0,4),(2,8)]
```

`.blocked n ids` lists the requests occupying the n slots. A zero limit blocks every request with an empty list of occupants. `.replaced ids` means the incoming request took effect and ended the listed requests. If two replacements start together, the earlier one can disappear from the plan while retaining its log entry.

`audit_sources` proves that each input index occurs once. `audit_entry` relates each decision to the plan immediately before that request. `blocked_iff` and `replaced_iff` identify the active requests involved. Use `mapPlan Prod.snd` to strip the indices from the plan. `audit_plan` proves that this gives the same bookings as `compile`.

### Size a stack limit

Count the original requests before any rejections. A plan compiled with two slots can show at most two active effects, even when three requests need a slot at once.

```lean
import Gamelib.Time.TimedModifier
open Gamelib Gamelib.TimedEffect

def requests : List (TimedEffect String String) :=
  [⟨"light", { start := 3, stop := 6 }, "blue"⟩,
   ⟨"light", { start := 1, stop := 5 }, "amber"⟩,
   ⟨"sound", { start := 3, stop := 8 }, "bell"⟩,
   ⟨"light", { start := 3, stop := 4 }, "green"⟩,
   ⟨"light", { start := 4, stop := 5 }, "white"⟩]

def rules (n : Nat) (key : String) : Rule :=
  if key == "light" then .limit n else .replace

#guard requiredLimit requests "light" == 3
#guard peakTick requests "light" == 3
#guard peakSources requests "light" == [0,1,3]
#guard !(audit (rules 2) requests).noBlocks
#guard (audit (rules 3) requests).noBlocks
```

Three lights overlap at ticks 3 and 4. `peakTick` returns the first of those ticks. `peakSources` lists the original indices in input order. Green ends when white starts, so white can reuse its slot. An unused key has a required limit of zero, a peak tick of zero and no sources.

`peakSources_length` proves that the listed requests account for the required limit. `noBlocks_iff` proves that the audit has no rejections exactly when each key with a `.limit` rule has at least its required number of slots. A replacement can shorten an earlier effect even when `noBlocks` holds.

### Fit the most requests into a fixed number of slots

Use `TimedEffect.selectKey` when the full schedule is known and each completed request counts equally. A single long light effect occupies the only slot from tick 0 to tick 8. If you can omit it before playback, two shorter effects can share that slot.

```lean
import Gamelib.Time.TimedModifier
open Gamelib Gamelib.TimedEffect

def lights : List (TimedEffect String String) :=
  [⟨"light", { start := 0, stop := 8 }, "long"⟩,
   ⟨"light", { start := 4, stop := 7 }, "late"⟩,
   ⟨"light", { start := 1, stop := 4 }, "early"⟩]

def selected := selectKey (numbered lights) "light" 1

#guard (compile (fun _ => .limit 1) lights).length == 1
#guard selected.map (·.payload.1) == [1,2]
#guard (audit (fun _ => .limit 1) selected).noBlocks
```

`compile` processes requests as they arrive and keeps the long effect. `selectKey` plans ahead for one key and returns the selected requests in original input order. Pass the result to `compile` to schedule them by start tick. Use `numbered` before selection to retain the original indices, including for duplicate requests.

For any item type, `Window.select slot limit items` accepts a function from an item to its window. The planner considers starts in chronological order, breaking ties by input order. On overflow it discards the request that ends last. Among equal finishes it discards the most recently considered request. It keeps each selected window intact.

`Window.select_optimal` proves that the result fits the limit and no feasible sublist contains more requests. `Window.select_finished` proves the same bound for completions by any deadline. For a single slot with different values per request, see [weighted playback](Audio.md#schedule-uninterrupted-clips-on-one-channel).

### Find the first time a total reaches a target

A meter gains 2.5 units per tick from tick 3 through tick 4. It then loses 9 per tick for three ticks. The meter starts at zero and permits negative balances.

```lean
import Gamelib.Time.TimedModifier
open Gamelib Gamelib.TimedEffect

def changes : List (TimedEffect Unit (List Modifier)) :=
  [⟨(), { start := 3, stop := 5 }, [.set (5/2)]⟩,
   ⟨(), { start := 5, stop := 8 }, [.set (-9)]⟩]

def meter := compile (fun _ => .stack) changes

#guard timeTo? meter 0 3 5 == some 2
#guard timeTo? meter 0 3 (51/10) == none
#guard total meter 0 3 5 == -22
```

`timeTo? plan base start goal` returns **elapsed ticks**. Starting at tick 3, the meter reaches 5 after two ticks, at tick 5. A check at tick 8 alone would miss this crossing. The base rate resumes after the last effect. For a nonzero starting balance, subtract it from the goal. A target of zero or less takes zero ticks.

`timeTo_spec` proves that the returned duration reaches the target and every shorter duration falls below it. A result of `none` rules out every finite duration. The search checks rate changes in time order and rounds the required duration up within a positive-rate interval. For a rate computed from active bookings, use `Capacity.firstTotal? owner bookings rate start goal`.

### Keep a resource within its limits

Stamina starts at 8 and caps at 10. Five ticks of recovery at 3 per tick fill the meter. The next tick costs 4 and leaves 6. The meter discards recovery above 10.

```lean
import Gamelib.Time.BoundedRate
open Gamelib Gamelib.TimedEffect

def stamina : Tuning := ⟨"stamina", "points", 0, 8, 10⟩
def initial := stamina.initialLevel (by decide)

def rates : List (TimedEffect Unit (List Modifier)) :=
  [⟨(), { start := 0, stop := 5 }, [.set 3]⟩,
   ⟨(), { start := 5, stop := 10 }, [.set (-4)]⟩]

def schedule := compile (fun _ => .stack) rates
def afterSix := balance schedule (1/3) initial 0 6

#guard afterSix.val == 6
#guard (balance schedule (1/3) afterSix 6 4).val == 0
#guard (balance schedule (1/3) initial 0 11).val == 1/3
#guard timeToLevel? schedule (1/3) initial 0 (.atMost 0) == some 8
#guard timeToLevel? schedule (1/3) afterSix 6 (.atMost 0) == some 2
#guard timeToLevel? schedule (1/3) initial 0 (.atLeast 11) == none

example (bound : Nat) :
    (timeToLevel? schedule (1/3) initial 0 (.atMost 0)).any (· ≤ bound) ↔
      ∃ d ≤ bound, (balance schedule (1/3) initial 0 d).val ≤ 0 :=
  (timeToLevel_spec schedule (1/3) initial 0 (.atMost 0)).by_deadline bound
```

Pass the base rate, starting level, start tick and duration to `balance` after the plan. Modifiers change the rate. Each tick adds that rate to the level and discards any excess at either limit. The base rate resumes at tick 10. Use `total` and `timeTo?` for totals that carry the full surplus or deficit forward.

Use `timeToLevel?` with `.atLeast` for recovery or `.atMost` for depletion. Both include equality. Stamina reaches zero at tick 8. From the saved level at tick 6, that takes two more ticks. A condition that already holds takes zero ticks. The result is `none` if the threshold stays out of reach, even after the last effect ends. The deadline check above includes a crossing followed by recovery.

A `Tuning.Level` contains the value and a proof that it lies within the row's limits. `initialLevel` requires a valid row. For fractional literals, `by decide +kernel` can discharge the validity check. `balance_eq` proves agreement with per-tick updates. `balance_add` proves that resuming from a saved level at the next tick gives the same result as one continuous calculation.

For other state types, `Capacity.foldSpans` passes the current state, active tasks and elapsed ticks to an update function. `foldSpans_eq` requires two laws. A zero-length update preserves the state. An update of length d + 1 must equal an update of length d followed by one tick with the same tasks.

To search for a condition on a custom state, pass the same update function and a solver to `Capacity.firstState?`. The solver returns the first elapsed tick count assuming the current tasks stay active indefinitely. The search accepts a hit through the end of the current interval. For a later hit, it advances the state to the next boundary and asks the solver again. `firstState_spec` requires the two update laws and a `Capacity.FirstAt` proof for the solver.

### Restrict modifier combinations

Use `Modifier.Policy` when an earlier choice changes which later effects are available. A runner can choose light shoes for a speed bonus of 2 or skates for a bonus of 1. Only skates unlock the glide multiplier. The fastest allowed result is 18. Combining light shoes with glide would give 20, but the policy rejects that path.

```lean
import Gamelib.Core.Modifier
open Gamelib Gamelib.Modifier

inductive Effect where
  | shoes | skates | stride | glide
  deriving DecidableEq

def stages : List (Stage Effect) :=
  [[⟨.shoes,[.add 2]⟩, ⟨.skates,[.add 1]⟩],
   [⟨.stride,[]⟩, ⟨.glide,[.multiply 2]⟩]]

def terrain : Policy Bool Effect where
  initial := false
  next skating choice := match choice.id with
    | .shoes => some false
    | .skates => some true
    | .stride => some skating
    | .glide => if skating then some true else none

def speed : Tuning := ⟨"speed","cells/s",0,8,18⟩
#guard !speed.validWith stages
#guard speed.validUnder terrain stages
#guard match terrain.bounds 8 stages with
  | none => false
  | some b => b.high.value == 18 && b.high.trace.map (·.1.id) == [.skates,.glide]
```

`next` returns the next state or `none` to reject a choice. Set `accept` to require a final state. By default all final states qualify. `finish?` replays a trace and returns its state before the final check. `permits` also checks `accept`.

The search keeps attainable low and high values for each reachable state. The state needs decidable equality and a hash function. Include every fact that affects later choices in the state. The policy sees each choice and its changes, with no direct access to the running stat. Keeping a separate state for every history can still require exponentially many states.

`Policy.bounds_spec` proves the extrema agree with enumerating all permitted paths. If several paths tie, the search returns one witness for each extreme. `Tuning.validUnder` requires a valid base, at least one permitted path and every permitted final value in range.

### Share a budget across stages

The two upgrades below cost two points each. With three points the player can buy either upgrade. Spending on the multiplier gives the highest value of 16.

```lean
import Gamelib.Core.Modifier
open Gamelib.Modifier

inductive Upgrade where
  | skip | boost | double
  deriving DecidableEq

def upgrades : List (Stage Upgrade) :=
  [[⟨.skip,[]⟩, ⟨.boost,[.add 4]⟩], [⟨.skip,[]⟩, ⟨.double,[.multiply 2]⟩]]

def points := Policy.budget 3 fun c : Choice Upgrade => if c.id == .skip then 0 else 2
#guard match points.bounds 8 upgrades with
  | none => false
  | some b => b.low.value == 8 && b.high.value == 16 && points.finish? b.high == some 1

def spendAll := { points with accept := fun left => left == 0 }
#guard (spendAll.bounds 8 upgrades).isNone
```

`Policy.budget_permits` proves that the default budget policy permits exactly those traces whose total cost fits the cap. Replacing `accept` above requires exact spending, so no path qualifies.

### Trigger a modifier at a stat threshold

A runner can enter a boost zone at speed 4, 6 or 8. Only speeds from 5 through 7 unlock a triple-speed boost. The fastest exit comes from the middle entry speed. Keeping only the lowest and highest entry speeds would lose this path.

```lean
import Gamelib.Core.ConditionalModifier
open Gamelib Gamelib.Modifier

inductive Move where
  | slow | steady | fast | coast | boost
  deriving DecidableEq

def route : List (Stage Move) :=
  [[⟨.slow,[.set 4]⟩, ⟨.steady,[.set 6]⟩, ⟨.fast,[.set 8]⟩],
   [⟨.coast,[]⟩, ⟨.boost,[.multiply 3]⟩]]

def zone : Conditional Unit Move := Conditional.onValue fun before c after =>
  after ≤ 20 && (c.id != .boost || (5 ≤ before && before ≤ 7))

#guard zone.validFor ⟨"speed","cells/s",0,4,18⟩ route
#guard (zone.least? 4 route (· == 7)).isNone
#guard (zone.least? 4 route (· ≥ 7)).map (·.value) == some 8
#guard match zone.bounds 4 route with
  | none => false
  | some b => b.low.value == 4 && b.high.value == 18 &&
    b.high.trace.map (·.1.id) == [.steady,.boost]
```

`Conditional.onValue` receives the stat before a choice, the choice itself and the stat after all its changes. A failed test removes that path. Include an alternative with no changes if the player can continue without the bonus. Split changes into separate stages to test a value between them.

Use `policy.condition test` to add the same checks to a budget or equipment policy. `Policy.condition_permits` proves that each permitted trace passes both the original policy and every transition test. For rules that update state based on the new value, define `Conditional.next` directly. `Conditional.accept` can inspect both the final state and final value.

`Conditional.bounds_spec` proves that both extrema are reachable and enclose all permitted outcomes. `least_spec` proves that `least?` returns a minimum satisfying the test, or `none` when no path satisfies it. `validFor` checks the base, requires a permitted path and checks all permitted final values against the tuning range.

The search groups paths by state and exact rational value. The number of distinct pairs can grow exponentially. Use [ordinary policies](#restrict-modifier-combinations) when the rule only needs the state.

### Compare stats on the same equipment choices

A runner can keep their current shoes at speed 8 for free, spend 3 points to reach speed 12 or spend 5 points to reach speed 10. The last option costs more and runs slower than the 3-point upgrade. The fastest and cheapest options come from different choices.

```lean
import Gamelib.Core.ModifierFrontier
open Gamelib Gamelib.Modifier

inductive Shoes where
  | current | light | heavy
  deriving DecidableEq

def shoes : List (Stage Shoes) :=
  [[⟨.current,[]⟩, ⟨.light,[.add 4]⟩, ⟨.heavy,[.add 2]⟩]]

def cost (c : Choice Shoes) : List Modifier := match c.id with
  | .current => []
  | .light => [.add 3]
  | .heavy => [.add 5]

def options := Policy.unrestricted.tradeoffs .maximize .minimize 8 0 cost shoes
#guard options.length == 2
#guard options.any fun (price,r) => price == 0 && r.value == 8
#guard options.any fun (price,r) => price == 3 && r.value == 12
#guard options.all fun (price,r) => price == r.stat 0 cost
```

`tradeoffs` takes the preferred directions for the primary and secondary stats, their two starting values, a function giving the secondary changes for each choice, and the stages. Each returned pair contains the secondary value and the primary result. Inspect `r.trace` to see the choices and primary values. `r.stat` replays the same choices for another stat.

The Pareto frontier keeps options for which no permitted choice improves one stat without worsening the other. Equivalent pairs share one witness. The order and the witness chosen for a tie are unspecified. `tradeoffs_sound` proves that each pair is attainable on one path. `tradeoffs_cover` proves that the frontier contains a pair at least as good as each permitted outcome. `tradeoffs_pairwise` proves that no two returned pairs dominate one another.

Use `Policy.budget` in place of `Policy.unrestricted` to limit spending. Use `Conditional.tradeoffs` when a running stat determines eligibility. To compare more than two stats, call `Policy.track` once per additional stat and pass a state comparison to `Policy.frontier`. Each call to `track` pairs the previous state with the new stat.

```lean
import Gamelib.Core.ModifierFrontier
open Gamelib Gamelib.Modifier

def stages : List (Stage Nat) :=
  [[⟨0,[]⟩, ⟨1,[.add 4]⟩, ⟨2,[.add 2]⟩]]

def price (c : Choice Nat) : List Modifier :=
  [.add (if c.id == 0 then 0 else if c.id == 1 then 3 else 5)]

def fatigue (c : Choice Nat) : List Modifier :=
  if c.id == 2 then [.multiply (1/2)] else []

def gear := (Policy.unrestricted.track 0 price).track 1 fatigue
def options := gear.frontier .maximize
  (fun a b => a.1.2 ≤ b.1.2 && a.2 ≤ b.2) 8 stages

#guard options.length == 3
#guard options.any fun (s,r) => r.value == 10 && s.1.2 == 5 && s.2 == 1/2
```

The 5-point option now halves fatigue, so it earns a place on the frontier. Give `frontier` a reflexive, transitive comparison that returns true when the first state is at least as good as the second. Under those assumptions, `frontier_optimal` rules out any strictly better permitted path.

The search keeps the attainable primary extremes for each distinct state, including the tracked stats. It compares states only after the final stage. A later negative multiplier could reverse an earlier ranking. The number of distinct states can grow exponentially.

For two stats, `tradeoffs` uses [`Pareto.frontierRat`](Economy.md#minimize-two-costs) to filter the final candidates. For n candidates, this step takes O(n log n) expected time assuming constant-time arithmetic and average constant-time hash table operations. With a custom comparison, `Policy.frontier` can still make a quadratic number of comparisons.

### Measure success over repeated attempts

```lean
import Gamelib.Core.Probability
open Gamelib

def attempt (done : Bool) : Distribution Bool :=
  if done then .certain true else .percent [(true,25),(false,75)]

def afterTwo := (Distribution.certain false).evolve attempt 2
#guard afterTwo.probability id == 7/16
#guard afterTwo.variance (fun x => if x then 1 else 0) == 63/256
#guard (afterTwo.given id).map (·.probability id) == some 1
```

Use `bind` for branches with different ticket totals. Each branch contributes its conditional probability. Conditioning on an event with zero mass returns `none`. Each step of `evolve` merges equal outcomes, drops zero weights and divides by the common factor. This preserves probabilities but can change ticket order and counts.

Pass level outcomes to `difficultyViolations` to find clear rates outside each level's inclusive band. For a fixed policy, `System.balances` records opening cash and each signed event. A disabled action reports the zero-based tick, state and action. A policy returning `none` ends the run.

### Choose an action for a finite horizon

```lean
import Gamelib.Simulation.Policy
open Gamelib

def farm : Gamelib.Process Bool Bool where
  actions := [false,true]
  step grown plant :=
    if grown then some (.certain (true,4))
    else if plant then some (.certain (true,0))
    else some (.certain (false,1))

#guard (farm.optimize [false,true] 2).toOption.any fun values =>
  values.get? false == some ⟨some true,4⟩
```

For each state, `optimize` returns the first action that maximizes expected immediate reward plus discounted future value. Include all positive-weight successors in the state list. A missing successor returns `Except.error`. At horizon zero or with no enabled actions, the result uses the terminal score and no action. Recompute with the remaining horizon for later decisions. The discount is a rational multiplier with default 1.

### Simplify a proof

```lean
import Gamelib.Tactic
open Gamelib

example (f : Motion.Frame) (p : Motion.Point) (rule : Check Motion.Point) :
    (rule.validate (f.localPoint (f.world p))).isSome = rule.test p := by
  simp only [game_simps]
```

Use `decide` for closed, decidable goals. The [simp set](../Gamelib/Tactic.lean) also includes inventory capacity, template edits, rate composition, solvency, growth and reconnection.

### Check what a composition guarantees

Use the [composition tests](../GamelibTest/Composition.lean) to compare these cases. Each test supplies the relevant state, inputs or measurements.

| Design question | Operation | Limit |
|---|---|---|
| Which offered route meets a deadline at minimum cost? | Filter by arrival time, then use `preferBy` with cost, arrival, stops and ID in that order. | The caller supplies routes. `System.plan` minimizes action count, so it can prefer one expensive step to two cheap steps. |
| Does a sprite sheet contain all required frames? | Map each state to a cell with `Zones.grid` and check the sheet bounds and anchors with `Zones.valid`. | Supply the mapping and pivot. Bounds alone cannot identify the artwork in a cell. |
| Does a choice require several facts and one of two alternatives? | Put the shared facts in `Gate.required` and each alternative in its own list. | Compute facts such as level thresholds from the current state before calling `opened`. |
| Can a player pay from a specific account? | Give each account a separate key and call `Exchange.settle`. | The caller decides who may spend from each account. |
| Did each prompt receive a response? | Use `Response.answered` for independent deadlines. | One input can satisfy two overlapping prompts. Use `Prompt.judge` for exclusive presses. |
| Did music pause while menu sounds continued? | Check track membership with `Presentation.expected`. | A shared track emits no start or stop. Use `Clocks` to track each playback position across pause and resume. |
| Do objects touch at a boundary? | Use `Box3.touches` for closed contact and `Box3.penetrates` for positive volume. | Use `Motion.Body.contact` for penetration and `Motion.Capsule.sweep` for translating capsules. |
| Do pieces cover a board exactly? | Use `Cover.exactFit` for occupied cells or `Cover.solve` to enumerate placements. | Distinct origins from `allocations` alone allow overlapping pieces. |

Keep story interpretations, authored mappings and design priorities in the project. When a requirement depends on player understanding or perceived quality, supply observations and specify the acceptance criterion separately.

## Movement and collision

### Follow a subject inside map bounds

A camera shows 40 by 30 world units. The map begins at (10, 20). Put the player at screen coordinate (20, 15) where possible. Near the map's right and bottom edges, the camera stops and the player moves toward the corner.

```lean
import Gamelib.Space.Framing
open Gamelib

def rig : CameraRig := ⟨⟨10,20,100,60⟩,(40,30)⟩

#guard (rig.follow (72,54) (20,15)).toOption == some (52,39)
#guard (rig.follow (109,79) (20,15)).toOption == some (70,50)
#guard (rig.camera (70,50)).projection.apply (109,79) == some (39,29)
#guard (rig.camera (70,50)).projection.apply (110,79) == none
```

The result is the top-left world coordinate of the viewport. Use integer coordinates at one fixed scale. `follow_spec` proves that the viewport stays in bounds and minimizes the sum of horizontal and vertical distances between the subject and the anchor. A zero dimension or a viewport larger than the map makes placement impossible. A point outside the map can still guide the camera. `project_iff` characterizes the points that have screen coordinates. The right and bottom edges are excluded.

### Keep several subjects inside screen windows

Reserve space around the edges for the HUD. The player and the exit must fit entirely inside the remaining window. Pass the previous camera origin to minimize movement. While the current view meets all constraints, the camera stays still.

```lean
import Gamelib.Space.Framing
open Gamelib CameraRig

def rig : CameraRig := ⟨⟨10,20,100,60⟩,(40,30)⟩
def safe : Rect := ⟨5,4,30,22⟩
def player : Target String := ⟨"player",⟨41,32,4,4⟩,safe⟩
def exitZone : Target String := ⟨"exit",⟨68,51,3,3⟩,safe⟩

#guard (rig.frame [player] (22,23)).toOption == some (22,23)
#guard (rig.frame [player,exitZone] (22,23)).toOption == some (36,28)
#guard match rig.frame [player,{exitZone with world.x := 69}] (22,23) with
  | .error ⟨.horizontal,.target a,.target b⟩ => a.id == "exit" && b.id == "player"
  | _ => false
```

Moving the exit one unit right requires an origin of at least 37 on the horizontal axis. Keeping the player inside the window requires an origin of at most 36. The error identifies the axis and two incompatible constraints. A constraint can conflict with itself. `.bounds` represents the map limit. Each subject can use its own screen window, including the full `rig.screen`. Both the subject and its window need positive dimensions, and each window must fit on screen.

`CameraRig.frame_spec` proves that the chosen origin is the unique nearest feasible one by Manhattan distance, or that no feasible origin exists. `CameraRig.Fits.project` proves that every point of a required subject projects inside its window. These checks cover geometry at a fixed scale. Use `frameClear` for screen overlays.

### Keep subjects clear of the HUD

A map panel covers columns 2 and 3 of a five-column screen. The marker at world point (4, 4) would land in column 2 at the preferred origin. Moving the camera one unit right puts the marker in column 1.

```lean
import Gamelib.Space.Occlusion
open Gamelib

def rig : CameraRig := ⟨⟨0,0,9,9⟩,(5,5)⟩
def marker : CameraRig.Target String := ⟨"exit",⟨4,4,1,1⟩,rig.screen⟩
def panel : Rect := ⟨2,0,2,5⟩

#guard (rig.frameClear [marker] [panel] (2,2)).toOption == some (some (3,2))
#guard (rig.camera (3,2)).projection.apply (4,4) == some (1,2)
#guard (rig.frameClear [marker] [rig.screen] (2,2)).toOption == some none
```

Give `frameClear` the required subjects, opaque screen rectangles and preferred camera origin. A rectangle with zero width or height covers nothing. Overlays may extend beyond the screen. Touching an edge leaves the subject visible.

| Result | Meaning |
|---|---|
| `.error conflict` | The map and subject windows already conflict before the HUD is applied. |
| `.ok none` | The subjects fit together, but the HUD covers part of at least one subject at every feasible origin. |
| `.ok (some p)` | The camera can use origin `p`. No unobscured placement has a smaller Manhattan distance to the preferred origin. |

`blockedOrigins` computes the rectangle of camera positions where one subject overlaps one panel. If the ordinary framing result is blocked, the search tests combinations of its coordinates and positions just outside these rectangles. Candidate count depends on subject and overlay counts, independently of map area. Several placements can tie for the minimum.

`frameClear_spec` proves the three outcomes. `Unobscured.project` proves that every point of each subject projects inside its assigned window and outside all overlays. The model treats each listed overlay as opaque. It does not test depth or transparency in the world.

### Choose a zoom level

Two markers span eight world units. A six-pixel screen can show both at half scale. At quarter scale the viewport would extend past the map.

```lean
import Gamelib.Space.Zoom
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,20,10⟩,(6,4)⟩
def markers : List (Target Nat) :=
  [⟨0,⟨2,1,1,1⟩,rig.screen⟩,⟨1,⟨9,1,1,1⟩,rig.screen⟩]
def levels : List Zoom := [{value := 1}, {value := 1/4}, {value := 1/2}]
def shot := rig.autoZoom markers [] (0,0) 1 levels

#guard (shot.map fun s => s.zoom.value) == some (1/2)
#guard (shot.bind fun s => (s.camera rig).projection.apply (9,1)) == some (4,0)
```

Give `autoZoom` a preferred world origin, a desired number of pixels per world unit and a list of positive scales. It tries levels in order of absolute distance from the desired scale. Ties follow list order. At the first feasible scale it minimizes Manhattan distance to the preferred origin. An empty list returns `none`.

Keep map bounds and subjects in world units. Specify screen size, windows and overlays in pixels. At a reduced scale of a/b, `Shot.origin` counts steps of 1/a world units or 1/b pixels. Use `Shot.worldOrigin` for exact world coordinates. The solver checks entire rectangles before `Shot.camera` rounds projected points down to pixels.

`autoZoom_spec` proves optimal scale distance and placement on this grid. Failure rules out every listed level on its grid. `Shot.Valid.project` proves that each required world point lands inside its window and outside the HUD.

### Track a subject across zoom changes

Pass the previous shot to `trackZoom` to keep its fractional world origin. Here a panel forces the camera to x = 2/3. When the panel closes, the camera stays put. At unit scale the nearest legal origin is x = 1.

```lean
import Gamelib.Space.Zoom
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,6,6⟩,(3,3)⟩
def marker : Target Nat := ⟨0,⟨1,0,1,1⟩,rig.screen⟩
def panel : Rect := ⟨2,0,1,3⟩
def levels : List Zoom := [{value := 3/2}, {value := 1}]
def first := rig.autoZoom [marker] [panel] (0,0) (3/2) levels
def second := first.bind fun s => rig.trackZoom [marker] [] s (3/2) levels
def third := second.bind fun s => rig.trackZoom [marker] [] s 1 levels

#guard first.map Shot.worldOrigin == some (2/3,0)
#guard second == first
#guard third.map Shot.worldOrigin == some (1,0)
```

`trackZoom` uses the same scale priorities as `autoZoom`. It minimizes the movement of the top-left corner at the selected scale. The solver checks up to four grid points around the old origin as starting positions for `frameClear`. A blocked starting position can lead to a distant solution.

`trackZoom_spec` proves the scale and movement guarantees for one transition. `Zoom.track_still` proves that a valid origin stays fixed when tracking at the same scale. To limit zoom changes, pass only the levels allowed for the current frame.

### Limit camera movement per frame

Use `trackWithin` to cap the Manhattan distance between consecutive camera origins. For a speed in world units per second, multiply by the elapsed seconds to get the limit. Here the old origin is x = 2/3. At unit scale the closest origin is x = 1. At double scale the camera can move to x = 1/2.

```lean
import Gamelib.Space.Zoom
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,6,6⟩,(3,3)⟩
def marker : Target Nat := ⟨0,⟨1,0,1,1⟩,rig.screen⟩
def old : Shot := ⟨{value := 3/2},(2,0)⟩
def levels : List Zoom := [{value := 1}, {value := 2}]
def move (limit : Rat) := rig.trackWithin [marker] [] old 1 limit levels

#guard move (1/3) == .placed ⟨{value := 1},(1,0)⟩
#guard move (1/6) == .placed ⟨{value := 2},(1,0)⟩
#guard move 0 == .overLimit ⟨{value := 2},(1,0)⟩
#guard rig.trackWithin [marker] [rig.screen] old 1 10 levels == .noFit
```

| Result | Guarantee from `trackWithin_spec` |
| --- | --- |
| `.placed s` | The shot meets the inclusive limit and has the closest feasible scale to the request. It minimizes movement at that scale. |
| `.overLimit s` | Every valid shot exceeds the limit. Use `old.panDistance s` to read the minimum required distance across all listed scales. |
| `.noFit` | No listed scale can frame all subjects clear of the HUD, even with unlimited movement. |

Only `.placed` authorizes a move. A negative limit excludes even stationary shots. Equal scale distances favor the first eligible entry. Use `panOptions` to inspect the minimum movement at each feasible scale. `Shot.panDistance_world` relates the distance to the exact fractional world coordinates. Use `Shot.obstructions` below to check visibility between endpoints.

### Find HUD crossings between shots

Both endpoint shots keep the marker clear of the panel. As the camera pans right, the marker moves left across the panel. Zooming in during the pan extends the overlap.

```lean
import Gamelib.Space.Interpolation
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
def marker : Target Nat := ⟨7,⟨8,1,1,1⟩,rig.screen⟩
def panel : Rect := ⟨4,0,1,6⟩
def first : Shot := ⟨{value := 1},(0,0)⟩
def last : Shot := ⟨{value := 1},(8,0)⟩
def zoomed : Shot := ⟨{value := 2},(16,0)⟩

def spans (stop : Shot) :=
  (first.obstructions stop [marker] [panel]).map fun o =>
    (o.target.id,o.span.enter,o.span.leave)

#guard first.check rig [marker] [panel]
#guard last.check rig [marker] [panel]
#guard !rig.checkTransition first last [marker] [panel]
#guard spans last == [(7,3/8,5/8)]
#guard spans zoomed == [(7,3/8,5/7)]
```

Use `Shot.check` to test a single authored shot. `checkTransition_iff` proves that `rig.checkTransition` requires two valid endpoints and HUD clearance throughout the open interval.

For details, call `Shot.obstructions` with the same subjects and overlays. It reports every pair with positive overlap area in subject order, then overlay order. Each interval excludes its boundaries. Multiply the fractions by the transition duration to get elapsed times. Use `span.witness` to inspect a point inside the overlap.

`Shot.obstructions_empty_iff` proves that an empty report rules out overlap at every rational time strictly between 0 and 1. The solver intersects linear inequalities for the projected rectangle edges before rounding to screen pixels. It assumes fixed world subjects, fixed panels and linear motion of each projected edge. Interpolating world origin and zoom independently can produce curved screen paths outside this model.

For moving or resizing panels, give `Tween.overlap` two pairs of screen rectangles. `Tween.overlap_iff` connects the returned interval to the rectangles at any rational time. Edge contact and empty rectangles have zero overlap area.

### Route a camera around a panel

The direct pan crosses a panel. Generate candidate shots around its corners and search for the fewest transitions that keep the subject visible.

```lean
import Gamelib.Space.CameraRoute
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
def marker : Target Nat := ⟨0,⟨8,4,1,1⟩,rig.screen⟩
def panel : Rect := ⟨4,1,1,3⟩
def shot (x y : Nat) : Shot := ⟨{value := 1},(x,y)⟩
def start := shot 0 2
def finish := shot 8 2
def via := rig.detours [marker] [panel] [start.zoom]
def route := rig.cameraRoute [marker] [panel] {} start finish

#guard route [] 3 == .unreachable
#guard route via 2 == .cutoff
#guard route via 3 == .found [shot 3 0,shot 5 0,finish]
```

The returned list contains each arrival, including the destination. Starting at a valid destination takes zero transitions. Invalid endpoints give `.unreachable` at any depth.

`CameraLimits.pan` caps the Manhattan distance in world units per transition. `zoomChange` caps the absolute change in pixels per world unit. Both limits are inclusive and default to unrestricted. `checkLeg` checks these limits and runs `checkTransition` for a single pair of shots.

`detours` proposes valid shots just outside the corners of each blocked region at the supplied scales. Add your own shots to bridge long gaps or follow a particular route. A tight pan limit can require extra intermediate shots along a straight line.

`cameraRoute_spec` proves that a found path uses the fewest transitions among the supplied choices. Each leg respects the limits and keeps the subject clear of the HUD under linear screen interpolation. A cutoff excludes paths through the given depth. An unreachable result excludes all paths using these choices. Other camera positions may still work. An invalid certificate gives no conclusion.

### Search every valid camera origin

A four-unit pan limit prevents the camera from reaching any of the corner shots in one step. Searching every legal origin finds a route through two other points.

```lean
import Gamelib.Space.CameraRoute
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
def marker : Target Nat := ⟨0,⟨8,4,1,1⟩,rig.screen⟩
def panel : Rect := ⟨4,1,1,3⟩
def shot (x y : Nat) : Shot := ⟨{value := 1},(x,y)⟩
def levels := [(shot 0 2).zoom]
def limits : CameraLimits := {pan := some 4}
def via := rig.detours [marker] [panel] levels

#guard rig.cameraRoute [marker] [panel] limits (shot 0 2) (shot 8 2) via 3 == .unreachable
#guard rig.gridRoute [marker] [panel] limits (shot 0 2) (shot 8 2) levels 3 ==
  .found [shot 2 0,shot 6 0,shot 8 2]
```

`gridRoute_spec` covers every origin on the specified intermediate zoom grids. The start and destination can use other scales. An empty scale list permits a direct transition or staying at the destination. A cutoff rules out all paths within the transition limit. The search checks direct travel before expanding the grid.

Use `frameBox` for the rectangle of origins satisfying map and window constraints at unit scale. `clearRegions` removes the origins blocked by overlays. `Rect.uncovered` performs this subtraction without visiting individual points. `gridShots` applies the same calculation at each requested scale and lists every surviving shot. `mem_gridShots` proves that membership is equivalent to a listed scale and a valid shot.

With a pan limit, `gridRoute` keeps the valid regions as rectangles. At each shot it skips scales beyond the zoom limit and clips each remaining rectangle to the square within the pan limit on both axes. It rounds the lower edges up and the upper edges down on each destination grid. The final Manhattan distance and HUD checks remove invalid steps. The destination is always considered separately.

For example, a one-unit pan at unit scale requires at most nine grid positions around each visited origin, regardless of map size. Without a pan limit, the search expands every valid position at the listed scales and can check a quadratic number of transitions. Use `cameraRoute` when you only need to compare selected positions.

### Test a doorway with different footprints

The wall at x = 2 leaves one open row at y = 1. Both actors fit at the start and destination. Only the shorter one can cross.

```lean
import Gamelib.Space.Passage
open Gamelib

def room : FloorPlan := ⟨⟨0,0,5,3⟩, [⟨2,0,1,1⟩, ⟨2,2,1,1⟩]⟩

#guard room.route (1,1) (0,1) (4,1) GridMove.unitSteps 4 ==
  .found (List.replicate 4 (.east 1))
#guard room.route (1,2) (0,1) (4,1) GridMove.unitSteps 9 == .unreachable
#guard room.follow (1,1) (0,0) [.east 4] == none
#guard room.follow (1,1) (0,1) [.east 4] == some (4,1)
```

Pass the footprint as `(width,height)` and positions as the top-left corner. Coordinates increase to the right and down. Walls can touch the footprint along an edge. Each move sweeps the entire rectangle along one axis. A zero-length move checks the current placement. Moving past coordinate zero fails.

Use `follow` to test a proposed path. Use `route` to minimize the number of moves from the supplied list. For example, `.east 4` costs one move and checks the three intermediate positions too. The model keeps the footprint fixed and the walls stationary.

`route_sound` proves shortest length for a found route. A `cutoff` excludes routes through the given move count. An `unreachable` result excludes routes of any length, including when either endpoint fails the fit check. Treat `invalidCertificate` as inconclusive. With the same anchors and moves, `unreachable_larger` extends an impossibility result for a positive footprint to any footprint at least as wide and tall.

### Wait for a timed door

The middle tile closes on turn 0 of a three-turn cycle. Starting on turn 0, the actor can wait once, enter the doorway on turn 1 and leave on turn 2.

```lean
import Gamelib.Space.PhasePlan
open Gamelib

def doors := PhasePlan.periodic fun phase : Fin 3 =>
  ⟨⟨0,0,3,1⟩, if phase == 0 then [⟨1,0,1,1⟩] else []⟩

#guard doors.route (1,1) (0,0,0) (2,0) [.east 1,.wait] 3 ==
  .found [.wait,.east 1,.east 1]
#guard doors.route (1,1) (0,0,0) (2,0) [.east 1] 3 == .unreachable
#guard doors.follow (1,1) (2,0,0) [.east 1] == none
#guard doors.follow (1,1) (2,1,0) [.east 1] == some (0,2,0)
```

The starting state contains the phase, x and y. Each move takes one turn. Include `GridMove.wait` (an alias for `.east 0`) to let the actor stay put for a turn. The actor must clear the whole move under the current layout and fit at the destination under the next layout. On turn 2 the actor can leave the doorway before it closes. Entering it on that turn fails. Walls switch between turns without traveling through intervening space.

Use `PhasePlan.route` to find a shortest path to the target in any phase. The search distinguishes visits to the same tile in different phases. `route_sound` uses the same [result guarantees](Planning.md#find-a-reachable-goal) as `System.findRoute`. With `periodic`, `periodic_arrival` proves the final phase equals the starting phase plus the path length modulo the period.

For a pressure plate, supply a custom `PhasePlan.update` that records whether the actor stepped on the plate. It receives the prior phase, departure point, move and arrival point. Use `turn_on_path` to recover the clearance checks and phase change for any step of a successful path.

### Route past moving obstacles

A cart and the player exchange positions in a single turn. Both endpoints are free when the player occupies them. The two actors overlap between one quarter and three quarters of the turn.

```lean
import Gamelib.Space.Traffic
open Gamelib

def aisle : Traffic (Fin 2) String where
  plan := PhasePlan.periodic fun _ => ⟨⟨0,0,3,2⟩,[]⟩
  obstacles := ["cart"]
  extent _ := (1,1)
  anchor phase _ := if phase == 0 then (2,1) else (0,1)

#guard aisle.conflicts (1,1) (0,0,1) (1,2,1) == [("cart",1/4,3/4)]
#guard aisle.advance (1,1) (0,0,1) (.east 2) == none
#guard aisle.route (1,1) (0,0,1) (2,1) [.east 2,.wait] 2 == .unreachable
#guard aisle.route (1,1) (0,0,0) (2,0) [.east 2,.wait] 2 == .found [.east 2]
```

List moving obstacles separately from the walls in `plan.layout`. Each obstacle keeps its dimensions and travels in a straight line between its two phase anchors at constant speed. The player follows the same timing, even when a move covers multiple cells. Waiting can cause a collision. Touching edges alone is safe.

Pass two states to `conflicts` to inspect a proposed translation. It reports obstacle IDs and time bounds in list order. It checks moving obstacles only. Use `advance` to check the underlying phase update and walls too. `route_sound` gives the shortest-path guarantees for `route`. For any step in a successful replay, `turn_on_path` proves that the phase plan accepts the move and no listed obstacle overlaps the player at any rational time strictly inside the turn.

### Check a moving body

`Motion.Frame` uses integer positions and quarter turns. `Body.sweep` returns rational bounds for positive-area overlap during a linear step from time 0 to 1. The boxes keep their axis alignment. Touching alone gives no hit. For rational times strictly between 0 and 1, `Body.sweep_interior` proves that a time falls strictly inside the returned interval exactly when the boxes overlap. `Body.sweep_iff` proves that the check returns an interval exactly when such a time exists.

Build a `SpatialIndex` with a positive cell width. A query returns each overlapping identifier once. Use `region` to explore translations against static obstacles. It rejects empty or obstructed starting boxes and checks the full path of each move. Supply boundary obstacles to enclose a map.

### Resolve contact and bound damping

```lean
import Gamelib.Physics.Capsule
import Gamelib.Physics.Contact
import Gamelib.Physics.Drag
open Gamelib.Motion

def player : Body := ⟨⟨2,2⟩,(0,0)⟩
def wall : Body := ⟨⟨2,2⟩,(3,0)⟩
#guard (player.separate wall 1).center == (-2,0)

def mover : Capsule := ⟨⟨0,0,0⟩,⟨0,4,0⟩,1⟩
def obstacle : Capsule := ⟨⟨5,2,-2⟩,⟨5,2,2⟩,1⟩
#guard (mover.sweep ⟨10,0,0⟩ obstacle ⟨0,0,0⟩ 12).any fun (lo,hi) =>
  lo ≤ 3/10 && 3/10 ≤ hi && hi-lo ≤ 1/4096
#guard (damp 10 1 1 (1/1000000) 10).isSome
```

For positive-area 2D box overlap, `contact` gives the minimum axial displacement of the first box away from the second. Equal depths favor x. Equal centers on the chosen axis favor the positive direction. `Body.separated` proves separation for any nonnegative margin against that box. Check other obstacles again after moving.

Capsules use integer endpoints and radii in one fixed-point unit. Endpoints may coincide to form a sphere. Both capsules translate at constant velocities with fixed orientations. Supply each displacement over the full step. The sweep minimizes squared centerline distance over both segments and the time interval using rational arithmetic. It includes tangency. An initial contact returns `(0,0)`. Bisection brackets the first contact within 2 to the power of minus the requested bit count, as a fraction of the step.

Use `enters` to exclude grazing. At existing contact it checks inward motion. The static `normal` points from the second centerline toward the first without normalization. Coincident closest points give no direction.

For drag, use reciprocal time units for the rate and matching units for elapsed time. `dragBounds x n` bounds the multiplier for nonnegative exposure `x = rate × elapsed`. It splits the exposure into equal parts of at most one, sums the positive exponential series through order `n`, bounds the remaining terms by a geometric series and takes reciprocals. `damp` uses the midpoint and rejects negative parameters other than velocity or a bracket wider than twice the multiplier tolerance. Increase the order if necessary. Large exposures can produce large rational denominators.

## Sessions and interaction

### Recover a session

Pass each authenticated identity alongside its submission. `Session.orders` checks the sender, turn, roster and permissions against the same starting state. The resolver receives one choice per player in roster order. `collectRound_iff` proves that rebuilding the submissions from those choices gives a permutation of the input. Every player appears once and every command belongs to the requested turn.

```lean
import Gamelib.Simulation.Session
open Gamelib

def matchSession : Session Nat (List Nat) Nat where
  players := [2,1]
  authorized := fun _ player choice => choice ≤ player
  resolve := fun history orders => some (history ++ orders.map Prod.snd)

def checkpoint : Snapshot (List Nat) := ⟨4,[]⟩
def packets : List (Nat × Submission Nat Nat) :=
  [(1,⟨1,4,1⟩),(2,⟨2,4,2⟩)]

#guard matchSession.advance checkpoint packets.reverse == some ⟨5,[2,1]⟩
#guard match matchSession.replayChecked checkpoint [packets,packets] with
  | .error failure =>
    failure.before == ⟨5,[2,1]⟩ && failure.issue == .wrongTurn 1 4
  | .ok _ => false
```

The first round succeeds. Reusing the same packets fails because turn 5 requires new submissions. `checkOrders` reports identity mismatches, invalid rosters, wrong turns, missing or duplicate participants, unexpected senders and unauthorized choices. `checkRound` also reports resolver rejection. When several packets fail at the same stage, the reported player can depend on arrival order.

`advance_perm` and `replay_perm` prove that reordering packets within a turn preserves acceptance and the resulting snapshot. Keep the turns themselves in order. Each accepted turn increments the turn number by one. `replayChecked_eq` connects the diagnostic replay to `replay`. On failure, `first_rejection` proves that the earlier rounds replay to the reported snapshot and the next round fails there.

For reconnection, supply a trusted checkpoint, the authoritative current snapshot and all intervening rounds. Recovery requires roster membership and exact replay agreement on both turn and state. `reconnect_suffix` lets you start at a verified intermediate checkpoint and replay only the remaining rounds. The caller handles transport, authentication and storage.

### Pause gameplay while a menu fade continues

```lean
import Gamelib.Time.Clock
open Gamelib

inductive Bus where
  | world | soundtrack | menu
  deriving DecidableEq

def live : Clocks Bus := fun _ => ⟨175,false⟩
def stopped := (live.setPaused (· != .menu) true).advance 50
def nextFrame := (stopped.setPaused (fun _ => true) false).advance 1
def fade : Ramp := { start := 1, finish := 0, duration := 50 }
#guard (stopped .menu).sample fade 175 == 0
#guard ((stopped .soundtrack).phase 100).val == 75
#guard (nextFrame .world).ticks == 176
```

Supply elapsed ticks per update. Paused cursors discard elapsed time. Resuming preserves the cursor position. Use the menu clock for the gain envelope if the sound cursor must stay frozen. The ramp duration and start tick use the sampling clock's units. The caller stores the previous game mode and applies playback commands.

### Give each press to one prompt

```lean
import Gamelib.Interaction.Consumption
open Gamelib

def cue : Prompt Nat := { key := 1, start := 2, target := ⟨4,6,by decide⟩, stop := 8 }
def traceKeys : Timeline Nat (KeyChange Nat) := [⟨4,1,true⟩,⟨5,1,true⟩]
#guard (Prompt.judge [cue,cue] traceKeys 8).results == [(.hit,some 0),(.missed,none)]
```

Pass the full trace and the keys held before it started. Event IDs are zero-based positions in this trace. Presses follow timestamp order with source order breaking ties. A repeated down event needs an intervening release to count again.

Prompts claim presses in list order. Each takes the earliest unused press of its key between start and stop, including both endpoints. An early or late press consumes the attempt. The target includes both endpoints. A prompt without a press stays pending until its stop tick. The result lists unused fresh presses observed by the supplied tick. `Judgments.unique` proves that assigned IDs never repeat.

For long charts, list prompts by increasing start time when that matches the intended priority. `Prompt.judge` can then skip presses that fall before every remaining prompt. It stops searching at the current prompt’s deadline and tracks used IDs across overlapping windows. Out-of-order starts still work. They can require another scan of earlier presses. Keep the original event order to preserve IDs and break ties.

Use `KeyChange.quiet` for a rest. A key held on entry fails the rest even if the first event at the boundary releases it. Check the complete interval before awarding a rest.

### Judge inputs in beats

At 137 BPM, beat 4 falls between milliseconds 1751 and 1752. A quarter beat of tolerance on either side accepts milliseconds 1643 through 1861. The observation span runs from beat 3 through beat 5, so a press at 1642 consumes the attempt as an early input.

```lean
import Gamelib.Interaction.Rhythm
open Gamelib

def song : Tempo := { bpm := 137, ticksPerMinute := 60000 }
def cue := song.prompt? "tap" (Tempo.around 4 1) (Tempo.around 4 (1/4))
def inputs : Timeline Nat (KeyChange String) :=
  [⟨1642,"tap",true⟩,⟨1643,"tap",false⟩,⟨1752,"tap",true⟩]

#guard cue.map (fun p => (p.target.first,p.target.last)) == some (1643,1861)
#guard (Prompt.judge cue.toList inputs 2200).results == [(.early,some 0)]
#guard song.due 137 == 60000
```

`Tempo` uses a constant BPM and zero-based beats. Set `origin` to the signed tick position of beat zero. For a 48 kHz sample clock use 2,880,000 ticks per minute. `Tempo.ofBpm?` rejects nonpositive tempos and zero resolution. `timeAt` returns the exact rational tick position. `due` rounds up once at the requested beat and clips negative results to zero.

`window?` converts a closed beat span to the nonnegative ticks inside it. Use the result with `KeyChange.quiet` for a rest. A span between samples or entirely before tick zero yields `none`. `prompt?` also rejects targets that extend outside the observation span. Check for `none` when loading a chart so an invalid cue cannot silently disappear. `prompt_iff` proves these acceptance conditions and `prompt_spec` relates both tick ranges to the original beat spans.

### Change tempo inside a judgment window

The song slows from 120 to 60 BPM at beat 4. The quarter beat before the change lasts 125 ms. The quarter beat after it lasts 250 ms. A symmetric tolerance in beats therefore gives an asymmetric window in milliseconds.

```lean
import Gamelib.Interaction.Rhythm
open Gamelib

def intro : Tempo := { bpm := 120, ticksPerMinute := 60000 }
def chart := (intro.toMap.change 4 60).change 6 240
def tap := chart.prompt? "tap" (Tempo.around 4 1) (Tempo.around 4 (1/4))

#guard chart.timeAt 4 == 2000
#guard tap.map (fun p => (p.target.first,p.target.last)) == some (1875,2250)
#guard chart.beatAt 4250 == 7
#guard (intro.toMap.schedule [⟨6,240⟩,⟨4,60⟩]).toOption.map (·.due 7) == some 4250
```

`TempoMap.change` keeps the exact time of the supplied beat and replaces the tempo from there onward. Apply changes in beat order to keep earlier segments. Fractional beats and BPMs work even when a change falls between ticks. `timeAt` and `beatAtTime` are exact inverses. Use `due` when you need a whole tick for playback.

For chart data, pass a list of beat/BPM pairs to `schedule`. It sorts by beat and uses the last entry at each beat. Any zero or negative BPM rejects the whole list. The error includes every invalid pair in input order. `schedule_ok` proves the acceptance rule. The resulting map supports the same `window?` and `prompt?` checks as a constant tempo.

### Judge presses and rests in one chart

A rest checks the key state across its entire span. In this example, releasing the key at tick 900 leaves it up before the rest starts at tick 1000.

```lean
import Gamelib.Interaction.Rhythm
open Gamelib

def music : Tempo := { bpm := 120, ticksPerMinute := 60000 }
def rows : List (BeatCue String) :=
  [.press "tap" (Tempo.around 1 (1/2)) (Tempo.around 1 (1/4)),
   .rest "tap" ⟨2,3,by decide⟩]
def inputs : Timeline Nat (KeyChange String) := [⟨500,"tap",true⟩,⟨900,"tap",false⟩]

#guard match BeatCue.compile music.toMap rows with
  | .error _ => false
  | .ok cs =>
    (InputCue.judge cs inputs 1499).results == [(.hit,some 0),(.pending,none)] &&
    (InputCue.judge cs inputs 1500).results == [(.hit,some 0),(.hit,none)]
```

`BeatCue.compile` returns every invalid row index in input order, starting at zero. A valid chart produces one cue per row. You can also construct `InputCue.press` and `InputCue.rest` directly in ticks.

Pass the full trace, current tick and any initially held keys to `InputCue.judge`. If you already have observed presses, `Prompt.judgePresses` assigns them in the supplied order. Give each press a unique ID and exclude future presses before calling it. A rest fails as soon as the key is held on entry or pressed during the observed part of the rest. It succeeds only after observing the final tick. Rests consume no presses. If two cues overlap, the same press can fail a rest and satisfy a press prompt. `press_ids` proves that adding rests preserves the sequence of assigned press IDs.

### Find a playable tap schedule

Use `InputCue.plan` after compiling a beat chart or when working directly in ticks. In this chart, the first prompt observes ticks 1 through 6. A tap at tick 3 for the second prompt would count as an early press on the first. The planner delays the second tap until tick 5, where both targets accept it.

```lean
import Gamelib.Interaction.TapPlan.Instant
open Gamelib

def chart : List (InputCue Nat) :=
  [.press { key := 0, start := 1, target := ⟨5,6,by decide⟩, stop := 6 },
   .press { key := 0, start := 2, target := ⟨3,5,by decide⟩, stop := 5 }]

#guard match InputCue.plan chart with
  | .error _ => false
  | .ok taps =>
    let inputs := InputCue.tapTrace taps
    taps == [⟨5,0⟩,⟨5,0⟩] &&
      (InputCue.judge chart inputs 6).results == [(.hit,some 0),(.hit,some 2)]

#guard match InputCue.plan (chart ++ [.rest 0 ⟨5,5,by decide⟩]) with
  | .error row => row == 1
  | .ok _ => false
```

The planner reserves every rest on its key, including both endpoints. It then chooses the earliest available target tick for each press in chart order. It excludes the interval from the observation start up to that tap from later choices on the same key. Choosing a later tick would only extend the exclusion. Adding the rest above pushes the first tap to tick 6 and leaves the second prompt without a legal tick.

When each target starts at or after every earlier observation start on its key, compiled `plan` indexes rests once per key and tracks the last tap on each key. Otherwise it retains the individual exclusions. Lean proves that both execution paths preserve the chosen taps and the exact failure row.

The result contains one tap per press in chart order. `tapTrace` emits a down and release at the same tick for each tap. The model starts with all keys up and allows multiple taps per tick. Use [per-key timing](#plan-hold-and-release-times) to model hold and recovery requirements.

`plan_spec` proves the result satisfies `InputCue.Fits`, which checks target membership, priority and rest exclusions. On failure the result identifies the zero-based row where the search ran out of ticks, counting rest rows too. `plan_iff` proves that a plan exists exactly when these constraints have a solution. Use `InputCue.judge` to replay the generated trace as shown above.

### Prove a tap replay hits every row

`InputCue.replayEnd` takes the latest target end or rest end, including both endpoints. A prompt can keep observing late inputs after that tick. For a fitting schedule, each prompt has already consumed its tap by then.

```lean
import Gamelib.Interaction.TapReplay
open Gamelib Gamelib.InputCue

example {K : Type} [DecidableEq K] {rows : List (InputCue K)}
    {taps : Timeline Nat K} (ok : plan rows = .ok taps) :
    let result := judge rows (tapTrace taps) (replayEnd rows)
    (∀ r ∈ result.results, r.1 = .hit) ∧ result.unused = [] :=
  (plan_fits ok).replay (Nat.le_refl _)
```

For a spaced plan, use `planSpaced_fits ok` in the same proof. `Fits.replay` applies at any tick at or after `replayEnd`. It assumes every key starts up and each tap releases immediately. The theorem covers simultaneous taps and prompts listed out of time order. For `heldTrace`, use the [held replay proof](#prove-a-held-replay-hits-every-row).

`Timed.sort_flatMap` proves that expanding each event into a batch at its own tick preserves stable sort order. In `tapTrace`, this keeps each down event next to its release. `rest_tapTrace_iff` characterizes a rest hit even before the rest of the chart ends.

### Require a gap between taps

Set a minimum start-to-start distance in ticks for each key. Here the second row needs a tap at tick 4. The first row starts observing at tick 5, so it cannot claim that tap. A three-tick gap moves its earliest possible tap from tick 5 to tick 7.

```lean
import Gamelib.Interaction.TapPlan.Spaced
open Gamelib

def rows : List (InputCue Nat) :=
  [.press { key := 0, start := 5, target := ⟨5,9,by decide⟩, stop := 9 },
   .press { key := 0, start := 1, target := ⟨4,4,by decide⟩, stop := 4 }]

def gap (key : Nat) := if key == 0 then 3 else 1
#guard InputCue.planSpaced gap rows == some [⟨7,0⟩,⟨4,0⟩]
#guard InputCue.greatestGap rows 20 == some 5
```

`planSpaced` returns taps in chart order. A gap of zero allows simultaneous taps. A gap of one requires distinct ticks on the same key. Different keys can still fire together. Use `planHeld` when the release time also matters.

`planSpaced_iff` proves that the search succeeds exactly when a schedule satisfies both `Fits` and `Spaced`. For each key, the planner checks whether every target begins at or after the observation starts of all preceding prompts on that key. If so, it indexes the rests once and visits the chart in order, tracking the next allowed tick per key. Rows on different keys can appear in any order. This also applies to `planHeld`.

If a later target can precede an earlier observation on the same key, the planner solves each key independently and merges the taps in chart order. A conflict on one key never forces a retry on another. All rests on a key apply, including those listed after the affected prompts.

For each key that needs a search, the planner tries a finite set of candidate ticks. It starts from tick zero, target starts and the first tick after each blocked interval. From each of these positions it adds whole multiples of the key’s gap, up to the number of remaining rows. For example, if a rest forces one tap to tick 9 and the gap is 10, the planner also considers ticks 19 and 29 for later taps.

Chart size bounds the number of candidates, even for intervals spanning trillions of ticks. The search can still backtrack over many combinations when several prompts compete for the same key.

`greatestGap rows cap` searches for the largest uniform gap through the inclusive cap. It returns `none` when the chart fails even at zero. If every key appears only once in a feasible chart, it returns the cap. `greatestGap_spec` proves feasibility and maximality within that bound.

### Plan hold and release times

The first press starts at tick 2 and must last at least two ticks. Releasing at tick 4 leaves the key up for the rest at tick 5. The second press can start at tick 6.

```lean
import Gamelib.Interaction.TapPlan.Held
open Gamelib

def rules (_ : Nat) : InputCue.Timing := { hold := 2, recovery := 1, gap := 3 }
def rows : List (InputCue Nat) :=
  [.press { key := 0, start := 2, target := ⟨2,2,by decide⟩, stop := 2 },
   .rest 0 ⟨5,5,by decide⟩,
   .press { key := 0, start := 5, target := ⟨5,8,by decide⟩, stop := 8 }]

#guard match InputCue.planHeld rules rows with
  | none => false
  | some starts =>
    let trace := InputCue.heldTrace rules starts
    starts == [⟨2,0⟩,⟨6,0⟩] && (InputCue.judge rows trace 10).results.all (·.1 == .hit)

#guard InputCue.greatestHold rules rows 10 == some 2
```

Each key has three tick counts, all zero by default. `hold` measures the minimum time from press to release. `recovery` measures the minimum time from release to the next press. `gap` measures the minimum time between press starts. The required start spacing is `max gap (hold + recovery)`.

A release at the first tick of a rest is too late because the key was down on entry. With zero recovery, a release and a new press may share a tick. `heldTrace` sorts starts before expanding the pairs, so the release comes first even if the chart lists the later tap first. The last release can follow the final prompt deadline.

`planHeld_iff` proves that a plan exists exactly when the chart meets the `HeldFits` conditions. The generated trace uses the minimum hold for each key. Longer holds can extend into a rest or delay the next press. `greatestHold` finds the largest common minimum through the given cap while retaining any stricter per-key settings. In this example a three-tick hold would release the first key at tick 5 and violate the rest.

### Prove a held replay hits every row

`HeldFits.replay` proves that a successful hold plan hits every row and leaves no unused presses at or after `replayEnd`. Start with all keys up. The proof allows a final release after the observation tick. For example, a press at tick 5 with a three-tick hold can score at tick 5 even though the release occurs at tick 8.

```lean
import Gamelib.Interaction.HeldReplay
open Gamelib Gamelib.InputCue

example {K : Type} [DecidableEq K] {rows : List (InputCue K)}
    {rules : K → Timing} {starts : Timeline Nat K}
    (ok : planHeld rules rows = some starts) :
    let result := judge rows (heldTrace rules starts) (replayEnd rows)
    (∀ r ∈ result.results, r.1 = .hit) ∧ result.unused = [] :=
  (planHeld_fits ok).replay (Nat.le_refl _)
```

`heldTrace_edges` proves that each scheduled start produces a fresh press in stable time order under the spacing rule. IDs refer to positions in the generated trace, so an intervening release can change a press ID. Use `Press.toTap` to compare the key and tick alone. `Press.edges_unique` proves that fresh press IDs are distinct for any recording.

For a custom recording, `Matches.replay` requires its fresh presses to match the scheduled keys and ticks in stable chronological order. Every rest must stay quiet. This checks the judgment outcome. A recording can meet those conditions without holding each key for the planned duration.

### Check a complete input recording

Use `InputCue.review` to check a chart and its timing rules together. The recording starts with all keys up and must include the final release of each pressed key. Here the press hits the target at tick 5. The player releases it at tick 6, two ticks before the earliest legal release.

```lean
import Gamelib.Interaction.HeldReplay
open Gamelib Gamelib.InputCue

def rules (_ : Nat) : Timing := { hold := 3, gap := 4, recovery := 2 }
def chart : List (InputCue Nat) :=
  [.press { key := 0, start := 5, target := ⟨5,5,by decide⟩, stop := 6 }]
def report := review rules chart [⟨5,0,true⟩,⟨6,0,false⟩]

#guard report.judgments.results == [(.hit,some 0)]
#guard report.issues == [(0,.earlyRelease 5 6 8)]
#guard !report.passed
#guard (review rules chart [⟨5,0,true⟩,⟨8,0,false⟩]).passed

example {starts : Timeline Nat Nat} (ok : planHeld rules chart = some starts) :
    (review rules chart (heldTrace rules starts)).passed :=
  (planHeld_fits ok).review_passed
```

`reviewEnd` includes the last recorded event and every prompt deadline and rest endpoint. An extra press after the final prompt appears in `judgments.unused`. By `review_passed_iff`, a recording passes exactly when every row hits, every fresh press is used and all keys satisfy `Timing.Valid`. Use `InputCue.judge` for a recording still in progress.

To check timing alone, import `Gamelib.Interaction.TimingAudit` and run `Timing.audit rules events`. It returns the first violation on each affected key, listing keys in order of first appearance in the source. The scan sorts by tick, preserves ties and ignores repeated reports of the current key state.

| Issue | Meaning |
| --- | --- |
| `earlyRelease start actual earliest` | The release at `actual` came before `start + hold`. |
| `earlyPress actual gapUntil recoveryUntil` | The new press must wait until both the previous start plus `gap` and the actual release plus `recovery`. |
| `missingRelease start earliest` | The recording ended with the key down. The earliest legal release is `start + hold`. |

`Timing.audit_iff` proves that an empty issue list is equivalent to satisfying the limits on every key. `heldTrace_audit` proves that generated recordings satisfy them when the starts meet the spacing rule.

### Check many rests on one key

`InputCue.judge` builds one index per key with at least two rests that have started. For repeated queries on the same input trace, keep a `KeyChange.index` and call `quiet` on it.

```lean
import Gamelib.Interaction.Consumption
open Gamelib

def trace : Timeline Nat (KeyChange Nat) :=
  [⟨8,1,true⟩,⟨3,1,true⟩,⟨3,1,false⟩]
def idx := KeyChange.index 1 trace
#guard idx.quiet ⟨4,7,by decide⟩
#guard !idx.quiet ⟨3,7,by decide⟩
#guard !idx.quiet ⟨4,8,by decide⟩
```

The index sorts the key’s changes once. Two binary searches locate the last change before the interval and the first down event at or after its start. Equal timestamps retain input order. Here the release at tick 3 leaves the key up at tick 4, but the press at tick 3 still violates any rest containing that tick. Pass `true` as the second argument to `idx.quiet` if the key was held before the trace. `KeyChange.index_quiet` proves agreement with `KeyChange.quiet` for every closed interval.

### Find an exposed input area

```lean
import Gamelib.Interaction.Access
open Gamelib

def overlay : Panel Nat Bool Unit Unit := ⟨⟨0,0,100,100⟩,[
  {id := 0, frame := ⟨0,0,100,100⟩, handle := fun _ _ => some ()},
  {id := 1, frame := ⟨24,0,52,100⟩, visible := id,
    enabled := fun _ => false, handle := fun _ _ => none}]⟩

#guard overlay.smallTargets true (40,40) == []
#guard (overlay.exposed true 0 (40,40)).isNone
#guard (overlay.exposed true 0 (24,100)).isSome
```

The center overlay leaves two strips 24 pixels wide. The underlying button passes the frame-size check but cannot expose a 40 by 40 rectangle. Disabled overlays still intercept input. Check `Panel.valid` first. A hidden or disabled target, an invalid panel and insufficient room all yield `none`.

`Panel.exposed_sound` proves that every point in a returned rectangle reaches the named enabled widget. Use `Panel.diagnose` to test the actual action at a point. For arbitrary blockers, `Rect.findSpace_iff` proves that searching only the container origin and blocker edges suffices. Work depends on the number of blockers rather than the screen resolution.

### Find a region that triggers one action

A widget can route taps to different actions by position. This control uses the first 20 columns for the previous page and the remaining 40 for the next page.

```lean
import Gamelib.Interaction.Access
open Gamelib

def pager : Panel Nat Unit Unit String := ⟨⟨0,0,60,32⟩,[
  {id := 1, frame := ⟨0,0,60,32⟩, handle := fun _ pt =>
    some (if pt.1 < 20 then "previous" else "next")}]⟩

#guard (pager.exposed () 1 (32,32)).isSome
#guard (pager.actionArea () 1 () "previous" (32,32)).isNone
#guard pager.actionArea () 1 () "next" (32,32) == some ⟨20,0,32,32⟩
```

`Panel.actionArea` takes the state, widget ID, control, expected action and requested size. It checks every integer point in the returned rectangle. A different widget that sends the same action still blocks the named widget. Invalid panels, missing or inactive widgets and zero dimensions yield `none`.

`Panel.actionArea_spec` proves that every point reaches the named widget and resolves to the expected action through the panel binding. On failure it rules out every rectangle meeting those conditions in the active widget frame. The check ends at input dispatch. Use [`Panel.checkAction`](Controls.md#find-a-button-that-stops-working) to check whether game rules accept the action and produce the expected change.

For other point tests, use `Rect.findPatch`. It tries top edges in increasing y order and picks the leftmost passing run of columns. It checks each column at most once per top edge and can revisit points in overlapping bands. For rectangular blockers alone, `Rect.findSpace` avoids scanning individual coordinates.

### Find the first failing pixel

A banner covers part of the playfield. Report the first covered pixel and its horizontal offset within the banner. The playfield clips the left edge of the banner.

```lean
import Gamelib.Space.Clearance
open Gamelib

def view : Rect := ⟨100,20,800,600⟩
def banner : Rect := ⟨80,50,160,40⟩
def check (p : Point2) : Option Nat :=
  if banner.contains p then some (p.1 - banner.x) else none

#guard view.firstRegionIssue [banner] check == some ((100,50),20)

example : Rect.RegionTest [banner] (fun p => (check p).isNone) := by
  intro p q same
  cases h : banner.contains q <;> simp [check,same banner (by simp),h]
```

`Rect.firstRegionIssue` checks the top-left point of each cell formed by the listed boundaries. `firstRegionIssue_spec` guarantees the first failure in increasing y order, then increasing x within a row. A result of `none` means every point passes, including the case of an empty view.

The guarantee requires `RegionTest`. Points with the same membership in the listed rectangles must agree on whether they fail. The reported offset can vary within a failing cell. Include any additional boundaries that change the pass condition. For [pointer targets](Controls.md#reproduce-a-blocked-button-at-a-fixed-position), `RegionPanel.diagnose_stable` supplies the proof for `inputRegions`.

## Placement and constraints

### Cover a board with multi-cell pieces

```lean
import Gamelib.Verification.Cover
open Gamelib Gamelib.Motion

def board : List Point := [(0,0),(1,0),(0,1),(1,1)]
def domino := Cover.placements board board [.identity,.left] [(0,0),(1,0)]
#guard (Cover.solve (fun _ => domino) board [0,1]).length == 4
#guard !Cover.exactFit [0,1,2] [[0,1],[1,2]]
```

Supply the target cells, candidate pivots, allowed quarter turns and local shape offsets. `placements` removes duplicate footprints after sorting cells. Supply custom footprints directly for other geometries.

`Cover.exactFit_iff` characterizes exact coverage by cell membership and absence of duplicates. `Cover.solve_iff` proves that a solution appears exactly when each item has an allowed nonempty footprint in input order and the footprints cover the board exactly. The example counts both orders of the two labeled pieces. Search prunes occupied cells but enumerates all solutions, so the cost can grow exponentially.

### Check whether a design choice is forced

Two clothing slots accept several asset IDs. In this example each ID's first digit identifies its color family. The slots must use different families. The helmet can use two files, but each valid outfit has the same color scheme.

```lean
import Gamelib.Verification.Assignment.Constraints
import Gamelib.Verification.Assignment.Optimization
open Gamelib

def family (asset : Nat) := asset / 10
def compatible (a b : Nat) := family a != family b
def slots := [[11,12,21],[22]]

#guard Assignment.support compatible id slots 0 == [11,12]
#guard Assignment.solveAt compatible slots 0 (· == 21) == none
#guard Assignment.classifyBy compatible id slots == .multiple [11,22] [12,22]
#guard Assignment.classifyBy compatible family slots == .unique [11,22]

def price (asset : Nat) := if asset == 12 then 3 else 1
#guard Assignment.classifyMinimumBy compatible id slots [] [] (.additive price) ==
  .unique [11,22]
#guard Assignment.classifyMinimumBy compatible id slots [] [] (.additive family) ==
  .multiple [11,22] [12,22]

#guard Assignment.optimalSupport compatible id slots [] [] (.additive family) ==
  some (3,[[11,12],[22]])
```

`classifyBy` compares the list of keys in row order. With `id`, every distinct file ID counts. With `family`, the two helmets count as the same choice. `classifyBy_sound` proves that a unique result fixes every key across all valid assignments. An empty problem has one solution, the empty list.

`support` checks each distinct key in the requested row and returns those that work in at least one complete assignment. It returns an empty list for a missing row. For a single condition, use `solveAt` to search once.

Use `classifyMinimumBy` to compare only the least expensive assignments. With `price`, file 11 costs less than file 12, so the minimum fixes both IDs. Charging by family gives two optimal assignments with different file IDs. The search first finds a minimum, then tries to change one key at a time under that cost cap. Other rows can change too. It stops at the first alternative and may run one extra search per row.

`classifyMinimumBy_sound` proves that both witnesses have minimum cost and different key sequences, or that every minimum has the same keys as the unique result. `classifyMinimumBy_impossible_iff` rules out every feasible assignment when the result is `.impossible`.

Use `optimalSupport` to identify every fixed row, even when several assignments tie. Here the first row can use file 11 or 12 and the second must use file 22. The search computes the minimum once. For each row it keeps the first solution’s key and checks the remaining distinct keys under that cost cap. `optimalSupport_spec` proves that each listed key occurs in a minimum-cost solution and no such key is missing. A feasible empty assignment returns its score and an empty list. Infeasible inputs give `none`.

### Explain the cost of combined requests

Two rows offer variants priced in ticks. Pinning both rows to their slower variants raises the total from two ticks to five. A third request repeats the first one.

```lean
import Gamelib.Verification.Assignment.Impact
open Gamelib

def pin (p : Nat × Nat) := Assignment.Restriction.pin id p.1 p.2
def check := Assignment.requestCost (fun _ _ => true) pin [] [] (.additive id)
  [[1,2],[1,3]]

#guard check [(0,2),(1,3),(0,2)] == some (.priced 2 [2,3] 5 [(1,3),(0,2)])
#guard check [(0,1),(0,2)] == some (.conflict [(0,1),(0,2)])
#guard check [(2,1)] == none
```

- `.priced baseline choices total core` gives the minimum before the requests, one selection satisfying them and the new minimum. The core alone forces the full new minimum. Every proper sublist admits a cheaper selection. An unchanged price gives an empty core.
- `.conflict core` means the original problem has a solution but the requests prevent one. Removing any request from the core makes that smaller set feasible.
- `.impossible` means the original problem already has no solution.
- `none` indicates an invalid row index.

Counts, hard limits and the final predicate stay fixed. The solver computes the minimum before and after applying the requests. An empty request list reuses the original result. To isolate a cause, the solver can run one extra search per request. For a conflict, each search stops at the first feasible selection. For a price increase to `n`, it stops at the first selection costing at most `n - 1`. The core is minimal under deletion. A shorter explanation may exist elsewhere in the input.

For a custom optimizer that accepts a list of limits and an objective, use `Assignment.compareWithin`. It uses the same feasibility checks as `requestCost`. If the optimizer only returns a minimum for each request list, use `Assignment.compareCosts`. The theorem `compareWithin_eq` proves that both produce the same selections, prices and cores when the optimizer finds exact minima and the cost cap admits exactly the selections within its bound.

### Isolate conflicting design requests

Three player markers must use distinct colors. Each marker can use red, blue or green. A designer asks to reserve green for the environment. Any two markers can avoid green. All three cannot.

```lean
import Gamelib.Verification.Assignment.Constraints
open Gamelib

def markers := List.replicate 3 ["red","blue","green"]
def avoidGreen (i : Nat) : Assignment.Restriction String :=
  ⟨i, fun color => color != "green"⟩

#guard Assignment.solveWith (· != ·) avoidGreen markers [0,2] ==
  some ["red","green","blue"]
#guard Assignment.diagnose (· != ·) avoidGreen markers [0,1,2] ==
  .conflict [0,1,2]
#guard Assignment.diagnose (· != ·) avoidGreen markers [3] == .invalidRow 3
#guard Assignment.diagnose (· != ·) avoidGreen [["red"],["red"]] [] == .impossible
```

Supply requests in your own type and map each one to a zero-based row and a predicate. Use `Assignment.Restriction.pin key i k` to require a specific key. Multiple requests on one row must all hold.

Use `solveWith` for a witness and `diagnose` to explain failures. The diagnostic checks row indices first. It returns `.assigned` with a complete solution, `.impossible` when the original design has no solution, or `.conflict` with a nonempty sublist of requests. The original rows remain in place throughout the check.

`diagnose_sound` proves that every proper sublist of the reported conflict admits a solution. A separate conflict elsewhere in the request list can still prevent a solution. Diagnosis may rerun the search once per request.

### Minimize the cost of unmet preferences

Keep green off marker 0. Using green on marker 1 costs eight points and using it on marker 2 costs three. With three distinct colors, the cheapest assignment puts green on marker 2.

```lean
import Gamelib.Verification.Repair
open Gamelib.Assignment

def markers := List.replicate 3 ["red","blue","green"]
def avoidGreen (i : Nat) : Restriction String :=
  ⟨i, fun color => color != "green"⟩
def cost (i : Nat) := if i == 1 then 8 else 3

#guard repair (· != ·) avoidGreen cost markers [0] [1,2] ==
  .assigned ["red","blue","green"] [2] 3
#guard repair (· != ·) avoidGreen cost markers [0,1,2] [] == .impossible
#guard repair (· != ·) avoidGreen cost markers [] [3] == .invalidRow 3
#guard repairWithin (· != ·) avoidGreen cost markers [0] [1,2] 2 == none
#guard repairWithin (· != ·) avoidGreen cost markers [0] [1,2] 3 ==
  some (["red","blue","green"],3)
```

Pass required requests first, then preferences. An invalid row in either list takes precedence over infeasibility. Use `diagnose` on the required requests to investigate an `.impossible` result.

`repair_sound` proves that the assignment satisfies every required request and minimizes the sum of penalties over all such assignments. The result lists unmet preferences in input order. Each occurrence contributes its own cost, including duplicates. A zero-cost preference can still appear on the list.

Use `repairWithin` to set an inclusive cost limit. The theorem `repairWithin_iff` characterizes success by valid indices and the existence of an assignment within budget. The theorem `repairWithin_valid` proves that the returned assignment minimizes cost among all assignments that meet the requirements.

The unbounded search first tries to satisfy every request. If that fails, it splits each affected row into candidates that satisfy the next preference and candidates that violate it. It explores the satisfying group first and skips branches that cannot lower the best cost. Ties favor the first solution found. Repeated preferences still count toward the total, but each complete assignment belongs to only one branch at each split. The search can still take exponential time as the number of rows grows.

## Related guides

### [Checking interacting systems](Systems.md)

- <a name="check-a-complete-feedback-recording"></a>[Check a complete feedback recording](Systems.md#check-a-complete-feedback-recording)
- <a name="assign-each-cue-to-one-trigger"></a>[Assign each cue to one trigger](Systems.md#assign-each-cue-to-one-trigger)
- <a name="synchronize-ui-sound-and-effects"></a>[Synchronize UI, sound and effects](Systems.md#synchronize-ui-sound-and-effects)

### [Planning routes and AI behavior](Planning.md)

- <a name="find-a-reachable-goal"></a>[Find a reachable goal](Planning.md#find-a-reachable-goal)
- <a name="find-the-cheapest-action-sequence"></a>[Find the cheapest action sequence](Planning.md#find-the-cheapest-action-sequence)
- <a name="minimize-energy-under-a-deadline"></a>[Minimize energy under a deadline](Planning.md#minimize-energy-under-a-deadline)
- <a name="compare-time-and-energy-across-deadlines"></a>[Compare time and energy across deadlines](Planning.md#compare-time-and-energy-across-deadlines)
- <a name="resume-or-interrupt-a-running-behavior"></a>[Resume or interrupt a running behavior](Planning.md#resume-or-interrupt-a-running-behavior)
- <a name="detect-a-routine-that-keeps-running"></a>[Detect a routine that keeps running](Planning.md#detect-a-routine-that-keeps-running)
- <a name="query-a-distant-tick"></a>[Query a distant tick](Planning.md#query-a-distant-tick)
- <a name="find-the-maximum-reachable-value"></a>[Find the maximum reachable value](Planning.md#find-the-maximum-reachable-value)
- <a name="check-for-an-escape-from-every-reachable-state"></a>[Check for an escape from every reachable state](Planning.md#check-for-an-escape-from-every-reachable-state)
- <a name="find-the-longest-return-to-a-goal"></a>[Find the longest return to a goal](Planning.md#find-the-longest-return-to-a-goal)

### [Economy and production](Economy.md)

- <a name="sum-production-and-consumption-over-many-cycles"></a>[Sum production and consumption over many cycles](Economy.md#sum-production-and-consumption-over-many-cycles)
- <a name="size-a-reserve-for-repeated-production"></a>[Size a reserve for repeated production](Economy.md#size-a-reserve-for-repeated-production)
- <a name="find-the-first-inventory-shortage"></a>[Find the first inventory shortage](Economy.md#find-the-first-inventory-shortage)

### [Character assets and assembly](Assets.md)

- <a name="require-exactly-one-matching-accessory"></a>[Require exactly one matching accessory](Assets.md#require-exactly-one-matching-accessory)
- <a name="check-a-character-and-its-mounted-assets"></a>[Check a character and its mounted assets](Assets.md#check-a-character-and-its-mounted-assets)
- <a name="compare-mounted-assets"></a>[Compare mounted assets](Assets.md#compare-mounted-assets)
- <a name="select-compatible-assets-from-a-catalog"></a>[Select compatible assets from a catalog](Assets.md#select-compatible-assets-from-a-catalog)
- <a name="identify-conflicting-asset-rules"></a>[Identify conflicting asset rules](Assets.md#identify-conflicting-asset-rules)
- <a name="assemble-nested-assets"></a>[Assemble nested assets](Assets.md#assemble-nested-assets)
- <a name="check-a-supplied-assembly-against-the-plan"></a>[Check a supplied assembly against the plan](Assets.md#check-a-supplied-assembly-against-the-plan)
- <a name="rebuild-a-costume-after-a-rule-change"></a>[Rebuild a costume after a rule change](Assets.md#rebuild-a-costume-after-a-rule-change)

### [Audio and channel scheduling](Audio.md)

- <a name="limit-overlapping-sounds-and-effects"></a>[Limit overlapping sounds and effects](Audio.md#limit-overlapping-sounds-and-effects)
- <a name="simulate-voice-stealing-on-an-audio-bus"></a>[Simulate voice stealing on an audio bus](Audio.md#simulate-voice-stealing-on-an-audio-bus)
- <a name="guarantee-a-minimum-playback-time"></a>[Guarantee a minimum playback time](Audio.md#guarantee-a-minimum-playback-time)
- <a name="choose-effects-under-a-shared-budget"></a>[Choose effects under a shared budget](Audio.md#choose-effects-under-a-shared-budget)
- <a name="schedule-uninterrupted-clips-on-one-channel"></a>[Schedule uninterrupted clips on one channel](Audio.md#schedule-uninterrupted-clips-on-one-channel)
- <a name="play-every-clip-with-the-fewest-channels"></a>[Play every clip with the fewest channels](Audio.md#play-every-clip-with-the-fewest-channels)
- <a name="route-clips-to-eligible-channels"></a>[Route clips to eligible channels](Audio.md#route-clips-to-eligible-channels)
- <a name="keep-channel-changes-within-budget"></a>[Keep channel changes within budget](Audio.md#keep-channel-changes-within-budget)

### [Localization and captions](Text.md)

- <a name="check-translations-and-display-budgets"></a>[Check translations and display budgets](Text.md#check-translations-and-display-budgets)
- <a name="fit-translated-dialogue-into-a-text-box"></a>[Fit translated dialogue into a text box](Text.md#fit-translated-dialogue-into-a-text-box)
- <a name="size-one-dialogue-box-for-several-translations"></a>[Size one dialogue box for several translations](Text.md#size-one-dialogue-box-for-several-translations)
- <a name="check-captions-against-audible-playback"></a>[Check captions against audible playback](Text.md#check-captions-against-audible-playback)
- <a name="size-a-panel-for-overlapping-captions"></a>[Size a panel for overlapping captions](Text.md#size-a-panel-for-overlapping-captions)
- <a name="share-a-caption-panel-across-locales"></a>[Share a caption panel across locales](Text.md#share-a-caption-panel-across-locales)
