import VersoManual
import Gamelib.Verification.DesignDiff
import Gamelib.Core.ConditionalModifier
import Gamelib.Core.Modifier.Endpoints
import Gamelib.Core.Modifier.Tuning
import Gamelib.Core.ModifierFrontier
import Gamelib.Core.Probability
import Gamelib.Core.SublistCost
import Gamelib.Core.SublistCost.Length
import Gamelib.Interaction.Access
import Gamelib.Interaction.Consumption
import Gamelib.Interaction.HeldReplay
import Gamelib.Interaction.InputIndex
import Gamelib.Interaction.Rhythm.Cues
import Gamelib.Interaction.Rhythm.Playability
import Gamelib.Interaction.Rhythm.Tempo
import Gamelib.Interaction.TapPlan
import Gamelib.Interaction.TapPlan.Held
import Gamelib.Interaction.TapPlan.Instant
import Gamelib.Interaction.TapPlan.Repair
import Gamelib.Interaction.TapPlan.Spaced
import Gamelib.Interaction.TapPlan.Spaced.Diagnosis
import Gamelib.Interaction.TapReplay
import Gamelib.Physics.Capsule
import Gamelib.Physics.Contact
import Gamelib.Physics.Drag.Auto
import Gamelib.Presentation.RGB
import Gamelib.Presentation.Representation.ColorConflict
import Gamelib.Presentation.SlotBatch
import Gamelib.Presentation.Template
import Gamelib.Simulation.Policy
import Gamelib.Simulation.ReadyCheck
import Gamelib.Simulation.ReadyCheck.Delivery
import Gamelib.Simulation.Session
import Gamelib.Space.CameraRoute
import Gamelib.Space.CameraShake
import Gamelib.Space.Clearance
import Gamelib.Space.Crossing
import Gamelib.Space.Crossing.Gate
import Gamelib.Space.Crossing.Path
import Gamelib.Space.Framing
import Gamelib.Space.Interpolation.Camera
import Gamelib.Space.Interpolation.Collisions
import Gamelib.Space.Occlusion
import Gamelib.Space.Passage
import Gamelib.Space.PhasePlan
import Gamelib.Space.ShakeReview
import Gamelib.Space.ShakeTransition
import Gamelib.Space.Traffic
import Gamelib.Space.Zoom
import Gamelib.Tactic.Core
import Gamelib.Tactic.Space
import Gamelib.Time.Admission
import Gamelib.Time.BoundedRate
import Gamelib.Time.BoundedRate.Basic
import Gamelib.Time.Capacity.Peak
import Gamelib.Time.Channels
import Gamelib.Time.Clock
import Gamelib.Time.Order.Index
import Gamelib.Time.Routing
import Gamelib.Time.Runs
import Gamelib.Time.Settings
import Gamelib.Time.Settings.Compact
import Gamelib.Time.Settings.Cursor
import Gamelib.Time.Settings.Sampling
import Gamelib.Time.TickGrid
import Gamelib.Time.TickGrid.Rate
import Gamelib.Time.TimeTrial.Step
import Gamelib.Time.TimedModifier
import Gamelib.Verification.Assignment.Constraints
import Gamelib.Verification.Assignment.Deletion
import Gamelib.Verification.Assignment.Impact
import Gamelib.Verification.Assignment.Optimization
import Gamelib.Verification.Assignment.Prefix
import Gamelib.Verification.Cover
import Gamelib.Verification.Repair

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Modeling game systems" =>
%%%
tag := "modeling"
%%%

# Model rules and check assumptions
%%%
tag := "modeling-model-rules-and-check-assumptions"
%%%

## Check a balance change and its dependent rules
%%%
tag := "modeling-design-review"
%%%

A heavy strike now costs nine stamina instead of eight. The training bar holds 24, so the third strike fails. The veteran bar holds 30. Compare both revisions and keep the wrist clearance rule open until a pose is available.

Import `Gamelib.Verification.DesignDiff`.

```lean
namespace ModelingExamples.Strike
open Gamelib Gamelib.DesignDoc

def reserve (cost : Nat) : Requirement Nat :=
  ⟨"A strike cannot spend more stamina than is available",fun n => min cost n ≤ n⟩

def enough : Check (Nat × Nat) :=
  ⟨"A full bar pays for three strikes",fun (cost,bar) => 3 * cost ≤ bar⟩

def proposal (cost : Nat) : List (Row String) := [
  { key := "cost", label := "Heavy strike", content := .parameter cost "stamina" },
  { key := "blade", label := "Steel blade", content := .asset "v2" },
  requirement "reserve" (reserve cost) (.proof "Nat.min_le_right" (Nat.min_le_right cost)) ["cost"],
  checked "combo" enough "Training / veteran" [(cost,24),(cost,30)] ["cost"],
  checked "budget" ⟨"Strike has a positive cost",fun n : Nat => 0 < n⟩
    "Current cost" [cost] ["cost"],
  requirement "pose" (⟨"Wrist clearance reaches two units",fun d : Nat => 2 ≤ d⟩ :
    Requirement Nat) .pending ["combo","blade"]]

def draft := proposal 9
#guard coverage draft == ⟨1,1,1,1⟩
#guard issues draft == [.failed "combo" "Training / veteran" [0]]
#guard repairs [enough] [("reduce cost",(8,24)),("unchanged",(9,24))] ==
  [("reduce cost",(8,24))]
#guard (diff (proposal 8) draft).toOption.any fun report =>
  report.edits.map (·.key) == ["cost","combo"] && report.affected.contains ("pose",1)

end ModelingExamples.Strike
```

{name Gamelib.DesignDoc.requirement}`DesignDoc.requirement` ties a proof to the declared predicate. {name Gamelib.DesignDoc.checked}`DesignDoc.checked` runs the check on the listed inputs. A failed index starts at zero. An empty sample counts as unchecked. {name Gamelib.DesignDoc.repairs}`DesignDoc.repairs` keeps the supplied candidates that pass every listed check.

{name Gamelib.DesignDoc.diff}`DesignDoc.diff` compares snapshots by key. Give each changed implementation a new `revision` when the change leaves the displayed results unchanged. {name Gamelib.DesignDoc.impact}`DesignDoc.impact` follows declared dependencies. Here a change to the combo calls for reviewing the pose, even though its status remains unchecked.

## Give content a checked type
%%%
tag := "modeling-give-content-a-checked-type"
%%%

Use a channel type for the kinds of output your game supports. A slot accepts an identifier only when the catalog lists it once and includes the requested channel.

Import `Gamelib.Presentation.Template`.

```lean
namespace ModelingExamples.GiveContentACheckedType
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
end ModelingExamples.GiveContentACheckedType
```

Each `derive` applies its edit after the parent builds the value. Use `adapt` to change the input type. Use `generate` to retain the full distribution. For reproducible samples, `sample` reduces each supplied number modulo the total weight. Uniform sampling requires uniform residues.

For a known value, use `rule.certify` with evidence that the check passes. For values loaded at runtime, `rule.validate` returns an optional `Checked rule`. A `Ref scope` proves membership only. Use `SlotRef` when duplicate identifiers must fail. An `Inventory Item n` counts list entries, including duplicates.

## Bind asset IDs from a loadout
%%%
tag := "modeling-bind-runtime-slots"
%%%

A saved loadout names the model and sound for an item. Bind each ID to the
requested channel before building the item. The same ID can fill two slots
if one catalog row declares both channels.

Import `Gamelib.Presentation.SlotBatch`.

```lean
namespace ModelingExamples.LoadoutSlots
open Gamelib

def assets : Catalog String String :=
  ⟨[("saber", ["model","icon"]), ("swing", ["sound"]),
    ("old", ["icon"]), ("old", ["model"])]⟩

def model (id : String) :
    Except BindingIssue (SlotRef assets "model") :=
  assets.bindSlot id "model"

#guard ((model "saber").toOption.map (·.id)) == some "saber"
#guard (model "old").toOption.isNone

def loadout := [("saber","model"), ("swing","sound"),
  ("saber","icon")]

#guard (assets.bindSlots loadout).toOption.map
  (List.map Catalog.BoundSlot.request) == some loadout

def problem := match assets.bindSlots
    [("saber","model"), ("saber","sound"),
     ("retired","icon")] with
  | .error e => some e
  | .ok _ => none

#guard problem == some ⟨1,"saber","sound",.wrongChannel⟩
end ModelingExamples.LoadoutSlots
```

The second request fails before the missing `retired` icon. The zero-based
index counts repeated requests separately. Two declarations for `old`
make the ID ambiguous even though only one lists the model channel.

Use {name Gamelib.Catalog.bindSlot}`Catalog.bindSlot` for one ID. For a nonempty batch,
{name Gamelib.Catalog.bindSlots}`Catalog.bindSlots` builds one catalog index
using the ID order. A successful result retains the request order and
multiplicity, as {name Gamelib.Catalog.bindSlots_ok_iff}`bindSlots_ok_iff` proves.
A failure returns no partial loadout. {name Gamelib.Catalog.bindSlots_error_at}`bindSlots_error_at`
identifies the rejected request and proves that all earlier requests passed.

## Audit every loadout binding
%%%
tag := "modeling-audit-loadout"
%%%

An editor can show the artist all invalid bindings from one import. Keep
duplicate requests so each message points to its own row in the loadout.

Import `Gamelib.Presentation.SlotBatch`.

```lean
namespace ModelingExamples.AuditLoadout
open Gamelib

def assets : Catalog String String :=
  ⟨[("saber", ["model"]), ("bell", ["sound"]),
    ("old", ["model"]), ("old", ["icon"])]⟩

def rows := [("saber","model"), ("saber","sound"),
  ("old","icon"), ("lost","model"), ("saber","sound")]

#guard assets.slotErrors rows ==
  [⟨1,"saber","sound",.wrongChannel⟩,
   ⟨2,"old","icon",.ambiguous⟩,
   ⟨3,"lost","model",.missing⟩,
   ⟨4,"saber","sound",.wrongChannel⟩]

def index := assets.prepare
#guard index.slotErrors rows == assets.slotErrors rows
#guard index.slotErrors [("bell","sound")] == []
end ModelingExamples.AuditLoadout
```

{name Gamelib.Catalog.slotErrors}`Catalog.slotErrors` reports problems in request order.
The first error agrees with {name Gamelib.Catalog.bindSlots}`bindSlots`, which
returns typed references when the report is empty. For several loadouts
using the same catalog, prepare the index once and reuse
{name Gamelib.Catalog.Prepared.slotErrors}`Prepared.slotErrors`. Build a new index
when catalog entries change.

## Limit a blade tint to approved swatches
%%%
tag := "modeling-swatch-budget"
%%%

Both approved swatches differ from the blade tint by 3 green levels and 4 blue levels.
Their squared RGB distance is `3² + 4² = 25`. This measures changes in byte values.
It does not predict how different the colors will look.

Import `Gamelib.Presentation.RGB`.

```lean
namespace ModelingExamples.BladeTint
open Gamelib

def blade : RGB := ⟨0,100,220⟩
def dark : RGB := ⟨0,97,216⟩
def light : RGB := ⟨0,103,224⟩

example : blade.nearest? [dark,light] = some dark := by
  apply (blade.nearest?_eq_some_iff [dark,light] dark).mpr
  decide

#guard blade.nearestWithin? [dark,light] 24 == none
#guard blade.nearestWithin? [dark,light] 25 == some dark
#guard blade.nearestWithin? [light,dark] 25 == some light
#guard blade.nearestWithin? [dark,light] 0 == none
#guard blade.nearestWithin? [dark,blade] 0 == some blade
end ModelingExamples.BladeTint
```

{name Gamelib.RGB.nearest?_eq_some_iff}`RGB.nearest?_eq_some_iff` checks two conditions. No swatch is closer, and `dark` comes first among swatches at the winning distance. For a custom score, use {name Gamelib.minOn?_eq_some_iff}`minOn?_eq_some_iff` from `Gamelib.Core.Minimum`.

{name Gamelib.RGB.nearestWithin?}`RGB.nearestWithin?` accepts the limit itself and breaks ties
in list order. Set the limit to zero to require an exact match.

## Find incompatible blade palettes
%%%
tag := "modeling-color-conflict"
%%%

The blade must match its faction, weapon class and rarity. Each pair of palettes shares a
color, but no tint satisfies all three.

Import `Gamelib.Presentation.Representation.ColorConflict`.

```lean
namespace ModelingExamples.BladePalettes
open Gamelib

abbrev Rule := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def ice : RGB := ⟨180,220,255⟩
def amber : RGB := ⟨230,160,50⟩
def blade : Asset String (Visual String String RGB) :=
  ⟨"blade","Falcon",⟨"sword","steel",blue⟩⟩
def faction : Rule := .palette [blue,ice]
def weapon : Rule := .palette [ice,amber]
def rarity : Rule := .palette [blue,amber]
def rules : List Rule := [.material "steel",faction,weapon,rarity]

#guard VisualRule.colorConflict? rules blade == some [1,2,3]
#guard VisualRule.singleColorRepairs? rules blade == some [1,2,3]
#guard VisualRule.repairColor? (rules.eraseIdx 3) blade == some ice

def bronzeOnly := rules ++ [.material "bronze"]
#guard VisualRule.colorConflict? bronzeOnly blade == some [1,2,3]
#guard VisualRule.singleColorRepairs? bronzeOnly blade == some []
end ModelingExamples.BladePalettes
```

{name Gamelib.VisualRule.colorConflict?}`VisualRule.colorConflict?` reports zero-based indices
from the first failing prefix. Removing any one of those three rules resolves that conflict.
{name Gamelib.VisualRule.singleColorRepairs?}`VisualRule.singleColorRepairs?` checks the full list.
Once the bronze requirement appears, no single deletion suffices. Recoloring leaves the blade's steel material intact.

## Combine stat modifiers
%%%
tag := "modeling-combine-stat-modifiers"
%%%

A runner starts at 8 cells per second. Equipment can add 4, terrain changes the result by a factor of 3/4 or 3/2, and a final speed cap limits movement to 16. The fastest combination reaches 18 before the cap. Its trace shows where the extra speed is lost.

Import `Gamelib.Core.Modifier.Tuning`.

```lean
namespace ModelingExamples.CombineStatModifiers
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
private def checkResult1 : Bool :=
  match Modifier.bounds speed.initial capped with
    | none => false
    | some b =>
      b.low.value == 6 && b.high.value == 16 &&
      b.high.trace.map (fun x => (x.1.id,x.2)) == [(.boots,12),(.downhill,18),(.cap,16)]
#guard checkResult1
end ModelingExamples.CombineStatModifiers
```

`Modifier.run` applies a list of changes from left to right. Use `add`, `multiply`, `set`, `atLeast` and `atMost` for exact rational arithmetic. Place `round .down` or `round .up` at the point where the design requires a floor or ceiling. For example, rounding −1.5 down gives −2.

Each stage selects one alternative independently. Put mutually exclusive options in the same stage. Use an empty change list for an optional effect and a single choice for a mandatory step. To keep several changes together, put them in one choice. An empty stage makes the table infeasible. With no stages, the only result is the base value.

`Modifier.bounds` keeps two attainable results per stage. Each choice preserves or reverses order, so applying it to both endpoints suffices even for negative multipliers. `bounds_spec` proves both extremes occur in `Modifier.outcomes` and enclose every outcome. Intermediate values can be unreachable. Use `outcomes` to enumerate small tables and `outcomes_trace` to verify each step of a returned path.

`Tuning.validWith_iff` checks the base and every final result against the inclusive limits and requires a choice at every stage. Temporary values may exceed the limits, as the speed of 18 does here.

## Pick a spawn tick around other events
%%%
tag := "modeling-spawn-tick"
%%%

A festival merchant can appear on ticks 10 through 16. The opening cutscene blocks ticks 10 and 11. Each of two stage lights costs one point of visual overlap while active. A fireworks burst costs four points and a parade costs three. Choose the earliest allowed tick with the lowest total cost.

Import `Gamelib.Core.NatRange`, `Gamelib.Core.IndexedSearch`, `Gamelib.Time.Schedule.Window`.

```lean
namespace ModelingExamples.SpawnTick
open Gamelib

def schedule : List (Window × Option Nat) :=
  [(⟨10,12,by decide⟩, none),
   (⟨11,16,by decide⟩, some 1),
   (⟨12,13,by decide⟩, some 4),
   (⟨11,16,by decide⟩, some 1),
   (⟨15,17,by decide⟩, some 3)]

def cost (tick : Nat) : Option Nat := do
  let active := schedule.filter fun row => row.1.active tick
  let penalties ← active.mapM Prod.snd
  return penalties.sum

def spawn := NatRange.minCost? cost 10 7
def overlaps := spawn.map fun tick => indicesWhere (fun row => row.1.active tick) schedule

#guard (List.range' 10 7).map cost == [none, none, some 6, some 2, some 2, some 5, some 3]
#guard spawn == some 13
#guard overlaps == some [1,3]
#guard NatRange.minCost? cost 10 2 == none

end ModelingExamples.SpawnTick
```

The fireworks end at tick 13. Both lights remain active at ticks 13 and 14. By {name Gamelib.NatRange.minCost_spec}`NatRange.minCost_spec`, the earlier tick wins the tie. The last check restricts the search to the cutscene, so no tick qualifies.

Use {name Gamelib.indicesWhere}`indicesWhere` on the original schedule to identify the two lights. Their windows and costs match, but each keeps its own zero-based row number.

## Schedule temporary stat changes
%%%
tag := "modeling-schedule-temporary-stat-changes"
%%%

A runner starts at speed 8. A bonus adds 2 for ten ticks. At tick 3, a shorter bonus replaces it and doubles the base speed. When the replacement ends at tick 5, speed returns to 8.

Import `Gamelib.Time.TimedModifier.Admission`, `Gamelib.Time.TimedModifier.Stats`.

```lean
namespace ModelingExamples.ScheduleTemporaryStatChanges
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

def baseSpeeds : Interval Rat := ⟨7, 9, by decide⟩
#guard firstRangeFailure? pace baseSpeeds ⟨7, 16, by decide⟩ == some 3
#guard value pace 9 3 == 18
#guard valueInRange pace baseSpeeds ⟨7, 16, by decide⟩ 2
#guard !valueInRange pace baseSpeeds ⟨7, 16, by decide⟩ 3
#guard firstRangeFailure? pace baseSpeeds ⟨7, 18, by decide⟩ == none

example (allowed : Interval Rat) (deadline : Nat) :
    (firstRangeFailure? pace baseSpeeds allowed).any (· ≤ deadline) ↔
      ∃ t ≤ deadline, ∃ x, baseSpeeds.contains x ∧ ¬ allowed.contains (value pace x t) :=
  (firstRangeFailure_first pace baseSpeeds allowed).by_deadline deadline

#guard total pace 8 2 4 == 50
#guard uptime pace 8 (· ≥ 10) 8 == 5
end ModelingExamples.ScheduleTemporaryStatChanges
```

Choose a rule per key. Include the source in the key if two sources should act independently.

:::table +header
*
  * Rule
  * What happens at the start tick
*
  * `.stack`
  * Add the new effect alongside all active effects.
*
  * `.replace`
  * End all active effects with this key and append the new effect.
*
  * `.limit n`
  * Admit the effect if fewer than n effects with this key remain active. Drop any excess request permanently.
:::

Use one tick unit. Each window includes its start and excludes its stop. `compile` sorts by start time and preserves input order for ties. `value` applies the active lists in that order to the base. With `.stack`, the example would give 20 at tick 3 and 10 at tick 5. With `.limit 1`, the second request would never take effect.

Use `active` to inspect original requests. The booking's `slot` records its effective lifetime after replacements. `count_limit` proves the cap at every tick. `firstFailure_spec` proves that a returned tick is the earliest failure and that `none` covers all ticks, including tick zero and the time after all effects expire. The check evaluates the stat at zero and at window boundaries. Its cost depends on the number of bookings and distinct boundaries.

For one tick, import `Gamelib.Time.TimedModifier.Value` and call `valueInRange plan bases allowed tick`. The check scans the plan once and evaluates the active effects at the endpoints. It skips the second evaluation when the first endpoint fails or both endpoints coincide. The theorem `valueInRange_iff` covers every rational base between them.

For base speeds from 7 through 9, the replacement doubles the fastest runner’s speed to 18 at tick 3. A cap of 16 passes for the original runner but fails for the group. `firstRangeFailure_spec` proves that one endpoint fails at the reported tick and every starting value passes at all earlier ticks. A result of `none` covers every rational starting value in the closed interval at every tick.

Use `firstRangeFailure_first` with `by_deadline` to check for a violation through an inclusive tick. In this example, tick 2 passes and tick 3 fails. For a single base, use `firstFailure_first`. Both deadlines use absolute ticks.

`Modifier.run_range_iff` justifies testing both endpoints even when a negative multiplier reverses their order. The check concerns the final stat at each tick. Rounding can leave gaps between attainable results.

The compiled implementation of `compile` groups consecutive expired bookings and unrestricted stacks. It keeps their output order and skips the group contents during later admission checks. Lean proves that this produces the same booking list as applying `admit` in order. When many limited or replaceable effects remain active together, compilation can still take quadratic time. This optimization applies to building the plan. A single `active` query scans the resulting bookings. The compiled versions of `total`, `uptime`, `firstFailure?` and `timeTo?` each reuse a {ref "transitions-query-one-calendar-at-many-ticks"}[booking index] across the boundaries they check.

For a rate in units per tick, use `total plan base start duration`. In the example, ticks 2 through 5 contribute 10 + 16 + 16 + 8 = 50 distance units. If speeds use units per second and the clock runs at 60 ticks per second, divide the sum by 60 to get distance. The sum keeps signed fractions. Use `uptime plan base ok stop` to count ticks in `[0, stop)` where the stat meets a condition.

`total_eq` and `uptime_eq` prove agreement with tick-by-tick evaluation. `total_split` lets you add adjacent intervals. For a rate derived from an arbitrary list of active tasks, use `Capacity.integralRatOn owner bookings start duration rate`. The rate function also receives the empty list during gaps.

## Explain a blocked or replaced effect
%%%
tag := "modeling-explain-a-blocked-or-replaced-effect"
%%%

Use `TimedEffect.audit` when several requests share a key. Each entry pairs the original zero-based input index with the decision at admission. The log follows start time and keeps input order for ties. In this example, request 1 starts first. Request 0 arrives while it still occupies the only slot. Request 2 arrives at the exact tick when request 1 expires.

Import `Gamelib.Time.TimedModifier.Audit`, `Gamelib.Time.TimedModifier.Stats`.

```lean
namespace ModelingExamples.ExplainABlockedOrReplacedEffect
open Gamelib Gamelib.TimedEffect

def boosts : List (TimedEffect String (List Modifier)) :=
  [⟨"pace", { start := 2, stop := 7 }, [.add 3]⟩,
   ⟨"pace", { start := 0, stop := 4 }, [.add 3]⟩,
   ⟨"pace", { start := 4, stop := 8 }, [.add 3]⟩]

def limited := audit (fun _ => .limit 1) boosts
#guard limited.entries == [(1,.accepted),(0,.blocked 1 [1]),(2,.accepted)]
#guard limited.decision? 0 == some (.blocked 1 [1])
#guard limited.decision? 3 == none
#guard limited.firstBlocked? == some (0,.blocked 1 [1])
#guard value (mapPlan Prod.snd limited.plan) 8 4 == 11

def refreshed := audit (fun _ => .replace) boosts
#guard refreshed.firstBlocked? == none
#guard refreshed.decision? 0 == some (.replaced [1])
#guard refreshed.entries == [(1,.accepted),(0,.replaced [1]),(2,.replaced [0])]
#guard refreshed.plan.map (fun b => (b.task.payload.1,b.slot.stop)) ==
  [(1,2),(0,4),(2,8)]

def windows := boosts.map (mapPayload fun _ => ())
#guard (audit (fun _ => .limit 1) windows).entries == limited.entries
end ModelingExamples.ExplainABlockedOrReplacedEffect
```

`.blocked n ids` lists the requests occupying the n slots. A zero limit blocks every request with an empty list of occupants. `.replaced ids` means the incoming request took effect and ended the listed requests. If two replacements start together, the earlier one can disappear from the plan while retaining its log entry.

`decision? 0` finds the first input even though it appears second in the log. For a report produced by `audit`, `audit_decision?_eq_none_iff` proves that a lookup fails exactly when the index is outside the input list. `firstBlocked?` returns the first blocked entry in admission order. It returns `none` when every request was accepted or replaced an earlier one. Both queries scan the log.

`audit_sources` proves that each input index occurs once. `audit_entry` relates each decision to the plan immediately before that request. `blocked_iff` and `replaced_iff` identify the active requests involved. Use `mapPlan Prod.snd` to strip the indices from the plan. `audit_plan` proves that this gives the same bookings as `compile`.

Use `mapPayload` to remove stat changes while keeping keys and windows. `audit_map` proves that every decision and source index stays the same. The active effects can still produce different stat values. For just the payload and index operations, import `Gamelib.Time.TimedModifier.Payload`. For large batches, import `Gamelib.Time.TimedModifier.Compilation` to enable the verified sweep for both `compile` and `audit`.

## Size a stack limit
%%%
tag := "modeling-size-a-stack-limit"
%%%

Count the original requests before any rejections. A plan compiled with two slots can show at most two active effects, even when three requests need a slot at once.

Import `Gamelib.Time.TimedModifier.Limits`.

```lean
namespace ModelingExamples.SizeAStackLimit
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

example (fits : requiredLimit requests "light" ≤ 3) (t : Nat) :
    count (compile (rules 3) requests) "light" t = demand requests "light" t :=
  (count_eq_demand_iff (rules 3) requests "light" 3 rfl).mpr fits t
end ModelingExamples.SizeAStackLimit
```

`count_le_demand` bounds the active count by the original demand for every policy. For a limited group, `count_eq_demand_iff` lets you check one peak to prove equality at every tick. Other groups can still reject requests. For a stacking group, use `count_stack` without a capacity check.

Three lights overlap at ticks 3 and 4. `peakTick` returns the first of those ticks. `peakSources` lists the original indices in input order. Green ends when white starts, so white can reuse its slot. An unused key has a required limit of zero, a peak tick of zero and no sources.

`peakSources_length` proves that the listed requests account for the required limit. `noBlocks_iff` proves that the audit has no rejections exactly when each key with a `.limit` rule has at least its required number of slots. A replacement can shorten an earlier effect even when `noBlocks` holds.

## Fit the most requests into a fixed number of slots
%%%
tag := "modeling-fit-the-most-requests-into-a-fixed-number-of-slots"
%%%

Use `TimedEffect.selectKey` when the full schedule is known and each completed request counts equally. A single long light effect occupies the only slot from tick 0 to tick 8. If you can omit it before playback, two shorter effects can share that slot.

Import `Gamelib.Time.TimedModifier.Selection`, `Gamelib.Time.TimedModifier.Audit`.

```lean
namespace ModelingExamples.FitTheMostRequestsIntoAFixedNumberOfSlots
open Gamelib Gamelib.TimedEffect

def lights : List (TimedEffect String String) :=
  [⟨"light", { start := 0, stop := 8 }, "long"⟩,
   ⟨"light", { start := 4, stop := 7 }, "late"⟩,
   ⟨"light", { start := 1, stop := 4 }, "early"⟩]

def selected := selectKey lights "light" 1

#guard (compile (fun _ => .limit 1) lights).length == 1
#guard selectSources lights "light" 1 == [1,2]
#guard selected.map (·.payload) == ["late","early"]
#guard selectSources lights "light" 2 == [0,1,2]
#guard (audit (fun _ => .limit 1) selected).noBlocks
end ModelingExamples.FitTheMostRequestsIntoAFixedNumberOfSlots
```

`compile` processes requests as they arrive and keeps the long effect. `selectKey` plans ahead for one key and returns the selected requests in original input order. Pass the result to `compile` to schedule them by start tick. With two slots all three lights fit. By `selectKey_eq_filter_iff`, the planner keeps every request for a key exactly when the limit covers its peak demand.

Use `selectSources` to distinguish duplicate requests. It counts from zero before filtering by key. `selectSources_lookup` proves that looking up those indices in the original list recovers the selected requests in order. Changing only the payloads leaves the indices unchanged (`selectSources_map`).

For any item type, `Window.select slot limit items` accepts a function from an item to its window. The planner considers starts in chronological order, breaking ties by input order. On overflow it discards the request that ends last. Among equal finishes it discards the most recently considered request. It returns the selected requests in input order with their windows intact.

With zero slots, compiled code immediately returns an empty list ({name Gamelib.Window.select_zero}`Window.select_zero`). With at least one slot per request, it returns the original list even if all windows overlap ({name Gamelib.Window.select_of_length_le}`Window.select_of_length_le`).

When requests outnumber the available slots, the planner scans active requests directly for pools of up to 32 slots. For larger pools, it groups requests by stop tick in a tree. Each branch stores a count so the planner can skip whole groups when counting active requests. A request that stops when another starts frees its slot in time. Both paths use the same eviction rule and return the same input positions.

`Window.select_optimal` proves that the result fits the limit and no feasible sublist contains more requests. `Window.select_finished` proves the same bound for completions by any deadline. For one key, use `selectKey_finished` with a sublist of that key's requests and a bound on its `requiredLimit`. A request counts as complete at its stop tick. For a single slot with different values per request, see {ref "audio-schedule-uninterrupted-clips-on-one-channel"}[weighted playback].

## Find the first time a total reaches a target
%%%
tag := "modeling-find-the-first-time-a-total-reaches-a-target"
%%%

A meter gains 5/2 units per tick from tick 3 through tick 4. It then loses 9 per tick for three ticks. The meter starts at zero and permits negative balances.

Import `Gamelib.Time.TimedModifier.Admission`, `Gamelib.Time.TimedModifier.Stats`.

```lean
namespace ModelingExamples.FindTheFirstTimeATotalReachesATarget
open Gamelib Gamelib.TimedEffect

def changes : List (TimedEffect Unit (List Modifier)) :=
  [⟨(), { start := 3, stop := 5 }, [.set (5/2)]⟩,
   ⟨(), { start := 5, stop := 8 }, [.set (-9)]⟩]

def meter := compile (fun _ => .stack) changes

#guard timeTo? meter 0 3 5 == some 2
#guard timeTo? meter 0 3 (51/10) == none
#guard total meter 0 3 5 == -22
#guard (timeTo? meter 0 3 5).any (· ≤ 5)

example (bound : Nat) :
    (timeTo? meter 0 3 5).any (· ≤ bound) ↔
      ∃ d ≤ bound, 5 ≤ total meter 0 3 d :=
  (timeTo_first meter 0 3 5).by_deadline bound
end ModelingExamples.FindTheFirstTimeATotalReachesATarget
```

`timeTo? plan base start goal` returns *elapsed ticks*. Starting at tick 3, the meter reaches 5 after two ticks, at tick 5. At tick 8 the total is −22. Use `(timeTo_first meter 0 3 5).by_deadline` to check whether the total reached 5 at any point up to and including the deadline. Measure the deadline in ticks from the start. The base rate resumes after the last effect. For a nonzero starting balance, subtract it from the goal. A target of zero or less takes zero ticks.

`timeTo_spec` proves that the returned duration reaches the target and every shorter duration falls below it. A result of `none` rules out every finite duration. The search checks rate changes in time order and rounds the required duration up within a positive-rate interval. For a rate computed from active bookings, use `Capacity.firstTotal? owner bookings rate start goal`.

## Keep a resource within its limits
%%%
tag := "modeling-keep-a-resource-within-its-limits"
%%%

For a fixed rate, call `advance` to get the level after a delay or `waitFor` to find the first tick that meets a threshold. At 2/3 of a point per tick, stamina needs three ticks to rise from 8 to 10. The cap makes 11 unreachable.

Import `Gamelib.Time.BoundedRate.Basic`.

```lean
namespace ModelingExamples.FixedRecovery
open Gamelib

def stamina : Tuning := ⟨"stamina","points",0,8,10⟩
def initial := stamina.initialLevel (by decide)

#guard initial.waitFor (2/3) (.atLeast 10) == some 3
#guard initial.waitFor (2/3) (.atLeast 11) == none
#guard initial.waitFor (-1) (.atMost 8) == some 0
#guard (initial.advance (2/3) 4).val == 10
end ModelingExamples.FixedRecovery
```

For a changing rate, apply each update to the level left by the previous one. Stamina starts at 8 and caps at 10. Five ticks of recovery at 3 per tick fill the meter. The next tick costs 4 and leaves 6. The meter discards recovery above 10.

Import `Gamelib.Time.BoundedRate`, `Gamelib.Time.TimedModifier.Admission`.

```lean
namespace ModelingExamples.KeepAResourceWithinItsLimits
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
end ModelingExamples.KeepAResourceWithinItsLimits
```

Pass the base rate, starting level, start tick and duration to `balance` after the plan. Modifiers change the rate. Each tick adds that rate to the level and discards any excess at either limit. The base rate resumes at tick 10. Use `total` and `timeTo?` for totals that carry the full surplus or deficit forward.

Use `timeToLevel?` with `.atLeast` for recovery or `.atMost` for depletion. Both include equality. Stamina reaches zero at tick 8. From the saved level at tick 6, that takes two more ticks. A condition that already holds takes zero ticks. The result is `none` if the threshold stays out of reach, even after the last effect ends. The deadline check above includes a crossing followed by recovery.

A `Tuning.Level` contains the value and a proof that it lies within the row's limits. `initialLevel` requires a valid row. For fractional literals, `by decide +kernel` can discharge the validity check. `balance_eq` proves agreement with per-tick updates. `balance_add` proves that resuming from a saved level at the next tick gives the same result as one continuous calculation.

For other state types, `Capacity.foldSpans` passes the current state, active tasks and elapsed ticks to an update function. `foldSpans_eq` requires two laws. A zero-length update preserves the state. An update of length d + 1 must equal an update of length d followed by one tick with the same tasks.

To search for a condition on a custom state, pass the same update function and a solver to `Capacity.firstState?`. The solver returns the first elapsed tick count assuming the current tasks stay active indefinitely. The search accepts a hit through the end of the current interval. For a later hit, it advances the state to the next boundary and asks the solver again. `firstState_spec` requires the two update laws and a `Capacity.FirstAt` proof for the solver.

## Restrict modifier combinations
%%%
tag := "modeling-restrict-modifier-combinations"
%%%

Use `Modifier.Policy` when an earlier choice changes which later effects are available. A runner can choose light shoes for a speed bonus of 2 or skates for a bonus of 1. Only skates unlock the glide multiplier. The fastest allowed result is 18. Combining light shoes with glide would give 20, but the policy rejects that path.

Import `Gamelib.Core.Modifier.Tuning`.

```lean
namespace ModelingExamples.RestrictModifierCombinations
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
private def checkResult1 : Bool :=
  match terrain.bounds 8 stages with
    | none => false
    | some b => b.high.value == 18 && b.high.trace.map (·.1.id) == [.skates,.glide]
#guard checkResult1
end ModelingExamples.RestrictModifierCombinations
```

`next` returns the next state or `none` to reject a choice. Set `accept` to require a final state. By default all final states qualify. `finish?` replays a trace and returns its state before the final check. `permits` also checks `accept`.

The search keeps attainable low and high values for each reachable state. The state needs decidable equality and a hash function. Include every fact that affects later choices in the state. The policy sees each choice and its changes, with no direct access to the running stat. Keeping a separate state for every history can still require exponentially many states.

`Policy.bounds_spec` proves the extrema agree with enumerating all permitted paths. If several paths tie, the search returns one witness for each extreme. `Tuning.validUnder` requires a valid base, at least one permitted path and every permitted final value in range.

## Share a budget across stages
%%%
tag := "modeling-share-a-budget-across-stages"
%%%

The two upgrades below cost two points each. With three points the player can buy either upgrade. Spending on the multiplier gives the highest value of 16.

Import `Gamelib.Core.Modifier.Endpoints`.

```lean
namespace ModelingExamples.ShareABudgetAcrossStages
open Gamelib.Modifier

inductive Upgrade where
  | skip | boost | double
  deriving DecidableEq

def upgrades : List (Stage Upgrade) :=
  [[⟨.skip,[]⟩, ⟨.boost,[.add 4]⟩], [⟨.skip,[]⟩, ⟨.double,[.multiply 2]⟩]]

def points := Policy.budget 3 fun c : Choice Upgrade => if c.id == .skip then 0 else 2
private def checkResult1 : Bool :=
  match points.bounds 8 upgrades with
    | none => false
    | some b => b.low.value == 8 && b.high.value == 16 && points.finish? b.high == some 1
#guard checkResult1

def spendAll := { points with accept := fun left => left == 0 }
#guard (spendAll.bounds 8 upgrades).isNone
end ModelingExamples.ShareABudgetAcrossStages
```

`Policy.budget_permits` proves that the default budget policy permits exactly those traces whose total cost fits the cap. Replacing `accept` above requires exact spending, so no path qualifies.

## Trigger a modifier at a stat threshold
%%%
tag := "modeling-trigger-a-modifier-at-a-stat-threshold"
%%%

A runner can enter a boost zone at speed 4, 6 or 8. Only speeds from 5 through 7 unlock a triple-speed boost. The fastest exit comes from the middle entry speed. Keeping only the lowest and highest entry speeds would lose this path.

Import `Gamelib.Core.ConditionalModifier`.

```lean
namespace ModelingExamples.TriggerAModifierAtAStatThreshold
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
private def checkResult1 : Bool :=
  match zone.bounds 4 route with
    | none => false
    | some b => b.low.value == 4 && b.high.value == 18 &&
      b.high.trace.map (·.1.id) == [.steady,.boost]
#guard checkResult1
end ModelingExamples.TriggerAModifierAtAStatThreshold
```

`Conditional.onValue` receives the stat before a choice, the choice itself and the stat after all its changes. A failed test removes that path. Include an alternative with no changes if the player can continue without the bonus. Split changes into separate stages to test a value between them.

Use `policy.condition test` to add the same checks to a budget or equipment policy. `Policy.condition_permits` proves that each permitted trace passes both the original policy and every transition test. For rules that update state based on the new value, define `Conditional.next` directly. `Conditional.accept` can inspect both the final state and final value.

`Conditional.bounds_spec` proves that both extrema are reachable and enclose all permitted outcomes. `least_spec` proves that `least?` returns a minimum satisfying the test, or `none` when no path satisfies it. `validFor` checks the base, requires a permitted path and checks all permitted final values against the tuning range.

The search groups paths by state and exact rational value. The number of distinct pairs can grow exponentially. Use {ref "modeling-restrict-modifier-combinations"}[ordinary policies] when the rule only needs the state.

## Compare stats on the same equipment choices
%%%
tag := "modeling-compare-stats-on-the-same-equipment-choices"
%%%

A runner can keep their current shoes at speed 8 for free, spend 3 points to reach speed 12 or spend 5 points to reach speed 10. The last option costs more and runs slower than the 3-point upgrade. The fastest and cheapest options come from different choices.

Import `Gamelib.Core.ModifierFrontier`.

```lean
namespace ModelingExamples.CompareStatsOnTheSameEquipmentChoices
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
private def checkResult1 : Bool :=
  options.any fun (price,r) => price == 0 && r.value == 8
#guard checkResult1
private def checkResult2 : Bool :=
  options.any fun (price,r) => price == 3 && r.value == 12
#guard checkResult2
private def checkResult3 : Bool :=
  options.all fun (price,r) => price == r.stat 0 cost
#guard checkResult3
end ModelingExamples.CompareStatsOnTheSameEquipmentChoices
```

`tradeoffs` takes the preferred directions for the primary and secondary stats, their two starting values, a function giving the secondary changes for each choice, and the stages. Each returned pair contains the secondary value and the primary result. Inspect `r.trace` to see the choices and primary values. `r.stat` replays the same choices for another stat.

The Pareto frontier keeps options for which no permitted choice improves one stat without worsening the other. Equivalent pairs share one witness. The order and the witness chosen for a tie are unspecified. `tradeoffs_sound` proves that each pair is attainable on one path. `tradeoffs_cover` proves that the frontier contains a pair at least as good as each permitted outcome. `tradeoffs_pairwise` proves that no two returned pairs dominate one another.

Use `Policy.budget` in place of `Policy.unrestricted` to limit spending. Use `Conditional.tradeoffs` when a running stat determines eligibility. To compare more than two stats, call `Policy.track` once per additional stat and pass a state comparison to `Policy.frontier`. Each call to `track` pairs the previous state with the new stat.

Import `Gamelib.Core.ModifierFrontier`.

```lean
namespace ModelingExamples.CompareStatsOnTheSameEquipmentChoices2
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
private def checkResult1 : Bool :=
  options.any fun (s,r) => r.value == 10 && s.1.2 == 5 && s.2 == 1/2
#guard checkResult1
end ModelingExamples.CompareStatsOnTheSameEquipmentChoices2
```

The 5-point option now halves fatigue, so it earns a place on the frontier. Give `frontier` a reflexive, transitive comparison that returns true when the first state is at least as good as the second. Under those assumptions, `frontier_optimal` rules out any strictly better permitted path.

The search keeps the attainable primary extremes for each distinct state, including the tracked stats. It compares states only after the final stage. A later negative multiplier could reverse an earlier ranking. The number of distinct states can grow exponentially.

For two stats, `tradeoffs` uses {ref "economy-minimize-two-costs"}[`Pareto.frontierRat`] to filter the final candidates. For n candidates, this step takes O(n log n) expected time assuming constant-time arithmetic and average constant-time hash table operations. With a custom comparison, `Policy.frontier` can still make a quadratic number of comparisons.

## Measure success over repeated attempts
%%%
tag := "modeling-measure-success-over-repeated-attempts"
%%%

Import `Gamelib.Core.Probability`.

```lean
namespace ModelingExamples.MeasureSuccessOverRepeatedAttempts
open Gamelib

def attempt (done : Bool) : Distribution Bool :=
  if done then .certain true else .percent [(true,25),(false,75)]

def afterTwo := (Distribution.certain false).evolve attempt 2
#guard afterTwo.probability id == 7/16
#guard afterTwo.variance (fun x => if x then 1 else 0) == 63/256
#guard (afterTwo.given id).map (·.probability id) == some 1
end ModelingExamples.MeasureSuccessOverRepeatedAttempts
```

Use `bind` for branches with different ticket totals. Each branch contributes its conditional probability. Conditioning on an event with zero mass returns `none`. Each step of `evolve` merges equal outcomes, drops zero weights and divides by the common factor. This preserves probabilities but can change ticket order and counts.

Pass level outcomes to `difficultyViolations` to find clear rates outside each level's inclusive band. For a fixed policy, `System.balances` records opening cash and each signed event. A disabled action reports the zero-based tick, state and action. A policy returning `none` ends the run.

## Choose an action for a finite horizon
%%%
tag := "modeling-choose-an-action-for-a-finite-horizon"
%%%

Import `Gamelib.Simulation.Policy`, `Gamelib.Core.Probability.Expectation`.

```lean
namespace ModelingExamples.ChooseAnActionForAFiniteHorizon
open Gamelib

def farm : Gamelib.Process Bool Bool where
  actions := [false,true]
  step grown plant :=
    if grown then some (.certain (true,4))
    else if plant then some (.certain (true,0))
    else some (.certain (false,1))

#guard (farm.optimize [false,true] 2).toOption.any fun values =>
  values.get? false == some ⟨some true,4⟩
end ModelingExamples.ChooseAnActionForAFiniteHorizon
```

For each state, `optimize` returns the first action that maximizes expected immediate reward plus discounted future value. Include all positive-weight successors in the state list. A missing successor returns `Except.error`. At horizon zero or with no enabled actions, the result uses the terminal score and no action. Recompute with the remaining horizon for later decisions. The discount is a rational multiplier with default 1.

## Simplify a proof
%%%
tag := "modeling-simplify-a-proof"
%%%

Import `Gamelib.Tactic.Core`, `Gamelib.Tactic.Space`.

```lean
namespace ModelingExamples.SimplifyAProof
open Gamelib

example (f : Motion.Frame) (p : Motion.Point) (rule : Check Motion.Point) :
    (rule.validate (f.localPoint (f.world p))).isSome = rule.test p := by
  simp only [game_simps]

example (f : Motion.Frame) (p : Motion.Point) :
    f.world (f.localPoint p) = p := by
  simp only [game_simps]
end ModelingExamples.SimplifyAProof
```

The first proof combines `Check.validate_iff` from the core rules with `Motion.Frame.roundTrip` from the spatial rules. The second uses `Motion.Frame.world_localPoint` for the reverse trip. Import `Gamelib.Tactic` to load all seven groups into the same `game_simps` set. Use `decide` for closed, decidable goals.

## Check what a composition guarantees
%%%
tag := "modeling-check-what-a-composition-guarantees"
%%%

Use the [composition tests](https://github.com/yunik1004/gamelib/blob/main/GamelibTest/Composition.lean) to compare these cases. Each test supplies the relevant state, inputs or measurements.

:::table +header
*
  * Design question
  * Operation
  * Limit
*
  * Which offered route meets a deadline at minimum cost?
  * Filter by arrival time, then use `preferBy` with cost, arrival, stops and ID in that order.
  * The caller supplies routes. `System.plan` minimizes action count, so it can prefer one expensive step to two cheap steps.
*
  * Does a sprite sheet contain all required frames?
  * Map each state to a cell with `Zones.grid` and check the sheet bounds and anchors with `Zones.valid`.
  * Supply the mapping and pivot. Bounds alone cannot identify the artwork in a cell.
*
  * Does a choice require several facts and one of two alternatives?
  * Put the shared facts in `Gate.required` and each alternative in its own list.
  * Compute facts such as level thresholds from the current state before calling `opened`.
*
  * Can a player pay from a specific account?
  * Give each account a separate key and call `Exchange.settle`.
  * The caller decides who may spend from each account.
*
  * Did each prompt receive a response?
  * Use `Response.answered` for independent deadlines.
  * One input can satisfy two overlapping prompts. Use `Prompt.judge` for exclusive presses.
*
  * Did music pause while menu sounds continued?
  * Check track membership with `Presentation.expected`.
  * A shared track emits no start or stop. Use `Clocks` to track each playback position across pause and resume.
*
  * Do objects touch at a boundary?
  * Use `Box3.touches` for closed contact and `Box3.penetrates` for positive volume.
  * Use `Motion.Body.contact` for penetration and `Motion.Capsule.sweep` for translating capsules.
*
  * Do pieces cover a board exactly?
  * Use `Cover.exactFit` for occupied cells or `Cover.solve` to enumerate placements.
  * Distinct origins from `allocations` alone allow overlapping pieces.
:::

Keep story interpretations, authored mappings and design priorities in the project. When a requirement depends on player understanding or perceived quality, supply observations and specify the acceptance criterion separately.

# Movement and collision
%%%
tag := "modeling-movement-and-collision"
%%%

## Follow a subject inside map bounds
%%%
tag := "modeling-follow-a-subject-inside-map-bounds"
%%%

A camera shows 40 by 30 world units. The map begins at (10, 20). Put the player at screen coordinate (20, 15) where possible. Near the map's right and bottom edges, the camera stops and the player moves toward the corner.

Import `Gamelib.Space.Framing`.

```lean
namespace ModelingExamples.FollowASubjectInsideMapBounds
open Gamelib

def rig : CameraRig := ⟨⟨10,20,100,60⟩,(40,30)⟩

#guard (rig.follow (72,54) (20,15)).toOption == some (52,39)
#guard (rig.follow (109,79) (20,15)).toOption == some (70,50)
#guard (rig.camera (70,50)).projection.apply (109,79) == some (39,29)
#guard (rig.camera (70,50)).projection.apply (110,79) == none
end ModelingExamples.FollowASubjectInsideMapBounds
```

The result is the top-left world coordinate of the viewport. Use integer coordinates at one fixed scale. `follow_spec` proves that the viewport stays in bounds and minimizes the sum of horizontal and vertical distances between the subject and the anchor. A zero dimension or a viewport larger than the map makes placement impossible. A point outside the map can still guide the camera. `project_iff` characterizes the points that have screen coordinates. The right and bottom edges are excluded.

## Check overlapping camera shake
%%%
tag := "modeling-check-overlapping-camera-shake"
%%%

A hit moves the world layer for 120 milliseconds. The HUD stays fixed. Each pair gives a hold time in milliseconds and a signed screen offset in pixels. The offset replaces the previous one at each boundary. Separate hits add together.

Import `Gamelib.Space.CameraShake.Offsets`.

```lean
namespace ModelingExamples.CheckOverlappingCameraShake
open Gamelib.CameraShake

def hit (start : Nat) :=
  play "main" start [(30,(2,0)),(30,(-1,1)),(30,(1,0)),(30,(-1,0))]

def enabledByDefault := false
#guard project "main" (hit 0) enabledByDefault true 0 (8,4) == (8,4)
#guard project "main" (hit 0) true true 0 (8,4) == (10,4)
#guard project "main" (hit 0) true false 0 (8,4) == (8,4)
#guard offset "main" (hit 0) 120 == (0,0)
#guard firstExcess? "main" (hit 0) 2 == none

def pair := hit 0 ++ hit 60
#guard firstExcess? "main" pair 2 == some 60
#guard offset "main" pair 60 == (3,0)

open Gamelib
def withinBudget (offsets : List Motion.Point) := decide (squared (mix offsets) ≤ 4)
#guard Capacity.firstFailureDuring? "main" pair withinBudget ⟨0,60,by decide⟩ == none
#guard Capacity.firstFailureDuring? "main" pair withinBudget ⟨65,80,by decide⟩ == some 65
#guard Capacity.firstFailureAfter? "main" pair withinBudget 90 == some 90
#guard Capacity.firstFailureAfter? "main" pair withinBudget 120 == none
end ModelingExamples.CheckOverlappingCameraShake
```

At 60 milliseconds the first hit contributes one pixel and the second contributes two. `offset_append` proves that combining two schedules adds their signed offsets at the same tick. Opposite offsets cancel before the radius check. `firstExcess?` checks the combined distance from the unshaken position with shake enabled. It leaves the offsets unchanged. `firstExcess_spec` proves that the reported tick is the earliest violation and that `none` covers all ticks. `peakTick` returns the earliest maximum, including tick zero for an idle camera.

For other rules on active bookings, pass a predicate to `Capacity.firstFailure?`. It checks from tick zero. A stop matters because one offset can cancel another until it expires.

Use `Capacity.firstFailureDuring?` to restrict the check to a half-open window. The window `[0,60)` excludes the first violation. The camera still exceeds its budget when `[65,80)` begins, so the answer is 65. Use `Capacity.firstFailureAfter?` to check from a cut onward, including the cut itself. At tick 90, the offsets add to `(-2,1)`, which exceeds the two-pixel radius. From tick 120 onward only the second hit remains within its budget. Both queries return absolute ticks. Import `Gamelib.Time.Capacity.Audit` to use them with other types of bookings.

## Keep subjects visible during shake
%%%
tag := "modeling-keep-subjects-visible-during-shake"
%%%

A one-pixel shift can hide a subject even when the shake stays within budget. At zoom `3/2`, the subject below spans horizontal pixels from 1 to `5/2`. Moving it one pixel right puts half a pixel behind the panel at x = 3.

Import `Gamelib.Space.CameraShake`.

```lean
namespace ModelingExamples.KeepSubjectsVisibleDuringShake
open Gamelib Gamelib.CameraRig Gamelib.CameraShake

def view : Shot := ⟨{value := 3/2},(1,0)⟩
def actor : Target String := ⟨"runner",⟨1,0,1,2⟩,⟨0,0,5,3⟩⟩
def panel : Rect := ⟨3,0,2,2⟩
def shake := play 0 5 [(4,(-1,0)),(3,(1,0))]

#guard firstExcess? 0 shake 1 == none
#guard firstIssue? 0 shake view [actor] [panel] == some 9
#guard !isClear view [actor] [panel] (offset 0 shake 9)
#guard issues view [actor] [panel] (offset 0 shake 9) == [.covered actor panel]
#guard firstIssue? 0 shake view [actor] [{panel with x := 4}] == none

def opening := play 0 0 [(4,(-1,0))]
def badge : Rect := ⟨2,0,1,2⟩

#guard firstIssue? 0 opening view [actor] [badge] == some 4
#guard firstSettingIssue? 0 opening view [actor] [badge] == some 0
#guard firstSettingIssue? 0 opening view [actor] [panel] == none

example (deadline : Nat) :
    (firstIssue? 0 shake view [actor] [panel]).any (· ≤ deadline) ↔
      ∃ t ≤ deadline, ¬Clear view [actor] [panel] (offset 0 shake t) :=
  (firstIssue_first 0 shake view [actor] [panel]).by_deadline deadline
end ModelingExamples.KeepSubjectsVisibleDuringShake
```

Use `Shot.check` first to validate the base shot, map bounds and assigned windows. `firstIssue?` holds the shot and subjects still while the enabled shake moves their projected boxes. It keeps the windows and HUD panels fixed. Use the full screen as a subject's window to detect clipping at the screen edges.

The opening shake moves the runner left, clear of the badge until tick 4. A player who disables shake sees the badge cover the runner at tick 0. Use {name}`Gamelib.CameraShake.firstSettingIssue?` to find the earliest tick when any sequence of on/off settings can cause a visibility failure. {name}`Gamelib.CameraShake.firstSettingIssue_first` proves that all earlier ticks are clear under every such schedule. Moving the panel to x = 3 gives `none`. By {name}`Gamelib.CameraShake.firstSettingIssue_none_iff`, the runner stays clear at every tick for both initial settings and every finite sequence of changes.

For a single displacement, import `Gamelib.Space.CameraShake.Visibility`. `isClear` stops at the first violation. `isClear_eq` proves that the check succeeds exactly when `issues` returns an empty list.

`firstIssue_spec` proves that every earlier tick is clear, or every tick if the result is `none`. At the reported displacement, `issues` lists each subject's window violation followed by every overlapping panel in input order. Empty subjects fail the window check. Touching a panel edge is safe. The check uses exact edges before pixel rounding.

## Keep several subjects inside screen windows
%%%
tag := "modeling-keep-several-subjects-inside-screen-windows"
%%%

Reserve space around the edges for the HUD. The player and the exit must fit entirely inside the remaining window. Pass the previous camera origin to minimize movement. While the current view meets all constraints, the camera stays still.

Import `Gamelib.Space.Framing`.

```lean
namespace ModelingExamples.KeepSeveralSubjectsInsideScreenWindows
open Gamelib CameraRig

def rig : CameraRig := ⟨⟨10,20,100,60⟩,(40,30)⟩
def safe : Rect := ⟨5,4,30,22⟩
def player : Target String := ⟨"player",⟨41,32,4,4⟩,safe⟩
def exitZone : Target String := ⟨"exit",⟨68,51,3,3⟩,safe⟩

#guard (rig.frame [player] (22,23)).toOption == some (22,23)
#guard (rig.frame [player,exitZone] (22,23)).toOption == some (36,28)
private def checkResult1 : Bool :=
  match rig.frame [player,{exitZone with world.x := 69}] (22,23) with
    | .error ⟨.horizontal,.target a,.target b⟩ => a.id == "exit" && b.id == "player"
    | _ => false
#guard checkResult1
end ModelingExamples.KeepSeveralSubjectsInsideScreenWindows
```

Moving the exit one unit right requires an origin of at least 37 on the horizontal axis. Keeping the player inside the window requires an origin of at most 36. The error identifies the axis and two incompatible constraints. A constraint can conflict with itself. `.bounds` represents the map limit. Each subject can use its own screen window, including the full `rig.screen`. Both the subject and its window need positive dimensions, and each window must fit on screen.

`CameraRig.frame_spec` proves that the chosen origin is the unique nearest feasible one by Manhattan distance, or that no feasible origin exists. `CameraRig.Fits.project` proves that every point of a required subject projects inside its window. These checks cover geometry at a fixed scale. Use `frameClear` for screen overlays.

## Keep subjects clear of the HUD
%%%
tag := "modeling-keep-subjects-clear-of-the-hud"
%%%

A map panel covers columns 2 and 3 of a five-column screen. The marker at world point (4, 4) would land in column 2 at the preferred origin. Moving the camera one unit right puts the marker in column 1.

Import `Gamelib.Space.Occlusion`.

```lean
namespace ModelingExamples.KeepSubjectsClearOfTheHud
open Gamelib

def rig : CameraRig := ⟨⟨0,0,9,9⟩,(5,5)⟩
def marker : CameraRig.Target String := ⟨"exit",⟨4,4,1,1⟩,rig.screen⟩
def panel : Rect := ⟨2,0,2,5⟩

#guard (rig.frameClear [marker] [panel] (2,2)).toOption == some (some (3,2))
#guard (rig.camera (3,2)).projection.apply (4,4) == some (1,2)
#guard (rig.frameClear [marker] [rig.screen] (2,2)).toOption == some none
end ModelingExamples.KeepSubjectsClearOfTheHud
```

Give `frameClear` the required subjects, opaque screen rectangles and preferred camera origin. A rectangle with zero width or height covers nothing. Overlays may extend beyond the screen. Touching an edge leaves the subject visible.

:::table +header
*
  * Result
  * Meaning
*
  * `.error conflict`
  * The map and subject windows already conflict before the HUD is applied.
*
  * `.ok none`
  * The subjects fit together, but the HUD covers part of at least one subject at every feasible origin.
*
  * `.ok (some p)`
  * The camera can use origin `p`. No unobscured placement has a smaller Manhattan distance to the preferred origin.
:::

`blockedOrigins` computes the rectangle of camera positions where one subject overlaps one panel. If the ordinary framing result is blocked, the search tests combinations of its coordinates and positions just outside these rectangles. Candidate count depends on subject and overlay counts, independently of map area. Several placements can tie for the minimum.

`frameClear_spec` proves the three outcomes. `Unobscured.project` proves that every point of each subject projects inside its assigned window and outside all overlays. The model treats each listed overlay as opaque. It does not test depth or transparency in the world.

## Hide the fewest HUD panels
%%%
tag := "modeling-repair-camera-overlays"
%%%

The inventory and map cover opposite halves of a four-column screen. A notification overlaps the map. At the preferred origin, both the map and the notification cover the exit. Moving the camera two columns right puts the exit under the inventory alone.

Import `Gamelib.Space.Occlusion`.

```lean
namespace ModelingExamples.RepairCameraOverlays
open Gamelib

def rig : CameraRig := ⟨⟨0,0,6,3⟩,(4,3)⟩
def exit : CameraRig.Target String := ⟨"exit",⟨3,1,1,1⟩,rig.screen⟩
def inventory : Rect := ⟨0,0,2,3⟩
def mapPanel : Rect := ⟨2,0,2,3⟩
def notice : Rect := ⟨2,1,2,1⟩
def hud := [inventory,mapPanel,notice]

#guard (rig.frameClear [exit] hud (0,0)).toOption == some none
#guard CameraRig.blockedOverlays [exit] hud (0,0) == [1,2]
#guard (rig.frameRepair [exit] hud (0,0)).toOption == some ((2,0),[0])
#guard rig.checkClear [exit] [mapPanel,notice] (2,0)
end ModelingExamples.RepairCameraOverlays
```

Use the returned zero-based indices to hide panels in the original HUD list. A panel counts once even if it covers several subjects. Repeated entries count separately. If the subjects cannot fit their windows even with the HUD hidden, `frameRepair` returns the framing conflict.

`CameraRig.frameRepair_spec` proves that no feasible origin requires fewer hidden panels. Among origins with the same count, the camera moves the shortest Manhattan distance from the preferred origin.

## Choose a zoom level
%%%
tag := "modeling-choose-a-zoom-level"
%%%

Two markers span eight world units. A six-pixel screen can show both at half scale. At quarter scale the viewport would extend past the map.

Import `Gamelib.Space.Zoom`.

```lean
namespace ModelingExamples.ChooseAZoomLevel
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,20,10⟩,(6,4)⟩
def markers : List (Target Nat) :=
  [⟨0,⟨2,1,1,1⟩,rig.screen⟩,⟨1,⟨9,1,1,1⟩,rig.screen⟩]
def levels : List Zoom := [{value := 1}, {value := 1/4}, {value := 1/2}]
def shot := rig.autoZoom markers [] (0,0) 1 levels

#guard (shot.map fun s => s.zoom.value) == some (1/2)
#guard (shot.bind fun s => (s.camera rig).projection.apply (9,1)) == some (4,0)
end ModelingExamples.ChooseAZoomLevel
```

Give `autoZoom` a preferred world origin, a desired number of pixels per world unit and a list of positive scales. It tries levels in order of absolute distance from the desired scale. Ties follow list order. At the first feasible scale it minimizes Manhattan distance to the preferred origin. An empty list returns `none`.

Keep map bounds and subjects in world units. Specify screen size, windows and overlays in pixels. At a reduced scale of a/b, `Shot.origin` counts steps of 1/a world units or 1/b pixels. Use `Shot.worldOrigin` for exact world coordinates. The solver checks entire rectangles before `Shot.camera` rounds projected points down to pixels.

`autoZoom_spec` proves optimal scale distance and placement on this grid. Failure rules out every listed level on its grid. `Shot.Valid.project` proves that each required world point lands inside its window and outside the HUD.

## Track a subject across zoom changes
%%%
tag := "modeling-track-a-subject-across-zoom-changes"
%%%

Pass the previous shot to `trackZoom` to keep its fractional world origin. Here a panel forces the camera to x = 2/3. When the panel closes, the camera stays put. At unit scale the nearest legal origin is x = 1.

Import `Gamelib.Space.Zoom`.

```lean
namespace ModelingExamples.TrackASubjectAcrossZoomChanges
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
end ModelingExamples.TrackASubjectAcrossZoomChanges
```

`trackZoom` uses the same scale priorities as `autoZoom`. It minimizes the movement of the top-left corner at the selected scale. The solver checks up to four grid points around the old origin as starting positions for `frameClear`. A blocked starting position can lead to a distant solution.

`trackZoom_spec` proves the scale and movement guarantees for one transition. `Zoom.track_still` proves that a valid origin stays fixed when tracking at the same scale. To limit zoom changes, pass only the levels allowed for the current frame.

## Limit camera movement per frame
%%%
tag := "modeling-limit-camera-movement-per-frame"
%%%

Use `trackWithin` to cap the Manhattan distance between consecutive camera origins. For a speed in world units per second, multiply by the elapsed seconds to get the limit. Here the old origin is x = 2/3. At unit scale the closest origin is x = 1. At double scale the camera can move to x = 1/2.

Import `Gamelib.Space.Zoom`.

```lean
namespace ModelingExamples.LimitCameraMovementPerFrame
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
end ModelingExamples.LimitCameraMovementPerFrame
```

:::table +header
*
  * Result
  * Guarantee from `trackWithin_spec`
*
  * `.placed s`
  * The shot meets the inclusive limit and has the closest feasible scale to the request. It minimizes movement at that scale.
*
  * `.overLimit s`
  * Every valid shot exceeds the limit. Use `old.panDistance s` to read the minimum required distance across all listed scales.
*
  * `.noFit`
  * No listed scale can frame all subjects clear of the HUD, even with unlimited movement.
:::

Only `.placed` authorizes a move. A negative limit excludes even stationary shots. Equal scale distances favor the first eligible entry. Use `panOptions` to inspect the minimum movement at each feasible scale. `Shot.panDistance_world` relates the distance to the exact fractional world coordinates. Use `Shot.obstructions` below to check visibility between endpoints.

## Find HUD crossings between shots
%%%
tag := "modeling-find-hud-crossings-between-shots"
%%%

Both endpoint shots keep the marker clear of the panel. As the camera pans right, the marker moves left across the panel. Zooming in during the pan extends the overlap.

Import `Gamelib.Space.Interpolation.Camera`.

```lean
namespace ModelingExamples.FindHudCrossingsBetweenShots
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
end ModelingExamples.FindHudCrossingsBetweenShots
```

Use `Shot.check` to test a single authored shot. `checkTransition_iff` proves that `rig.checkTransition` requires two valid endpoints and HUD clearance throughout the open interval.

The compiled transition check stops at the first obstruction. For details, call `Shot.obstructions` with the same subjects and overlays. It reports every pair with positive overlap area in subject order, then overlay order. Each interval excludes its boundaries. Multiply the fractions by the transition duration to get elapsed times. Use `span.witness` to inspect a point inside the overlap.

`Shot.obstructions_empty_iff` proves that an empty report rules out overlap at every rational time strictly between 0 and 1. The solver intersects linear inequalities for the projected rectangle edges before rounding to screen pixels. It assumes fixed world subjects, fixed panels and linear motion of each projected edge. Interpolating world origin and zoom independently can produce curved screen paths outside this model.

For moving or resizing panels, import `Gamelib.Space.Interpolation.Geometry` and give `Tween.overlap` two pairs of screen rectangles. `Tween.overlap_iff` connects the returned interval to the rectangles at any rational time. Use `Tween.overlap_none_iff` to prove that a result of `none` rules out positive overlap area throughout the open interval. Edge contact and empty rectangles have zero overlap area.

## Align a flash and a chime with a video frame
%%%
tag := "modeling-tick-grid"
%%%

At `30000/1001` frames per second, frame 30 starts at `1001/1000` seconds when the first frame is frame 0. A chime at one second would play a millisecond early. Require an exact frame boundary for both cues.

Import `Gamelib.Time.TickGrid`.

```lean
namespace ModelingExamples.VideoCues
open Gamelib

def video : TickGrid := { origin := 0, rate := 30000/1001 }
def at30 : Rat := 1001/1000
def cues : Timeline Rat String := [⟨0, "fade"⟩, ⟨at30, "flash"⟩, ⟨at30, "chime"⟩]

#guard video.timeAt 30 == at30
#guard video.tick? at30 == some 30
#guard (video.tick? 1).isNone
#guard (video.tick? (video.origin - 1001/30000)).isNone
#guard video.frame? at30 cues == some (30, [⟨0, "fade"⟩, ⟨30, "flash"⟩, ⟨30, "chime"⟩])
#guard video.ticks? cues.reverse == some [⟨30, "chime"⟩, ⟨30, "flash"⟩, ⟨0, "fade"⟩]
#guard (video.frame? at30 cues.reverse).isNone
#guard (video.frame? (video.timeAt 29) cues).isNone
#guard (video.frame? 2 cues).isNone
#guard (video.frame? at30 [⟨1, "chime"⟩]).isNone

end ModelingExamples.VideoCues
```

Use `ticks?` to convert timestamps in input order, even for an unsorted list. Use `frame?` to check a playback interval. The stop time and every cue must fall on ticks. Cues must run in chronological order from the origin through the stop, including both endpoints. Ties keep their input order. See {name Gamelib.TickGrid.frame?_eq_some_iff}`frame?_eq_some_iff` for the exact conditions and how to recover the original times.

## Choose a common clock for video and audio
%%%
tag := "modeling-common-clock"
%%%

Play video at `30000/1001` frames per second and audio at 48000 samples per second. Include the first frame boundary as the stop time and place a click one audio sample after the start. With the origin at zero, the smallest positive integer rate that represents both times is 240000 ticks per second. Each sample takes 5 ticks and each frame takes 8008.

Import `Gamelib.Time.TickGrid.Rate`.

```lean
namespace ModelingExamples.CommonClock
open Gamelib

def stop : Rat := 1001/30000
def cues : Timeline Rat String := [⟨0, "flash"⟩, ⟨1/48000, "click"⟩]
def times := stop :: cues.map Timed.atTime
def clock := TickGrid.fit? 0 times

#guard TickGrid.minimumRate? 0 (cues.map Timed.atTime) == some 48000
#guard ((TickGrid.fit? 0 (cues.map Timed.atTime)).bind (·.tick? stop)).isNone
#guard TickGrid.minimumRate? 0 times == some 240000
#guard (TickGrid.minimumRateWithin? 0 times 239999).isNone
#guard TickGrid.minimumRateWithin? 0 times 240000 == some 240000
#guard (clock.bind (·.frame? stop cues)) == some (8008, [⟨0, "flash"⟩, ⟨5, "click"⟩])
#guard (clock.bind (·.frame? stop cues.reverse)).isNone
#guard TickGrid.minimumRate? 0 [] == some 1
#guard (TickGrid.minimumRate? 1 times).isNone

end ModelingExamples.CommonClock
```

Include every time you need to represent. Choosing a rate from the cues alone would leave the frame boundary between ticks. A timestamp before the origin rules out every positive rate.

Use `minimumRateWithin?` when the clock has a maximum rate. The limit is inclusive, so 240000 works and 239999 fails. The search stops as soon as the required rate exceeds the limit. By {name Gamelib.TickGrid.minimumRate?_dvd_iff}`minimumRate?_dvd_iff`, the compatible positive integer rates are exactly the multiples of the minimum.

`fit?` accepts the stop time first because input order does not affect the rate. After fitting the stop and all cues, `frame?` succeeds exactly when the cues appear in chronological order and none falls after the stop. See {name Gamelib.TickGrid.frame?_of_fit?_iff}`frame?_of_fit?_iff`.

## Compare transitions on different clocks
%%%
tag := "modeling-compare-transitions-on-different-clocks"
%%%

A unit square moves from x = 0 to x = 4 over ticks 0 to 4. Another moves from x = 8 to x = 0 over ticks 1 to 3. At each integer tick the squares are clear. Between ticks 2 and 3 they cross.

Import `Gamelib.Space.Interpolation.Timed`.

```lean
namespace ModelingExamples.CompareTransitionsOnDifferentClocks
open Gamelib Gamelib.CameraRig

def slide (x y : Nat) : Tween :=
  ⟨.ofRect ⟨x,0,1,1⟩,.ofRect ⟨y,0,1,1⟩⟩

def hit := (slide 0 4).overlapAt (Window.mk 0 4) (slide 8 0) (Window.mk 1 3)
#guard hit.map (fun c => (c.enter,c.leave,c.witness)) == some (11/5,13/5,12/5)
#guard ((slide 0 4).sampleAt (Window.mk 0 4) (12/5)).left == 12/5
end ModelingExamples.CompareTransitionsOnDifferentClocks
```

`Tween.overlapAt` keeps each transition on its own clock. It returns absolute times in ticks. Both windows exclude their start and stop for this query. Check endpoint frames separately if they matter. `Tween.sampleAt` extrapolates outside its window.

`Tween.overlapAt_iff` characterizes positive intersection area at each rational time inside both transitions. `Tween.overlapAt_none_iff` rules out every such crossing when the result is `none`. `Gamelib.Space.Interpolation.Timed` imports `Gamelib.Time.Schedule.Window` for `Window`.

## Check a screen animation schedule
%%%
tag := "modeling-check-a-screen-animation-schedule"
%%%

Give each segment a `Booking` with an owner label, a `Tween` and a display window. The example switches from one panel to another at tick 2. A badge appears at that tick and overlaps only the incoming panel.

Import `Gamelib.Space.Interpolation.Collisions`.

```lean
namespace ModelingExamples.CheckAScreenAnimationSchedule
open Gamelib Gamelib.CameraRig

def outgoing : Booking String Tween :=
  ⟨"outgoing", .fixed ⟨2,0,1,1⟩, Window.mk 0 2⟩
def incoming : Booking String Tween :=
  ⟨"incoming", ⟨.ofRect ⟨2,0,1,1⟩, .ofRect ⟨4,0,1,1⟩⟩, Window.mk 2 4⟩
def badge : Booking String Tween :=
  ⟨"badge", .fixed ⟨2,0,1,1⟩, Window.mk 2 3⟩

#guard (Tween.collisionTime? outgoing badge).isNone
#guard (Tween.firstCollision? [outgoing,incoming,badge]).map (·.time) == some 2
#guard (Tween.collisions [outgoing,incoming,badge]).map
  (fun c => (c.first.owner,c.second.owner,c.time)) == [("incoming","badge",2)]
end ModelingExamples.CheckAScreenAnimationSchedule
```

Each segment includes its start and excludes its stop. `Tween.collisionTime?` returns the start of the shared window if the rectangles already overlap there. Otherwise it returns the midpoint of the open overlap interval, or `none` if the rectangles never share positive area. The midpoint gives a time to inspect. An open interval has no earliest time.

`Tween.collisions` reports each colliding pair once in input order. Repeated labels and duplicate entries count as separate occurrences. The first report can describe a later time than the second.

Use `Tween.firstCollision?` when one example is enough. It stops at the first colliding pair in input order. `firstCollision?_eq` proves that the result matches the head of the full report. `firstCollision?_sound` and `firstCollision?_none_iff` cover the two possible results.

Both functions check whether start times are in nondecreasing order. If they are, each scan skips all remaining candidates for a segment once it reaches a start time at or after that segment’s end. For `n` sorted entries with `k` pairs of overlapping display windows, the compiled functions use `O(n + k)` window comparisons. Unsorted schedules and schedules with many simultaneous entries can require quadratic work. The full report also needs space for every collision.

`Tween.collision_sound` proves that the two segments overlap at the reported time. `Tween.collisions_empty_iff` proves that the report is empty exactly when no pair overlaps at any rational time while both segments are active.

## Find HUD crossings during shake
%%%
tag := "modeling-find-hud-crossings-during-shake"
%%%

The camera pans eight pixels from tick 10 to tick 12. A one-pixel vertical shake moves the runner into the panel's row until tick 11. At tick 10 the runner is still to the right of the panel. At tick 11 the shake has ended. Sampling only at whole ticks misses the overlap.

Import `Gamelib.Space.ShakeTransition`.

```lean
namespace ModelingExamples.FindHudCrossingsDuringShake
open Gamelib Gamelib.CameraRig Gamelib.CameraShake

def pan : Window := ⟨10,12,by decide⟩
def startShot : Shot := ⟨{value := 1},(0,0)⟩
def endShot : Shot := ⟨{value := 1},(8,0)⟩
def runner : Target String := ⟨"runner",⟨8,1,1,1⟩,⟨0,0,10,5⟩⟩
def panel : Rect := ⟨4,2,1,1⟩
def shake := play 0 10 [(1,(0,1))]
def hits := crossings 0 shake pan startShot endShot [runner] [panel]

#guard (startShot.obstructions endShot [runner] [panel]).isEmpty
#guard hits.map Crossing.lower == [43/4]
#guard hits.map Crossing.upper == [11]
#guard hits.map Crossing.witness == [87/8]
end ModelingExamples.FindHudCrossingsDuringShake
```

`crossings` interpolates projected screen edges linearly as the camera pans or zooms. It applies the active offset after projection. `Window.partition` splits the timeline at shake starts and stops. Each report covers one hold, subject and panel, in that order. The list can contain adjacent reports for the same pair.

`Crossing.During` includes the start of a hold if the boxes already overlap. It excludes edge contact, the end of the hold and both transition endpoints. `witness` gives an absolute time inside the overlap. `crossings_iff` covers every rational time, including changes in offset. Check the two endpoint shots separately with `issues` and the offsets at those ticks. Use `checkBounds` below to check subject windows and map coverage.

## Check map and subject edges during shake
%%%
tag := "modeling-check-map-and-subject-edges-during-shake"
%%%

A camera pans across an 18-pixel map. At tick 10 a two-pixel shift to the right exposes the left edge of the map and pushes the runner past the right edge of the screen. The runner returns to the screen before the camera covers the gap on the left.

Import `Gamelib.Space.ShakeTransition`.

```lean
namespace ModelingExamples.CheckMapAndSubjectEdgesDuringShake
open Gamelib Gamelib.CameraRig Gamelib.CameraShake

def rig : CameraRig := ⟨⟨0,0,18,5⟩,(10,5)⟩
def runner : Target Nat := ⟨1,⟨8,1,1,1⟩,rig.screen⟩
def limits : List (Limit Nat) := [.map rig,.subject runner]
def pan : Window := ⟨10,12,by decide⟩
def a : Shot := ⟨{value := 1},(0,0)⟩
def b : Shot := ⟨{value := 1},(8,0)⟩
def shake := play 0 10 [(1,(2,0))]

#guard checkBounds 0 [] pan a b limits
#guard !checkBounds 0 shake pan a b limits
#guard (breaches 0 shake pan a b limits).map (fun x => (x.side,x.witness)) ==
  [(.left,41/4),(.right,81/8)]
#guard gapAt 0 shake pan a b (.subject runner) .right (81/8) == 1/2
end ModelingExamples.CheckMapAndSubjectEdgesDuringShake
```

Use `.map` to require the projected map to cover the screen. Use `.subject` for each subject that must stay inside its assigned window. Validate the base shots and window dimensions with `Shot.check` first. A positive `gapAt` measures the excess in screen pixels. Zero means the edges touch.

`checkBounds_iff` covers every rational time including both endpoints. `breaches` reports the open transition in hold, limit and side order. Each `witness` lies inside a violation. Its value need not be the first or worst instant. If a new shake starts exactly at the final tick, `checkBounds` can fail with no interior breach. Use `gapAt` at the final tick to inspect that offset.

## Review a camera move with shake on and off
%%%
tag := "modeling-review-a-camera-move-with-shake-on-and-off"
%%%

Use `CameraShake.review` when players can disable shake. This pan carries a runner across a fixed panel. A one-pixel shift moves the runner below the panel for the entire pan. Turning shake off reveals the obstruction.

Import `Gamelib.Space.ShakeReview.Basic`.

```lean
namespace ModelingExamples.ReviewACameraMoveWithShakeOnAndOff
open Gamelib Gamelib.CameraRig Gamelib.CameraShake

def rig : CameraRig := ⟨⟨0,0,18,9⟩,(10,5)⟩
def runner : Target Nat := ⟨1,⟨8,3,1,1⟩,rig.screen⟩
def pan : Window := ⟨10,12,by decide⟩
def a : Shot := ⟨{value := 1},(0,2)⟩
def b : Shot := ⟨{value := 1},(8,2)⟩
def shake := play 0 10 [(2,(0,1))]
def inspectPanel (y : Nat) :=
  review 0 shake pan a b rig [runner] [⟨4,y,1,1⟩] {pan := some 8}

#guard checkMove 0 shake pan a b rig [runner] [⟨4,3,1,1⟩] {pan := some 8}
#guard !checkMove 0 shake pan a b rig [runner] [⟨4,2,1,1⟩] {pan := some 8}
#guard !(inspectPanel 1).passed
#guard (inspectPanel 1).baseObstructions.length == 1
#guard (inspectPanel 1).crossings.isEmpty
#guard (inspectPanel 2).crossings.map Crossing.witness == [11]
#guard (inspectPanel 3).passed
end ModelingExamples.ReviewACameraMoveWithShakeOnAndOff
```

:::table +header
*
  * Report field
  * What to inspect
*
  * `panOK`, `zoomOK`
  * Movement between base shots and change in scale against the supplied limits
*
  * `start`, `finish`
  * Base shot validity, shifted subject issues and edge excesses in pixels at each endpoint
*
  * `baseObstructions`
  * Panel overlaps with shake off, in normalized transition time
*
  * `crossings`, `breaches`
  * Panel overlaps and edge violations with shake on, in absolute ticks between endpoints
:::

Use `checkMove` for a yes or no answer. It checks the base move and both endpoints before scanning the interior holds. It stops at the first failure. `checkMove_eq` proves that the answer matches the full report’s `passed` field.

Use `review` to locate every violation. The compiled search looks up the combined displacement once per hold and shares it between panel and edge checks. It checks the final tick separately because a new hold can start there.

`review_iff` proves that `passed` is equivalent to `SafeMove`. It checks the base camera leg and the shifted projections throughout the move, including a new offset at the final tick. The two settings stay fixed for the duration of each check. Use `firstExcess?` separately for a limit on shake amplitude.

## Change settings during a camera move
%%%
tag := "modeling-change-settings-during-a-camera-move"
%%%

At tick 5 the player turns shake off. The next hold begins at tick 6 while shake is hidden. Turning it back on at tick 8 reveals the second hold for its two remaining ticks.

Import `Gamelib.Space.ShakeReview.Settings`.

```lean
namespace ModelingExamples.ChangeSettingsDuringACameraMove
open Gamelib Gamelib.CameraRig Gamelib.CameraShake

def plan := play 0 4 [(2,(0,2)),(4,(1,0))]
def changes : Timeline Nat Bool := [⟨5,false⟩,⟨8,true⟩]
def visible := withSettings plan true changes

#guard offset 0 visible 4 == (0,2)
#guard offset 0 visible 5 == (0,0)
#guard offset 0 visible 8 == (1,0)
#guard offset 0 visible 10 == (0,0)
#guard firstExcess? 0 visible 1 == some 4

def rig : CameraRig := ⟨⟨0,0,20,15⟩,(10,5)⟩
def runner : Target Nat := ⟨1,⟨8,5,1,1⟩,rig.screen⟩
def safeAt (y : Nat) :=
  checkAllSettings 0 plan ⟨4,10,by decide⟩ ⟨{value := 1},(3,4)⟩ ⟨{value := 1},(5,4)⟩
    rig [runner] [⟨5,y,1,1⟩] {pan := some 2}

#guard safeAt 4
#guard !safeAt 3
end ModelingExamples.ChangeSettingsDuringACameraMove
```

Pass `visible` to `review` to check this schedule. To cover all schedules, call {name}`Gamelib.CameraShake.checkAllSettings`. At tick 4, shake moves the runner down two pixels onto the panel at row 3. Moving the panel to row 4 keeps the runner clear.

The checker tests two constant settings, off and on. By {name}`Gamelib.CameraShake.checkAllSettings_iff`, both checks pass exactly when `review` passes for either initial setting and every finite sequence of changes. Switching takes effect immediately, including at the final tick. Hiding shake leaves its clock running.

`Timed.valueAt` uses the initial setting until the first assignment. Assignments apply on their tick, even at tick zero. The last input at a tied tick wins. `Booking.selectBy` accepts any setting type and a predicate on the setting, owner and task. It splits bookings at changes. `activeAt_selectBy` guarantees the same active tasks in the same order as filtering at each tick, including duplicate tasks. Use this for sustained effects. A system that treats each booking start as a trigger would retrigger on split boundaries.

Compiled `Booking.selectBy` builds an index, seeks to each booking's start and scans changes up to its end. Equal-time assignments produce one cut. An assignment that repeats the current value still splits a hold.

When several effects share the same setting, prepare the history once. Here a reduced-motion setting replaces a moving highlight with a stationary outline. The two effects use the same timing but opposite predicates.

Import `Gamelib.Time.Settings.Bookings`.

```lean
namespace ModelingExamples.SharedMotionSetting
open Gamelib

def reduced := Timed.prepare false [⟨5,true⟩,⟨8,false⟩]
def effect (name : String) : List (Booking Unit String) :=
  [⟨(),name,Window.mk 4 10⟩]

def moving := reduced.selectBy (fun on _ _ => !on) (effect "highlight")
def still := reduced.selectBy (fun on _ _ => on) (effect "outline")

#guard moving.map (fun b => (b.slot.start,b.slot.stop)) == [(4,5),(8,10)]
#guard still.map (fun b => (b.slot.start,b.slot.stop)) == [(5,8)]
end ModelingExamples.SharedMotionSetting
```

`Timed.SettingIndex.selectBy_prepare` proves that reusing the index returns the same fragments as `Booking.selectBy`. By `Timed.SettingIndex.selectBy_append`, you can process batches separately and concatenate their results in input order.

## Seek through setting changes
%%%
tag := "modeling-seek-through-setting-changes"
%%%

For one lookup, `Timed.latest?` returns the assignment in effect, including its tick. At tick 2 no write has taken effect. At tick 4 the player has set the volume to its initial value of 5. Both reads return 5 with `Timed.valueAt`, but only the second has a timestamp.

Import `Gamelib.Time.Settings.Basic`.

```lean
namespace ModelingExamples.LatestSetting
open Gamelib

def changes : Timeline Nat Nat := [⟨9,4⟩,⟨3,2⟩,⟨3,5⟩]
#guard Timed.latest? changes 2 == none
#guard Timed.latest? changes 4 == some ⟨3,5⟩
#guard Timed.valueAt 5 changes 2 == Timed.valueAt 5 changes 4

example (t : Nat) : Timed.valueAt 5 changes t =
    ((Timed.latest? changes t).map Timed.event).getD 5 :=
  Timed.valueAt_eq_latest 5 changes t
end ModelingExamples.LatestSetting
```

`Timed.latest_eq_some_iff` identifies the last input at the greatest timestamp through the query tick. Compiled code scans the input once for either lookup.

To deliver the commands at tick zero, start with all writes pending. The volume starts at 5. Two commands at tick zero set it to 2 and then mute it. A lookup at zero would give the final value without delivering those commands.

Import `Gamelib.Time.Settings.Cursor`.

```lean
namespace ModelingExamples.PlayFromZero
open Gamelib

def writes : Timeline Nat Nat := [⟨3,4⟩,⟨0,2⟩,⟨0,0⟩]
def start := Timed.Cursor.start 5 writes
def first := start.advance 0
def nextBatch := first.2.advance 3

#guard start.value == 5
#guard first.1 == [⟨0,2⟩,⟨0,0⟩]
#guard first.2.value == 0
#guard first.2.advance 0 == ([],first.2)
#guard nextBatch.2.advance 1 == ([],nextBatch.2)
#guard start.advance 3 == (first.1 ++ nextBatch.1,nextBatch.2)
end ModelingExamples.PlayFromZero
```

Pass the returned cursor to the next call. The theorem `Timed.Cursor.advance_append` proves that two calls deliver the same writes and final value as one call through the later tick. For records with their own timestamp function, use `TimeOrder.Cursor.start tick records` from `Gamelib.Time.Order.Delivery`. Both cursors sort once and need no search index.

Use `cursor.through t` when you only need the resulting cursor. It skips the delivered batch and keeps the last value and pending writes. Like `advance`, it cannot rewind.

For a list of preview frames, `Timed.sampleValues` returns one value per requested tick. The two writes at tick 3 leave the gain at zero. Both requests for that tick return zero.

Import `Gamelib.Time.Settings.Sampling`.

```lean
namespace ModelingExamples.SampleValues
open Gamelib

def gain : Timeline Nat Nat := [⟨7,1⟩,⟨3,2⟩,⟨3,0⟩]
#guard Timed.sampleValues 5 gain [2,3,3,7] == [5,0,0,1]
#guard Timed.sampleValues 5 gain [7,2,3] == [1,5,0]
end ModelingExamples.SampleValues
```

The compiled function walks the changes once in time order when the requested ticks never decrease. If a request goes backward, it builds one index for the batch and reads the ticks in the requested order.

When a replay jumps backward or a preview starts halfway through a level, use `Timed.prepare` once. Each lookup returns the current value and the remaining assignments in chronological order.

Import `Gamelib.Time.Settings.Index`.

```lean
namespace ModelingExamples.SeekThroughSettingChanges
open Gamelib

def volume := Timed.prepare 5 [⟨9,4⟩,⟨3,2⟩,⟨3,0⟩,⟨7,1⟩]
#guard (volume.lookup 8).value == 1
#guard (volume.lookup 3).value == 0
#guard (volume.lookup 3).remaining == [⟨7,1⟩,⟨9,4⟩]
#guard (volume.lookup 2).value == 5
#guard (volume.lookup 2).advance 3 == ([⟨3,2⟩,⟨3,0⟩],volume.lookup 3)
#guard (volume.lookup 3).advance 3 == ([],volume.lookup 3)
end ModelingExamples.SeekThroughSettingChanges
```

`Timed.prepare_eq` proves that the value agrees with `Timed.valueAt` and that all remaining assignments occur strictly after the query tick. When playback advances from tick 2 to tick 3, `advance` returns both writes at tick 3. The second write sets the volume to zero. Calling `advance` again at tick 3 returns an empty batch. An earlier tick also leaves the cursor in place. Use `lookup` to rewind.

The index shares tails of the sorted list. Building it takes O(n log n) time for n changes. Each lookup takes O(log n) time before processing the returned events.

For records with their own timestamps, pass the timestamp function to `TimeOrder.prepare`. Here the mixer receives two commands at tick 3. A lookup through that tick returns the last command. A range starting at tick 3 includes both commands in input order.

Import `Gamelib.Time.Order.Index`.

```lean
namespace ModelingExamples.MixerCommands
open Gamelib

def commands := [(7,"resume"),(3,"fade"),(3,"mute"),(9,"stop")]
def mixer := TimeOrder.prepare Prod.fst commands

#guard mixer.start.advance Prod.fst 3 == (mixer.atTick 3,mixer.lookup 3)
#guard (mixer.lookup 2).latest? == none
#guard (mixer.lookup 3).latest? == some (3,"mute")
#guard (mixer.lookup 3).remaining == [(7,"resume"),(9,"stop")]
#guard mixer.atTick 3 == [(3,"fade"),(3,"mute")]
#guard mixer.range 3 7 == mixer.atTick 3
#guard (mixer.lookup 3).advance Prod.fst 7 == ([(7,"resume")],mixer.lookup 7)
#guard mixer.range 3 10 == mixer.range 3 7 ++ mixer.range 7 10
#guard mixer.fromTick 7 == [(7,"resume"),(9,"stop")]
#guard mixer.range 9 3 == []
end ModelingExamples.MixerCommands
```

Choose the endpoints to match the question. The range `[3,7)` includes both commands at tick 3 and excludes the resume command. Advancing a cursor from 3 to 7 delivers only the resume command because playback has already processed tick 3. Pass the same timestamp function to `advance` and `prepare`. The theorem `TimeOrder.prepare_advance` proves that the new cursor agrees with a fresh lookup for any forward step.

`fromTick` shares the suffix starting at the first qualifying record. `range` returns the records in `[start,stop)` and takes O(log n + k) time for k returned records. The theorem `TimeOrder.prepare_range` proves that the result agrees with filtering the stable chronological order.

## Combine two setting timelines
%%%
tag := "modeling-combine-two-setting-timelines"
%%%

A dialogue slider and a mute switch both change at tick 3. Compute the effective volume once after both inputs settle. At tick 7 the slider moves while muted, so the resulting volume stays at zero.

Import `Gamelib.Time.Settings.Replay`.

```lean
namespace ModelingExamples.CombineTwoSettingTimelines
open Gamelib

def level : Timeline Nat Nat := [⟨7,8⟩,⟨3,2⟩,⟨3,4⟩]
def muted : Timeline Nat Bool := [⟨3,true⟩,⟨9,false⟩]
def volume (n : Nat) (off : Bool) := if off then 0 else n
def output := Timed.combine 5 level false muted volume

#guard output == [⟨3,0⟩,⟨7,0⟩,⟨9,8⟩]
#guard Timed.compact 5 output == [⟨3,0⟩,⟨9,8⟩]
#guard Timed.valueAt (volume 5 false) output 2 == 5
#guard Timed.valueAt (volume 5 false) output 9 == 8
end ModelingExamples.CombineTwoSettingTimelines
```

Each input has its own initial value. Within one timeline, the last assignment at a given tick wins. `combine_times` and `combine_ordered` guarantee exactly one output for each distinct input tick in increasing order. This includes assignments at tick zero and repeated output values. Empty inputs produce no updates.

`combine_replay` proves agreement with combining both current values at any tick. For custom sampling schedules, `Timed.replaySamples` requires that the initial value agree with the sample at zero unless zero has an update, and that the sample remain unchanged at every skipped tick.

## Keep only changes in effective value
%%%
tag := "modeling-keep-only-changes-in-effective-value"
%%%

In the example above, `Timed.compact 5 output` drops the repeated zero at tick 7. The slider still determines the volume at tick 9 because `combine` reads the slider before you compact the output. Keep the original assignments if each write triggers a callback.

`compact` requires decidable equality and checks distinct assignment ticks without scanning the gaps. At tick zero it compares the final assignment with the initial value. At later ticks it compares with the previous tick. `compact_times` and `compact_ordered` characterize the resulting ticks in strictly increasing order.

For a fixed initial value, `compact_replay` proves that every tick keeps its value and `compact_minimal` proves that any equivalent timeline has at least as many assignments. Use `compact_eq_iff` to compare two replays by comparing their compact timelines. Compacting twice gives the same result by `compact_idem`.

The player sets the volume twice at tick 3, ending at the initial value of 5. The write at tick 9 repeats the value from tick 7. Only the change at tick 7 survives.

Import `Gamelib.Time.Order`, `Gamelib.Time.Settings.Compact`.

```lean
namespace ModelingExamples.CompactVolume
open Gamelib

def writes : Timeline Nat Nat := [⟨7,2⟩,⟨3,0⟩,⟨9,2⟩,⟨3,5⟩]
def ordered := TimeOrder.sort Timed.atTime writes
#guard !TimeOrder.check Timed.atTime writes
#guard TimeOrder.firstViolation? Timed.atTime 0 writes == some ⟨1,7,3⟩
#guard ordered == [⟨3,0⟩,⟨3,5⟩,⟨7,2⟩,⟨9,2⟩]
#guard TimeOrder.checkFrom Timed.atTime 3 ordered
#guard !TimeOrder.checkFrom Timed.atTime 4 ordered
#guard Timed.compact 5 writes == [⟨7,2⟩]

example : (Timed.compact 5 ordered).Sublist ordered :=
  Timed.compact_sublist 5 ordered (TimeOrder.sort_ordered Timed.atTime writes)
end ModelingExamples.CompactVolume
```

`TimeOrder.checkFrom` accepts equal timestamps and rejects an initial tick below the supplied bound. Check the source before sorting if you need to locate a backward step. Here row 1 writes at tick 3 after row 0 wrote at tick 7. `TimeOrder.sort` preserves the original order of simultaneous writes. Compiled `Timed.compact` checks the order once, sorts only if needed and scans the chronological assignments. `compact_sublist_sort` proves that each retained write comes from the sorted input in order.

## Find the first replay difference
%%%
tag := "modeling-find-the-first-replay-difference"
%%%

A saved audio replay restores gain 4 when the player unmutes at tick 9. The expected gain is 8. The replay catches up one tick later, so comparing only the final gains would miss the error.

Import `Gamelib.Time.Settings.Sampling`.

```lean
namespace ModelingExamples.FindTheFirstReplayDifference
open Gamelib

def expected : Timeline Nat Nat := [⟨3,0⟩,⟨9,8⟩]
def saved : Timeline Nat Nat := [⟨3,0⟩,⟨9,4⟩,⟨10,8⟩]
def muted : Timeline Nat Bool := [⟨3,true⟩,⟨9,false⟩]

#guard Timed.firstDifference? 5 expected 5 saved == some 9
#guard Timed.firstDifference? 5 expected 0 (⟨0,5⟩ :: expected) == none
#guard Timed.firstMatch? 5 saved false muted (fun gain off => off && gain > 0) == none
end ModelingExamples.FindTheFirstReplayDifference
```

Both searches check tick zero and each distinct assignment tick in order. They read each setting after all writes at that tick. A write at zero can therefore erase a difference between initial values. Between assignments both values stay constant.

Use `firstMatch?` for a Boolean condition on two settings of potentially different types. Here it checks whether the saved gain ever stays positive while muted. For each search, the `_spec` theorem proves that a returned tick is the earliest match. The `_eq_none` theorem characterizes the result over all natural ticks, including the time after the last write.

## Measure how long settings disagree
%%%
tag := "modeling-measure-how-long-settings-disagree"
%%%

A muted channel leaks audio for two ticks, goes silent for one tick, then leaks for three more. The gain changes during the second leak. Count the five audible ticks and locate the first leak that lasts at least three consecutive ticks.

Import `Gamelib.Time.Settings.Windows`.

```lean
namespace ModelingExamples.MeasureHowLongSettingsDisagree
open Gamelib

def gain : Timeline Nat Nat := [⟨3,4⟩,⟨5,0⟩,⟨6,2⟩,⟨7,1⟩]
def muted : Timeline Nat Bool := [⟨2,true⟩,⟨9,false⟩]
def leaks := Timed.matchRuns 0 gain false muted
  (fun n off => off && n > 0) ⟨1,12,by decide⟩

#guard leaks.map (fun s => (s.start,s.stop)) == [(3,5),(6,9)]
#guard Window.totalTicks leaks == 5
#guard Window.firstContinuous? leaks 3 == some 6
#guard Window.firstContinuous? leaks 4 == none
end ModelingExamples.MeasureHowLongSettingsDisagree
```

`Timed.matchRuns` splits the half-open query at assignment ticks from either input. It checks the two effective values at each part's start and merges adjacent matches. A write at the query start takes effect immediately. A write at the stop lies outside the query. After partitioning, the compiled function advances one cursor per input. It consumes all writes at a boundary before it tests the predicate.

`matchRuns_spec` proves that the intervals are ordered, separated by gaps and cover exactly the matching ticks inside the query. `matchTicks_eq` equates their total length with a tick-by-tick count. `matchContinuous_iff` characterizes uninterrupted coverage for a requested duration.

`Window.firstContinuous?` accepts arbitrary windows and merges overlapping or touching windows before searching. For a positive duration it returns the earliest start of a sufficiently long run, or `none` if no run qualifies. Zero ticks require no coverage, so the result is always `some 0`, even for an empty input or a query starting later. See `Window.firstContinuous?_spec` for both outcomes.

## Find the longest display interval and gap
%%%
tag := "modeling-find-the-longest-display-interval-and-gap"
%%%

A tutorial shows a hint on two UI layers. One layer hands off to the other at tick 4. The hint stays visible from tick 1 through tick 5. It returns at tick 8 for another five ticks.

Import `Gamelib.Time.Runs.Duration`, `Gamelib.Time.Runs.Gaps`.

```lean
namespace ModelingExamples.FindTheLongestDisplayIntervalAndGap
open Gamelib

def visible : List Window := [Window.mk 8 13, Window.mk 4 6, Window.mk 1 4]
def review := Window.mk 0 14
def missing := review.gaps visible
def bounds (w : Window) := (w.start,w.stop)

#guard (Window.longestRun? visible).map bounds == some (1,6)
#guard missing.map bounds == [(0,1),(6,8),(13,14)]
#guard (Window.longestRun? missing).map bounds == some (6,8)
#guard Window.totalTicks missing == 4
end ModelingExamples.FindTheLongestDisplayIntervalAndGap
```

Use `Window.longestRun?` to find the earliest of the longest uninterrupted intervals. It merges touching and overlapping windows before comparing lengths. Empty input gives `none`. The proof in `longestRun?_spec` compares the result with every interval whose ticks the input covers.

Use `review.gaps visible` to restrict missing time to the half-open review window. With no visible intervals, the entire review window is missing. Full coverage yields an empty list. `gaps_spec` proves that the gaps have positive separation and contain exactly the uncovered ticks inside the review window. Both functions work on interval boundaries, so a long pause costs no extra steps.

## Seek through a display schedule
%%%
tag := "modeling-seek-display-runs"
%%%

A replay editor shows the same hint on several layers. The layers hand off at tick 4, so the hint stays visible from tick 1 until tick 6. Prepare the schedule once when the editor will seek through many frames or review windows.

Import `Gamelib.Time.Runs.Index`.

```lean
namespace ModelingExamples.SeekDisplayRuns
open Gamelib

def hint := Window.prepareRuns [Window.mk 8 12, Window.mk 1 4, Window.mk 4 6]
def menu := Window.prepareRuns [Window.mk 5 9]
def review := Window.mk 3 10

#guard hint.runAt? 4 == some (Window.mk 1 6)
#guard hint.runAt? 6 == none
#guard hint.coveredUntil 4 == 6
#guard hint.coveredUntil 7 == 7
#guard hint.overlapping review == [Window.mk 1 6, Window.mk 8 12]
#guard hint.clipRuns review == [Window.mk 3 6, Window.mk 8 10]
#guard hint.gaps review == [Window.mk 6 8]
#guard hint.subtractRuns menu review == [Window.mk 3 5, Window.mk 9 10]
end ModelingExamples.SeekDisplayRuns
```

`overlapping` returns whole merged runs. Use `clipRuns` when both endpoints must stay within the review. At tick 7 the hint is already absent, so `coveredUntil` returns 7. The index stores merged coverage. Keep the original windows if you need to identify which layer displayed the hint.

For one review, call `review.clipRuns windows` directly. For repeated reviews, `Window.prepareRuns` merges touching and overlapping intervals and indexes their exclusive stops. With R merged runs, a point query takes O(log(R + 1)) time. An interval query also visits the overlapping runs. A run ending at the review start or starting at the review stop does not overlap. Build a new index after editing the schedule.

The theorems `Window.prepareRuns_clipRuns`, `Window.prepareRuns_gaps` and `Window.prepareRuns_subtractRuns` prove equality with the corresponding list operations, including the order and endpoints of the returned intervals.

## Subtract blocked time from a display schedule
%%%
tag := "modeling-subtract-blocked-time"
%%%

A prompt can appear during two intervals. A menu hides it from tick 4 until tick 6 and again from tick 8 until tick 10. Review ticks 2 through 11.

Import `Gamelib.Time.Runs.Difference`.

```lean
namespace ModelingExamples.SubtractBlockedTime
open Gamelib

def review := Window.mk 2 12
def prompt := [Window.mk 9 14, Window.mk 0 7]
def menu := [Window.mk 4 6, Window.mk 8 10]

#guard review.intersect? (Window.mk 12 15) == none
#guard review.clipRuns prompt == [Window.mk 2 7, Window.mk 9 12]
#guard review.subtractRuns prompt menu ==
  [Window.mk 2 4, Window.mk 6 7, Window.mk 10 12]
#guard review.subtractRuns menu prompt == [Window.mk 8 9]
end ModelingExamples.SubtractBlockedTime
```

`review.subtractRuns prompt menu` keeps the ticks when the prompt can appear and the menu is closed. Reversing the inputs finds menu time outside the prompt schedule. Both results exclude tick 12. Use `review.gaps menu` for all menu-free time, including ticks when the prompt cannot appear.

`Window.subtractRuns_spec` proves that the result covers exactly the requested ticks and leaves a gap between consecutive runs. The compiled function scans the inputs and discards disjoint windows before sorting. The scan still visits the input records even when the review is short.

## Find the first tick when two display schedules differ
%%%
tag := "modeling-compare-display-coverage"
%%%

A hint should stay visible from tick 1 until tick 8. At tick 4 the HUD hands it to a second layer. If the second layer starts at tick 5, the player misses one tick.

Import `Gamelib.Time.Runs.Merge`.

```lean
namespace ModelingExamples.CompareDisplayCoverage
open Gamelib

def expected := [Window.mk 1 8]
def handoff := [Window.mk 4 8, Window.mk 1 4]
def late := [Window.mk 5 8, Window.mk 1 4]

#guard Window.firstDifference? expected handoff == none
#guard Window.firstDifference? expected late == some 4

example : Window.runs handoff = Window.runs expected := by
  rw [Window.runs_eq_iff]
  intro t
  simp [handoff,expected,Window.active]
  omega
end ModelingExamples.CompareDisplayCoverage
```

`Window.firstDifference?` merges each schedule, then compares the starts and exclusive stops of corresponding runs. It ignores duplicate windows and layer ownership. A difference in stop ticks counts at the earlier stop. The comparison visits run boundaries and skips the ticks between them.

`Window.firstDifference?_spec` proves that exactly one schedule covers the reported tick and that both schedules agree at every earlier tick. By `Window.firstDifference?_eq_none`, a result of `none` means the schedules agree at every tick. Use `Window.runs_eq_iff` to prove the same property by comparing the merged lists.

## Count distinct items on screen
%%%
tag := "modeling-count-distinct-items-on-screen"
%%%

Two UI layers draw the same prompt. Count the prompt once while either layer shows it. A second prompt appears at tick 3, so the screen exceeds its one-prompt limit until tick 5.

Import `Gamelib.Time.Runs.Bookings`, `Gamelib.Time.Capacity.Peak`, `Gamelib.Time.Capacity.Overload`.

```lean
namespace ModelingExamples.CountDistinctItemsOnScreen
open Gamelib

def layers : List (String × List Window) :=
  [("map",[Window.mk 1 4]),("help",[Window.mk 3 5]),("map",[Window.mk 2 7])]
def plan := Window.bookingsBy () layers Prod.fst Prod.snd
def budget : Capacity String := {limit := 1}

#guard Capacity.activeAt () plan 2 == ["map"]
#guard budget.peak () plan == 2
#guard budget.peakTime () plan == 3
private def checkResult1 : Bool :=
  (budget.overloadWindows () plan).map (fun (w,ids) => (w.start,w.stop,ids)) ==
    [(3,5,["map","help"])]
#guard checkResult1
end ModelingExamples.CountDistinctItemsOnScreen
```

Pass an owner, the input rows, a key function and a function that returns the windows for each row. Choose a key that identifies one item across layers. `Window.bookingsBy` merges touching and overlapping windows within each key. Use the same owner for capacity queries. The default cost counts each active key once. Supply a custom `Capacity.cost` to weight the items.

`Window.activeAt_bookingsBy` gives the active keys in order of first appearance in the input, even if the first row for a key has no windows. `mem_activeAt_bookingsBy` characterizes membership at a tick and `activeAt_bookingsBy_nodup` guarantees unique keys. The runs module uses `Gamelib.Core.Grouping.Ordered` for key lookup.

## Identify the bookings at peak demand
%%%
tag := "modeling-identify-the-bookings-at-peak-demand"
%%%

Two players share one notification slot. Demand exceeds the limit at tick 1 and reaches its maximum of three at tick 6. The first and third notifications have the same content and timing. Their input indices distinguish them.

Import `Gamelib.Time.Routing.Pool`.

```lean
namespace ModelingExamples.IdentifyTheBookingsAtPeakDemand
open Gamelib

def notices : List (Booking Nat String) :=
  [⟨0,"Ready",Window.mk 6 8⟩,⟨0,"Joined",Window.mk 0 3⟩,
   ⟨1,"Ready",Window.mk 6 8⟩,⟨1,"Joined",Window.mk 1 7⟩]

def peak := Booking.routingPeakWitness notices
#guard peak.1 == 6
#guard peak.2.map Prod.snd == [0,2,3]

def conflict := Booking.routingShortage? notices 1
private def checkResult1 : Bool :=
  conflict.map (fun (t,rows) => (t,rows.map Prod.snd)) == some (6,[0,2])
#guard checkResult1
#guard (Booking.routingShortage? notices 3).isNone

def plan := Booking.routeNumbered notices
#guard plan.map (fun p => (p.1.owner,p.1.task,p.2)) ==
  [(0,"Ready",1),(0,"Joined",0),(1,"Ready",0),(1,"Joined",2)]
end ModelingExamples.IdentifyTheBookingsAtPeakDemand
```

Use `routingPeakWitness` to get the earliest peak tick and all active bookings there. Each pair contains the original booking and its zero-based index. The list preserves input order and duplicates. Empty input gives tick zero and an empty list. See `routingPeakWitness_spec` for the ordering and maximum guarantees.

For a limit of `n` interchangeable slots, `routingShortage?` returns the first `n + 1` entries at that peak if demand exceeds the limit. The peak can occur after the first overload. By `routingShortage?_spec`, the returned bookings cannot fit and every smaller list fits when each booking may use any slot. The check requires no assignment search.

Use `Booking.routeNumbered` to assign the smallest possible pool of interchangeable slots. In the example, slot 0 shows the second notification and later the third. The output pairs each booking with a zero-based slot in input order, including duplicate bookings. The routing module imports `Gamelib.Time.Channels` to pack all owners together, then sorts the assignments by original index.

By `routeNumbered_valid`, the assignment respects the peak bound and no two bookings overlap on the same slot. `routable_numbered_iff` proves that a given slot count suffices exactly when it meets peak demand. By `routingShortage?_none_iff_routable`, a shortage result of `none` therefore guarantees a complete assignment for interchangeable slots. Eligibility restrictions and {ref "modeling-keep-returning-prompts-in-the-same-slot"}[stable placement] can still prevent a complete assignment.

## Assign shared slots by name
%%%
tag := "modeling-assign-shared-slots-by-name"
%%%

A HUD has two notification slots, `left` and `right`. Two messages overlap at tick 3. A third can reuse the first message's slot at tick 5. Listing `left` twice still gives the HUD only one left slot.

Import `Gamelib.Time.Routing.Pool`.

```lean
namespace ModelingExamples.AssignSharedSlotsByName
open Gamelib

def messages : List (Booking Nat String) :=
  [⟨0,"Ready",Window.mk 1 5⟩,⟨1,"Joined",Window.mk 3 7⟩,
   ⟨0,"Go",Window.mk 5 8⟩]

private def checkResult1 : Bool :=
  match Booking.routePool ["left","left","right"] messages with
    | .ok [(_,a),(_,b),(_,c)] => a == c && a != b
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match Booking.routePool ["left","left"] messages with
    | .error (tick,core) => tick == 3 && core.map Prod.snd == [0,1]
    | .ok _ => false
#guard checkResult2
end ModelingExamples.AssignSharedSlotsByName
```

Use `routePool` when every booking can use any slot in one shared list. Choose any slot ID type with decidable equality. The first distinct name corresponds to slot 0, the next to slot 1 and so on. `routePool_numbered` proves that translating the assigned names back to numbers recovers `routeNumbered` in input order.

By `routable_pool_iff`, a complete assignment exists exactly when the number of distinct names covers peak demand. `routePool_spec` guarantees a valid assignment on success. On failure you get the earliest peak tick and a smallest conflicting list of bookings paired with their original indices. For different eligibility lists per booking, use {ref "audio-route-clips-to-eligible-channels"}[`routeChannels`].

## Check a proposed slot assignment
%%%
tag := "modeling-check-a-proposed-slot-assignment"
%%%

Help must appear on the right. Map can use either side but should return to its original side. The proposed list puts Help on the left while Map still occupies it, then moves Map to the right.

Import `Gamelib.Time.Routing.Audit`.

```lean
namespace ModelingExamples.CheckAProposedSlotAssignment
open Gamelib

def prompts : List (Booking Unit String) :=
  [⟨(),"Map",Window.mk 0 2⟩,⟨(),"Help",Window.mk 1 3⟩,⟨(),"Map",Window.mk 3 5⟩]
def allowed (b : Booking Unit String) :=
  if b.task == "Help" then ["right"] else ["left","right"]
def review := Booking.auditStable allowed Booking.task prompts
def proposed := review ["left","left","right"]

#guard proposed.ineligible == [1]
#guard proposed.overlaps == [(0,1)]
#guard proposed.moved == [(0,2)]
#guard Booking.checkRouting allowed prompts ["left","right","right"]
#guard !Booking.checkStable allowed Booking.task prompts ["left","right","right"]
#guard (review ["left","right","right"]).moved == [(0,2)]
#guard (review ["left","right","left"]).ok

def short := review ["left","right"]
#guard (short.expected,short.supplied) == (3,2)
#guard !short.ok
end ModelingExamples.CheckAProposedSlotAssignment
```

Supply one slot ID per booking in input order. For a yes or no answer, use `Booking.checkRouting` or `Booking.checkStable`. Both reject mismatched lengths and stop on failure. The theorems `checkRouting_eq` and `checkStable_eq` prove that these answers match the corresponding report’s `ok` field.

Use `Booking.auditRouting` for eligibility and overlap checks. It leaves `moved` empty. Use `Booking.auditStable` to check every pair of occurrences with the same key, including occurrences separated by a gap.

Indices start at zero. Both checks compare the paired prefix when the lengths differ. The unmatched suffix starts at the smaller of `expected` and `supplied`. Each pair list follows input order by first index, then second index. A booking can appear in several errors. When bookings arrive in start order, the compiled overlap scan visits only pairs with overlapping windows. For N paired entries and K overlapping pairs, it takes O(N + K) work with constant-time channel comparisons. Eligibility checks also scan the allowed lists. Unsorted input can require all pair comparisons. The report can contain quadratically many entries.

The two Map bookings can use different slots under `auditRouting`. `auditStable` compares all pairs for moves, including pairs separated by a gap.

`auditRouting_iff` and `auditStable_iff` equate a passing report with equal input lengths and the corresponding routing rules. Use `auditRouting_ineligible`, `auditRouting_overlaps` and `auditStable_moved` to reason about individual entries.

## Audit channel changes on long schedules
%%%
tag := "modeling-audit-indexed-channels"
%%%

Use `Booking.auditStableIndexed` when the key supports hashing. Only the key needs a hash function. A channel change affects every earlier occurrence of the same key on a different channel. Here the last Map prompt conflicts with the first and third prompts.

Import `Gamelib.Time.Routing.Indexed`.

```lean
namespace ModelingExamples.IndexedChannels
open Gamelib

def prompts : List (Booking Unit String) :=
  [⟨(),"Map",Window.mk 0 1⟩,⟨(),"Help",Window.mk 1 2⟩,
   ⟨(),"Map",Window.mk 2 3⟩,⟨(),"Map",Window.mk 3 4⟩]

def allowed (_ : Booking Unit String) := ["left","right"]

def review := Booking.auditStableIndexed allowed Booking.task prompts
def passes := Booking.checkStableIndexed allowed Booking.task prompts

#guard !passes ["left","left","left","right"]
#guard passes ["left","right","left","left"]

example (slots : List String) : passes slots = (review slots).ok :=
  Booking.checkStableIndexed_eq allowed Booking.task prompts slots

#guard (review ["left","left","left","right"]).moved == [(0,3),(2,3)]
#guard (review ["left","right","left","left"]).ok

example (slots : List String) :
    review slots = Booking.auditStable allowed Booking.task prompts slots :=
  Booking.auditStableIndexed_eq allowed Booking.task prompts slots

end ModelingExamples.IndexedChannels
```

Use `checkStableIndexed` to avoid storing pairs of failures. After ordinary routing passes, the check keeps the first channel per key and stops at the first change. With expected constant-time hash operations and equality, this extra check takes expected linear time and stores one entry per distinct key. The overlap check can still take quadratic time.

Use `auditStableIndexed` for the full report. The index groups consecutive equal channels within each key. For N paired entries and M reported moves, collecting moves takes O(N + M) expected work with constant-time equality and expected constant-time hash table operations. Hash collisions can slow the lookup. The report itself can contain quadratically many moves. Eligibility and overlap checks have the same cost as in {ref "modeling-check-a-proposed-slot-assignment"}[`auditRouting`].

For other data, `consistentBy` checks whether each key maps to one value. Use `conflictingPairsBy` to list all disagreements. The output lists zero-based positions in order of the first index and then the second.

## Repair a slot assignment within budget
%%%
tag := "modeling-repair-a-slot-assignment-within-budget"
%%%

Map appears twice and must keep its side. Moving its first appearance costs five points. Moving any other prompt costs three. Without a fixed slot, moving the last Map prompt to the left costs three. Fixing the last Map prompt on the right forces the first Map prompt to move right and Help to move left, for a total of eight.

Import `Gamelib.Time.Routing.Search`.

```lean
namespace ModelingExamples.RepairASlotAssignmentWithinBudget
open Gamelib

def prompts : List (Booking Unit String) :=
  [⟨(),"Map",Window.mk 0 1⟩,⟨(),"Help",Window.mk 0 2⟩,
   ⟨(),"Chat",Window.mk 2 3⟩,⟨(),"Map",Window.mk 3 4⟩]
def sides (_ : Booking Unit String) := ["left","right"]
def price (request : Nat × String) := if request.1 == 0 then 5 else 3
def draft := ["left","right","right","right"]
def repair := Booking.repairStable sides Booking.task price prompts
def fixed := [(3,"right")]

private def checkResult1 : Bool :=
  match repair [] draft with
    | .assigned _ edits total => edits == [(3,"right")] && total == 3
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match repair fixed draft with
    | .assigned pairs edits total =>
      pairs.map Prod.snd == ["right","left","right","right"] &&
      edits == [(0,"left"),(1,"right")] && total == 8
    | _ => false
#guard checkResult2

def within := Booking.repairStableWithin sides Booking.task price prompts fixed draft
#guard (within 7).isNone
#guard (within 8).map Prod.snd == some 8
end ModelingExamples.RepairASlotAssignmentWithinBudget
```

Pass fixed requests as zero-based index and slot pairs. Supply the draft in booking order. A short draft leaves the remaining bookings free of change costs. Each edit records the index and *original* slot. Read the replacement from the returned assignment. For the fewest changed entries, use `fun _ => 1` as the price.

`repairStable` returns `.invalidRow` for an out-of-range fixed request or extra draft entry, and `.impossible` when no legal assignment honors the fixed requests. `repairStable_spec` proves that a successful assignment passes `auditStable` and minimizes the sum of edit prices. `mem_missedSlots` identifies the changed entries.

Use `repairStableWithin` for an inclusive budget. By `repairStableWithin_spec`, success still gives a minimum-cost assignment. A result of `none` covers invalid indices, infeasibility and costs above budget. Use the unbounded version to distinguish these cases. Both searches can take exponential time.

## Diagnose conflicting fixed slots
%%%
tag := "modeling-diagnose-conflicting-fixed-slots"
%%%

Map must stay on the same side each time it appears. The first request fixes Map on the left and the last fixes it on the right. The middle request fixes Chat on the right and can stay in place.

Import `Gamelib.Time.Routing.Search`.

```lean
namespace ModelingExamples.DiagnoseConflictingFixedSlots
open Gamelib

def prompts : List (Booking Unit String) :=
  [⟨(),"Map",Window.mk 0 1⟩,⟨(),"Help",Window.mk 0 2⟩,
   ⟨(),"Chat",Window.mk 2 3⟩,⟨(),"Map",Window.mk 3 4⟩]
def sides (_ : Booking Unit String) := ["left","right"]
def fixed := [(0,"left"),(2,"right"),(3,"right")]
def diagnose := Booking.routeStablePinned sides Booking.task prompts
def options := Booking.stableOptions sides Booking.task prompts

private def checkResult1 : Bool :=
  match diagnose fixed with
    | .conflict core => core == [(0,"left"),(3,"right")]
    | _ => false
#guard checkResult1

#guard options fixed 3 == some []
#guard options (fixed.eraseIdx 2) 3 == some ["left"]
#guard options fixed 4 == none
private def checkResult2 : Bool :=
  match diagnose ((3,"left") :: fixed.eraseIdx 2) with
    | .assigned pairs => pairs.map Prod.snd == ["left","right","right","left"]
    | _ => false
#guard checkResult2
end ModelingExamples.DiagnoseConflictingFixedSlots
```

Use `routeStablePinned` to investigate an impossible {ref "modeling-repair-a-slot-assignment-within-budget"}[repair]. An `.invalidRow` identifies a request outside the booking list. An `.impossible` result means the bookings cannot fit even without fixed requests. On `.conflict`, the returned requests alone prevent a complete stable assignment. Any proper sublist of those requests permits one. Other conflicts may remain in the original list. See `routeStablePinned_spec`.

To replace a request, remove it by its position in the request list and query the original booking index. Here request 2 refers to booking 3. `stableOptions` lists each eligible slot once in first appearance order, keeping only choices that extend to a complete stable assignment under the remaining requests. Each candidate can require a separate search.

`none` means the queried booking index is out of range. For an existing booking, `some []` means no assignment satisfies the supplied requests and routing rules. See `stableOptions_iff`, `stableOptions_nodup`, `stableOptions_none_iff` and `stableOptions_empty_iff`.

## Keep returning prompts in the same slot
%%%
tag := "modeling-keep-returning-prompts-in-the-same-slot"
%%%

The HUD shows Map and Help together, then Help and Chat, then Chat and Map. Two slots suffice if Map can move when it returns. Keeping each prompt in its original slot requires three slots because every pair appears together at some point.

Import `Gamelib.Time.Routing.Minimum`, `Gamelib.Time.Channels`.

```lean
namespace ModelingExamples.KeepReturningPromptsInTheSameSlot
open Gamelib

def prompts : List (Booking Unit String) :=
  [⟨(),"Map",Window.mk 0 1⟩,⟨(),"Help",Window.mk 0 2⟩,
   ⟨(),"Chat",Window.mk 1 3⟩,⟨(),"Map",Window.mk 2 3⟩]
def slots (_ : Booking Unit String) := ["left","right"]

#guard (Booking.channels () prompts).length == 2
#guard Booking.routingPeak prompts == 2
def blockedPrompts :=
  match Booking.routeStableOrConflict slots Booking.task prompts with
  | .ok _ => []
  | .error core => core.map Booking.task
#guard blockedPrompts == ["Map","Help","Chat","Map"]
#guard (Booking.minimumStable Booking.task prompts 2).isNone
#guard (Booking.minimumStable Booking.task prompts 3).map Prod.fst == some 3
#guard (Booking.minimumStable Booking.task prompts (10^30)).map Prod.fst == some 3
end ModelingExamples.KeepReturningPromptsInTheSameSlot
```

Use `routeStable` for named slots. Supply the eligible slots for each occurrence and a key for the item that must keep its slot. All bookings share one pool. The result lists booking and slot pairs in input order. Each occurrence occupies its slot until the exclusive stop. Overlapping occurrences of the same key make the assignment impossible. If they describe one visible item, {ref "modeling-count-distinct-items-on-screen"}[merge the windows by key] first.

`routeStable_valid` proves eligibility, non-overlap and consistent placement. `routeStable_none_iff` rules out all valid assignments on failure. Use `routeStableOrConflict` to return the same assignment or the failing sublist from `stableConflict`. Both Map occurrences belong to the conflict even though they have the same eligible slots. By `stableConflict_minimal`, removing any occurrence from that sublist restores feasibility. Other failing sublists may be smaller.

Use `minimumStable` for interchangeable slots numbered from zero. Pass an inclusive upper limit. `minimumStable_spec` guarantees a valid assignment at the smallest feasible size or rules out every size through the limit. An empty list needs zero slots. The routing module imports `Gamelib.Core.Threshold.Witness` for binary search.

If two occurrences of one key overlap, no pool size works. Otherwise, one slot per distinct key suffices by `stableDistinct_iff`. For the four occurrences above, even a limit of `10^30` requires at most three candidate slots per occurrence.

Use `Booking.routingPeak` to count the most bookings active at once across all owners. `routingPeak_spec` proves that some tick reaches this count and no tick exceeds it. By `routingPeak_le`, every valid assignment to numbered slots needs at least that many slots.

`minimumStable` tries this lower bound first and rejects smaller limits without building slot choices. If the peak count suffices, the search returns that assignment. Otherwise it uses binary search up to the smaller of the limit and the number of distinct keys. `minimumStable_eq` proves that these shortcuts preserve the original assignment, including tie choices. The overlap check can compare every pair of occurrences. The assignment search can still take exponential time.

## Combine a list of setting timelines
%%%
tag := "modeling-combine-a-list-of-setting-timelines"
%%%

Three audio channels change gain independently. Two channels change together at tick 2. The third keeps its initial gain. The output records one combined gain per distinct input tick.

Import `Gamelib.Time.Settings.Sampling`.

```lean
namespace ModelingExamples.CombineAListOfSettingTimelines
open Gamelib

def channels : List (Nat × Timeline Nat Nat) :=
  [(1,[⟨2,4⟩,⟨5,0⟩]),(2,[⟨2,0⟩]),(3,[])]
def mix := Timed.combineMany channels List.sum
#guard mix == [⟨2,7⟩,⟨5,3⟩]
#guard Timed.valueAt (channels.map Prod.fst).sum mix 1 == 6
#guard Timed.combineMany channels id == [⟨2,[4,0,3]⟩,⟨5,[0,0,3]⟩]
end ModelingExamples.CombineAListOfSettingTimelines
```

Use a common value type for all tracks. The combining function receives values in input order, including duplicate tracks. With no tracks it receives the empty list for the initial value and there are no updates. The compiled function advances one cursor per track. Each distinct timestamp still requires a visit to every track, even if only one changes.

`combineMany_times` and `combineMany_ordered` establish the update schedule. `combineMany_replay` proves that replay from the combined initial values agrees with querying every track separately.

## Route a camera around a panel
%%%
tag := "modeling-route-a-camera-around-a-panel"
%%%

The direct pan crosses a panel. Generate candidate shots around its corners and search for the fewest transitions that keep the subject visible.

Import `Gamelib.Space.CameraRoute`.

```lean
namespace ModelingExamples.RouteACameraAroundAPanel
open Gamelib Gamelib.CameraRig

def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
def marker : Target Nat := ⟨0,⟨8,4,1,1⟩,rig.screen⟩
def panel : Rect := ⟨4,1,1,3⟩
def shot (x y : Nat) : Shot := ⟨{value := 1},(x,y)⟩
def start := shot 0 2
def finish := shot 8 2
def via := rig.detours [marker] [panel] [start.zoom]
def route := rig.cameraRoute [marker] [panel] {} start finish

def safe := rig.checkPath [marker] [panel] {} start finish
#guard !safe [finish]
#guard safe [shot 3 0,shot 5 0,finish]

#guard route [] 3 == .unreachable
#guard route via 2 == .cutoff
#guard route via 3 == .found [shot 3 0,shot 5 0,finish]
end ModelingExamples.RouteACameraAroundAPanel
```

For a path you already have, import `Gamelib.Space.CameraRoute.Check` and call
{name Gamelib.CameraRig.checkPath}`checkPath`. The direct pan fails because the marker
passes behind the panel. The two intermediate shots avoid it.
{name Gamelib.CameraRig.checkPath_iff}`checkPath_iff` relates this check to
{name Gamelib.CameraRig.SafePath}`SafePath`.

The returned list from `cameraRoute` contains each arrival, including the destination. Starting at a valid destination takes zero transitions. Invalid endpoints give `.unreachable` at any depth.

`CameraLimits.pan` caps the Manhattan distance in world units per transition. `zoomChange` caps the absolute change in pixels per world unit. Both limits are inclusive and default to unrestricted. `checkLeg` checks these limits and runs `checkTransition` for a single pair of shots.

`detours` proposes valid shots just outside the corners of each blocked region at the supplied scales. Compiled code expands each distinct zoom level once and keeps the first occurrence of each shot. Repeating a zoom level leaves route priority unchanged. Add your own shots to bridge long gaps or follow a particular route. A tight pan limit can require extra intermediate shots along a straight line.

`cameraRoute_spec` proves that a found path uses the fewest transitions among the supplied choices. Each leg respects the limits and keeps the subject clear of the HUD under linear screen interpolation. A cutoff excludes paths through the given depth. An unreachable result excludes all paths using these choices. Other camera positions may still work. An invalid certificate gives no conclusion.

## Search every valid camera origin
%%%
tag := "modeling-search-every-valid-camera-origin"
%%%

A four-unit pan limit prevents the camera from reaching any of the corner shots in one step. Searching every legal origin finds a route through two other points.

Import `Gamelib.Space.CameraRoute`.

```lean
namespace ModelingExamples.SearchEveryValidCameraOrigin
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
end ModelingExamples.SearchEveryValidCameraOrigin
```

`gridRoute_spec` covers every origin on the specified intermediate zoom grids. The start and destination can use other scales. An empty scale list permits a direct transition or staying at the destination. A cutoff rules out all paths within the transition limit. The search checks direct travel before expanding the grid.

Use `frameBox` for the rectangle of origins satisfying map and window constraints at unit scale. `clearRegions` removes the origins blocked by overlays. `Rect.uncovered` performs this subtraction without visiting individual points. `gridShots` applies the same calculation at each requested scale and lists every surviving shot. `mem_gridShots` proves that membership is equivalent to a listed scale and a valid shot.

With a pan limit, `gridRoute` keeps the valid regions as rectangles. At each shot it skips scales beyond the zoom limit and clips each remaining rectangle to the square within the pan limit on both axes. It rounds the lower edges up and the upper edges down on each destination grid. The final Manhattan distance and HUD checks remove invalid steps. The destination is always considered separately.

For example, a one-unit pan at unit scale requires at most nine grid positions around each visited origin, regardless of map size. Without a pan limit, the search expands every valid position at the listed scales and can check a quadratic number of transitions. Use `cameraRoute` when you only need to compare selected positions.

## Test a doorway with different footprints
%%%
tag := "modeling-test-a-doorway-with-different-footprints"
%%%

The wall at x = 2 leaves one open row at y = 1. Both actors fit at the start and destination. Only the shorter one can cross.

Import `Gamelib.Space.Passage`.

```lean
namespace ModelingExamples.TestADoorwayWithDifferentFootprints
open Gamelib

def room : FloorPlan := ⟨⟨0,0,5,3⟩, [⟨2,0,1,1⟩, ⟨2,2,1,1⟩]⟩

#guard room.route (1,1) (0,1) (4,1) GridMove.unitSteps 4 ==
  .found (List.replicate 4 (.east 1))
#guard room.route (1,2) (0,1) (4,1) GridMove.unitSteps 9 == .unreachable
#guard room.follow (1,1) (0,0) [.east 4] == none
#guard room.follow (1,1) (0,1) [.east 4] == some (4,1)
end ModelingExamples.TestADoorwayWithDifferentFootprints
```

Pass the footprint as `(width,height)` and positions as the top-left corner. Coordinates increase to the right and down. Walls can touch the footprint along an edge. Each move sweeps the entire rectangle along one axis. A zero-length move checks the current placement. Moving past coordinate zero fails.

Use `follow` to test a proposed path. Use `route` to minimize the number of moves from the supplied list. For example, `.east 4` costs one move and checks the three intermediate positions too. The model keeps the footprint fixed and the walls stationary.

`route_sound` proves shortest length for a found route. A `cutoff` excludes routes through the given move count. An `unreachable` result excludes routes of any length, including when either endpoint fails the fit check. Treat `invalidCertificate` as inconclusive. With the same anchors and moves, `unreachable_larger` extends an impossibility result for a positive footprint to any footprint at least as wide and tall.

## Score race checkpoints before a collision
%%%
tag := "modeling-checkpoint-crossings"
%%%

A car moves from position 0 to 12 in one step. For each gate, subtract its position from the car's position at each endpoint. These signed distances must vary linearly during the step. Gate A at position 3 has distances −3 and 9, so the car reaches it a quarter of the way through the step.

At gate B, record the checkpoint before awarding the bonus or playing the chime. Lower priority numbers run first. {name Gamelib.Crossing.ranked_ties}`ranked_ties` proves that hits with the same time and priority keep their input order, including duplicates.

Import `Gamelib.Space.Crossing`.

```lean
namespace ModelingExamples.CheckpointCrossings
open Gamelib

def gates : List (Crossing.Trigger String) :=
  [⟨"finish", -9, 3, 0⟩, ⟨"bonus", -6, 6, 1⟩, ⟨"gate A", -3, 9, 0⟩,
   ⟨"gate B", -6, 6, 0⟩, ⟨"chime", -6, 6, 1⟩]

#guard Crossing.reach.sweep gates ==
  [⟨1/4, "gate A"⟩, ⟨1/2, "gate B"⟩, ⟨1/2, "bonus"⟩, ⟨1/2, "chime"⟩, ⟨3/4, "finish"⟩]
#guard Crossing.reach.sweep gates (some (1/2)) == [⟨1/4, "gate A"⟩]

#guard Crossing.reach.fraction? (-3) 0 == some 1
#guard (Crossing.reach.fraction? 0 3).isNone
#guard (Crossing.exceed.fraction? (-3) 0).isNone
#guard Crossing.exceed.fraction? 0 3 == some 0
#guard (Crossing.reach.fraction? 3 (-3)).isNone

end ModelingExamples.CheckpointCrossings
```

Supply the collision time as a fraction of the step. A crash halfway through leaves only gate A. {name Gamelib.Crossing.sweep_cutoff}`sweep_cutoff` proves that applying the cutoff gives the same list as filtering the full sweep to events strictly before the collision.

If one step ends on a gate and the next continues forward, `reach` counts the arrival and `exceed` counts the departure. Both ignore backward travel. For nondecreasing signed distances, {name Gamelib.Crossing.fraction?_split}`fraction?_split` proves that splitting a step preserves the number of crossings. A hit falls in exactly one of the two parts.

## Limit a checkpoint to one lane
%%%
tag := "modeling-finite-gates"
%%%

Two lanes share the checkpoint line at `x = 3`. Track the car as a point moving in a straight line. At `y = 1` it crosses the lower gate and misses the upper one. At `y = 2` it hits their shared endpoint, so both gates count.

Import `Gamelib.Space.Crossing.Gate`.

```lean
namespace ModelingExamples.FiniteGates
open Gamelib

def lower : Crossing.Gate String := ⟨"lower", (3, 2), (3, 0), 0⟩
def upper : Crossing.Gate String := ⟨"upper", (3, 4), (3, 2), 0⟩

#guard (upper.trigger? .reach (0, 1) (12, 1)).isNone
#guard Crossing.reach.sweepGates (0, 1) (12, 1) [lower, upper] == [⟨1/4, "lower"⟩]
#guard Crossing.reach.sweepGates (0, 2) (12, 2) [lower, upper] ==
  [⟨1/4, "lower"⟩, ⟨1/4, "upper"⟩]
#guard (Crossing.reach.sweepGates (12, 1) (0, 1) [lower, upper]).isEmpty

end ModelingExamples.FiniteGates
```

Orient each gate from `a` to `b`. Forward travel crosses from its right side to its left. Both gates point down here, so increasing `x` counts. If only one lane may score at a shared endpoint, choose which event to keep before awarding points.

## Time checkpoints between uneven samples
%%%
tag := "modeling-checkpoint-path"
%%%

Record the car at times 10, 12 and 17. Assume linear motion between consecutive samples. The car reaches gate A at the shared sample and gate B, the finish line, halfway through the five-second leg. Use absolute times for both the results and the collision cutoff. The car finishes at `12 + 5/2 = 29/2` seconds.

Import `Gamelib.Space.Crossing.Path`, `Gamelib.Time.TickGrid`, `Gamelib.Time.TimeTrial.Step`.

```lean
namespace ModelingExamples.CheckpointPath
open Gamelib

def start : Crossing.Sample := ⟨10, (0, 1)⟩
def rest : List Crossing.Sample := [⟨12, (3, 1)⟩, ⟨17, (9, 1)⟩]
def gates : List (Crossing.Gate (TimeTrial.Mark String)) :=
  [⟨.gate "A", (3, 2), (3, 0), 0⟩, ⟨.finish, (6, 2), (6, 0), 0⟩]
def hits : Timeline Rat (TimeTrial.Mark String) := [⟨12, .gate "A"⟩, ⟨29/2, .finish⟩]

#guard Crossing.reach.sweepPath start rest gates == some hits
#guard Crossing.exceed.sweepPath start rest gates == some hits
#guard Crossing.reach.sweepPath start rest gates (some (29/2)) == some [⟨12, .gate "A"⟩]
#guard (Crossing.reach.sweepPath start (rest ++ [⟨16, (10, 1)⟩]) gates (some (29/2))).isNone

end ModelingExamples.CheckpointPath
```

Both modes count gate A once. `reach` assigns it to the first leg and `exceed` to the second. A crash at gate B excludes that hit. Sample times must still increase throughout the path. Appending a sample at 16 after 17 invalidates the whole recording, even though both times follow the crash.

Set the {ref "modeling-tick-grid"}[tick grid] origin to the start time. At two ticks per second, the seven-second recording spans 14 ticks. Gate A falls on tick 4 and the finish on tick 9. At one tick per second, the finish falls between ticks and `frame?` rejects the recording.

Continue in the same file.

```lean
namespace ModelingExamples.CheckpointPath
open Gamelib

def race : TimeTrial String := { gates := ["A"] }
def clock : TickGrid := { origin := start.atTime, rate := 2 }
def result : Option (TimeTrial.State String) := do
  let events ← Crossing.reach.sweepPath start rest gates
  let (duration, marks) ← clock.frame? 17 events
  race.start.advance duration marks

#guard clock.frame? 17 hits == some (14, [⟨4, .gate "A"⟩, ⟨9, .finish⟩])
#guard (({ origin := start.atTime, rate := 1 } : TickGrid).frame? 17 hits).isNone
#guard result.map (·.lapTimes) == some [9]

end ModelingExamples.CheckpointPath
```

## Stop the race clock at the finish line
%%%
tag := "modeling-time-trial-step"
%%%

Use the same positions as in {ref "modeling-checkpoint-crossings"}[the checkpoint example]. The frame lasts 12 ticks. This clock rounds each crossing down to a whole tick from the start of the frame. The car finishes at tick 9, so the last three ticks and the next empty frame add nothing to the lap.

Import `Gamelib.Time.TimeTrial.Step`.

```lean
namespace ModelingExamples.TrialStep
open Gamelib

def race : TimeTrial String := { gates := ["A", "B"] }
def marks : List (Crossing.Trigger (TimeTrial.Mark String)) :=
  [⟨.finish, -9, 3, 0⟩, ⟨.gate "A", -3, 9, 0⟩, ⟨.gate "B", -6, 6, 0⟩]
def toTick (fraction : Rat) := (12 * fraction).floor.toNat

def finished := race.start.sweep 12 toTick .reach marks
#guard finished.map (·.lapTimes) == some [9]
#guard (finished.bind (·.advance 4 [])) == finished

def interrupted := race.start.sweep 12 toTick .reach marks (some (1/2))
#guard interrupted.map (·.next) == some (some (.gate "B"))
#guard (interrupted.bind (·.advance 4 [])).map (·.elapsed) == some 16
#guard (race.start.advance 12 [⟨6, .gate "B"⟩, ⟨3, .gate "A"⟩]).isNone
#guard (race.start.advance 12 [⟨13, .gate "A"⟩]).isNone

end ModelingExamples.TrialStep
```

The collision cutoff filters crossings. The clock still charges all 12 active ticks when the car misses gate B, then four more in the empty frame. Supply the active duration separately if a crash pauses the clock. `advance` rejects decreasing offsets and offsets past the frame duration. It processes ties in list order.

## Wait for a timed door
%%%
tag := "modeling-wait-for-a-timed-door"
%%%

The middle tile closes on turn 0 of a three-turn cycle. Starting on turn 0, the actor can wait once, enter the doorway on turn 1 and leave on turn 2.

Import `Gamelib.Space.PhasePlan`.

```lean
namespace ModelingExamples.WaitForATimedDoor
open Gamelib

def doors := PhasePlan.periodic fun phase : Fin 3 =>
  ⟨⟨0,0,3,1⟩, if phase == 0 then [⟨1,0,1,1⟩] else []⟩

#guard doors.route (1,1) (0,0,0) (2,0) [.east 1,.wait] 3 ==
  .found [.wait,.east 1,.east 1]
#guard doors.route (1,1) (0,0,0) (2,0) [.east 1] 3 == .unreachable
#guard doors.follow (1,1) (2,0,0) [.east 1] == none
#guard doors.follow (1,1) (2,1,0) [.east 1] == some (0,2,0)
end ModelingExamples.WaitForATimedDoor
```

The starting state contains the phase, x and y. Each move takes one turn. Include `GridMove.wait` (an alias for `.east 0`) to let the actor stay put for a turn. The actor must clear the whole move under the current layout and fit at the destination under the next layout. On turn 2 the actor can leave the doorway before it closes. Entering it on that turn fails. Walls switch between turns without traveling through intervening space.

Use `PhasePlan.route` to find a shortest path to the target in any phase. The search distinguishes visits to the same tile in different phases. `route_sound` uses the same {ref "planning-find-a-reachable-goal"}[result guarantees] as `System.findRoute`. With `periodic`, `periodic_arrival` proves the final phase equals the starting phase plus the path length modulo the period.

For a pressure plate, supply a custom `PhasePlan.update` that records whether the actor stepped on the plate. It receives the prior phase, departure point, move and arrival point. Use `turn_on_path` to recover the clearance checks and phase change for any step of a successful path.

## Route past moving obstacles
%%%
tag := "modeling-route-past-moving-obstacles"
%%%

A cart and the player exchange positions in a single turn. Both endpoints are free when the player occupies them. The two actors overlap between one quarter and three quarters of the turn.

Import `Gamelib.Space.Traffic`.

```lean
namespace ModelingExamples.RoutePastMovingObstacles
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
end ModelingExamples.RoutePastMovingObstacles
```

List moving obstacles separately from the walls in `plan.layout`. Each obstacle keeps its dimensions and travels in a straight line between its two phase anchors at constant speed. The player follows the same timing, even when a move covers multiple cells. Waiting can cause a collision. Touching edges alone is safe.

Pass two states to `conflicts` to inspect a proposed translation. It reports obstacle IDs and time bounds in list order. It checks moving obstacles only. Use `advance` to check the underlying phase update and walls too. `route_sound` gives the shortest-path guarantees for `route`. For any step in a successful replay, `turn_on_path` proves that the phase plan accepts the move and no listed obstacle overlaps the player at any rational time strictly inside the turn.

## Check a moving body
%%%
tag := "modeling-check-a-moving-body"
%%%

`Motion.Frame` uses integer positions and quarter turns. `Body.sweep` returns rational bounds for positive-area overlap during a linear step from time 0 to 1. The boxes keep their axis alignment. Touching alone gives no hit. For rational times strictly between 0 and 1, `Body.sweep_interior` proves that a time falls strictly inside the returned interval exactly when the boxes overlap. `Body.sweep_iff` proves that the check returns an interval exactly when such a time exists.

Build a `SpatialIndex` with a positive cell width. A query returns each overlapping identifier once. Use `region` to explore translations against static obstacles. It rejects empty or obstructed starting boxes and checks the full path of each move. Supply boundary obstacles to enclose a map.

## Resolve contact and bound damping
%%%
tag := "modeling-resolve-contact-and-bound-damping"
%%%

Import `Gamelib.Physics.Capsule`, `Gamelib.Physics.Contact`, `Gamelib.Physics.Drag.Auto`.

```lean
namespace ModelingExamples.ResolveContactAndBoundDamping
open Gamelib.Motion

def player : Body := ⟨⟨2,2⟩,(0,0)⟩
def wall : Body := ⟨⟨2,2⟩,(3,0)⟩
#guard (player.separate wall 1).center == (-2,0)

def mover : Capsule := ⟨⟨0,0,0⟩,⟨0,4,0⟩,1⟩
def obstacle : Capsule := ⟨⟨5,2,-2⟩,⟨5,2,2⟩,1⟩
private def checkResult1 : Bool :=
  (mover.sweep ⟨10,0,0⟩ obstacle ⟨0,0,0⟩ 12).any fun (lo,hi) =>
    lo ≤ 3/10 && 3/10 ≤ hi && hi-lo ≤ 1/4096
#guard checkResult1
#guard (damp 10 1 1 (1/1000000) 10).isSome
#guard dampAuto (-44) 1 1 (3/44) == some (1, -19)
#guard (dampAuto 1 1 1 (1/10^12)).map Prod.fst == some 13
end ModelingExamples.ResolveContactAndBoundDamping
```

For positive-area 2D box overlap, `contact` gives the minimum axial displacement of the first box away from the second. Equal depths favor x. Equal centers on the chosen axis favor the positive direction. `Body.separated` proves separation for any nonnegative margin against that box. Check other obstacles again after moving.

Capsules use integer endpoints and radii in one fixed-point unit. Endpoints may coincide to form a sphere. Both capsules translate at constant velocities with fixed orientations. Supply each displacement over the full step. The sweep minimizes squared centerline distance over both segments and the time interval using rational arithmetic. It includes tangency. An initial contact returns `(0,0)`. Bisection brackets the first contact within 2 to the power of minus the requested bit count, as a fraction of the step.

Use `enters` to exclude grazing. At existing contact it checks inward motion. The static `normal` points from the second centerline toward the first without normalization. Coincident closest points give no direction.

For drag, use reciprocal time units for the rate and matching units for elapsed time. `dragBounds x n` bounds the multiplier for nonnegative exposure `x = rate × elapsed`. It splits the exposure into equal parts of at most one, sums the positive exponential series through order `n`, bounds the remaining terms by a geometric series and raises each reciprocal to the number of pieces. `damp` uses the midpoint and rejects negative parameters other than velocity or a bracket wider than twice the multiplier tolerance. Large exposures can produce large rational denominators.

Use {name Gamelib.Motion.dampAuto}`dampAuto` to find the first order that passes. It tries orders from zero and returns the order and velocity together. At unit exposure and tolerance `3/44`, order zero fails and order one maps velocity `-44` to `-19`. A positive tolerance suffices for every nonnegative rate and duration. With zero tolerance, automatic selection requires zero rate or zero duration. At positive exposure, {name Gamelib.Motion.damp_zero_tolerance}`damp_zero_tolerance` proves that every finite order fails this check.

{name Gamelib.Motion.dragBounds_refines}`dragBounds_refines` proves that each higher order stays inside the previous interval. Once an order passes, {name Gamelib.Motion.damp_refines}`damp_refines` guarantees that all higher orders pass, though their midpoints may differ. For `k` equal pieces and order `n`, {name Gamelib.Motion.dragBounds_width}`dragBounds_width` bounds the interval width by `2k / (n + 1)`. The search stops at the first success, so the example with tolerance `1/10^12` checks only orders zero through thirteen.

{name Gamelib.Motion.dragBounds_spec}`dragBounds_spec` proves that every returned pair satisfies `0 < lo ≤ hi ≤ 1`. By {name Gamelib.Motion.damp_contraction}`damp_contraction`, every accepted step multiplies the velocity by a positive factor at most one. This preserves direction and never increases speed.

With nonzero rate and duration, `Motion.damp_iff` gives the exact acceptance test for a computed interval. {name Gamelib.Motion.damp_error_bound}`damp_error_bound` proves that for any multiplier in that interval the velocity error is at most the magnitude of the input velocity times the tolerance. The optional mathlib project in `proofs/` establishes interval membership for the real exponential. Import `GamelibProofs.Drag` there to use `Gamelib.Motion.dragBounds_real`, `Gamelib.Motion.damp_error_real` and `Gamelib.Motion.dampAuto_error_real`. For the example above, the absolute difference between `-19` and `-44 × exp(-1)` is at most `44 × (3/44) = 3`.

# Sessions and interaction
%%%
tag := "modeling-sessions-and-interaction"
%%%

## Collect rematch votes
%%%
tag := "modeling-rematch"
%%%

Keep one vote per player while the results screen is open. A repeated vote from Blue cannot stand in for Red.
In this example the roster stays fixed. A temporary disconnect blocks the next round but leaves the player's vote in place.

Import `Gamelib.Simulation.ReadyCheck`.

```lean
namespace ModelingExamples.Rematch
open Gamelib

def lobby : ReadyCheck String := {players := ["Red", "Blue"], round := 3}
def blue := lobby.submit "Blue" ⟨"Blue", 3, true⟩
def both := blue.bind fun c => c.submit "Red" ⟨"Red", 3, true⟩
def nextRound := both.bind fun c => c.advance (fun _ => true)

#guard (blue.bind fun c => c.submit "Blue" ⟨"Blue", 3, true⟩) == blue
#guard (blue.map fun c => c.missing (fun _ => true)) == some ["Red"]
#guard (both.bind fun c => c.advance (· != "Red")) == none
#guard nextRound == some {lobby with round := 4}
#guard (nextRound.bind fun c => c.submit "Blue" ⟨"Blue", 3, true⟩) == none
end ModelingExamples.Rematch
```

Pass the authenticated identity separately to {name Gamelib.ReadyCheck.submit}`submit`. Send `false` to withdraw a vote.
{name Gamelib.ReadyCheck.advance}`advance` requires a nonempty roster with distinct players. It clears all votes on success.
The caller controls when voting opens and closes. Within a round, the last accepted choice for each player wins.

## Reject a late rematch vote after a withdrawal
%%%
tag := "modeling-rematch-serials"
%%%

Blue votes yes, then withdraws. A delayed copy of the first vote arrives after Red votes yes.
Give each player a separate sequence of serial numbers so the old message cannot start a rematch.

Import `Gamelib.Simulation.ReadyCheck.Delivery`.

```lean
namespace ModelingExamples.RematchSerials
open Gamelib

def start : ReadyCheck.Sequenced String :=
  { lobby := { players := ["Red","Blue"], round := 3 } }

def waiting := do
  let yes ← start.submit "Blue" 0 ⟨"Blue",3,true⟩
  let withdrawn ← yes.submit "Blue" 1 ⟨"Blue",3,false⟩
  withdrawn.submit "Red" 0 ⟨"Red",3,true⟩

#guard waiting.any fun s =>
  (s.submit "Blue" 0 ⟨"Blue",3,true⟩).isNone &&
  (s.submit "Blue" 1 ⟨"Blue",3,true⟩).isNone &&
  s.lobby.missing (fun _ => true) == ["Blue"]

def rematch := do
  let s ← waiting
  let both ← s.submit "Blue" 2 ⟨"Blue",3,true⟩
  both.advance (fun _ => true)

#guard rematch.any fun s =>
  (s.submit "Blue" 3 ⟨"Blue",3,true⟩).isNone &&
  (s.submit "Blue" 0 ⟨"Blue",4,true⟩).isSome
end ModelingExamples.RematchSerials
```

{name Gamelib.ReadyCheck.Sequenced.submit}`submit` accepts a vote only if its serial exceeds that player's last accepted serial in this round.
On rejection, keep the previous state.
{name Gamelib.ReadyCheck.Sequenced.advance}`advance` clears the serials for round 4. Blue can start again at zero, and a round 3 vote still fails even with serial 3.

Use {name Gamelib.ReadyCheck.Sequenced.deliver}`deliver` to process a batch in arrival order.
Here Blue's old vote arrives before Red's first vote. The receiver ignores the stale packet and accepts Red's vote.

Continue in the same file.

```lean
namespace ModelingExamples.RematchSerials
open Gamelib

def withdrawn := start.deliver [⟨"Blue",0,"Blue",3,true⟩, ⟨"Blue",1,"Blue",3,false⟩]
def received := withdrawn.deliver
  [⟨"Blue",0,"Blue",3,true⟩, ⟨"Red",0,"Red",3,true⟩,
   ⟨"Blue",9,"Blue",2,true⟩, ⟨"Red",8,"Blue",3,true⟩]

#guard received.latest "Blue" == some 1
#guard received.lobby.ready == ["Red"]
#guard (received.advance (fun _ => true)).isNone

def tied := received.deliver [⟨"Blue",2,"Blue",3,true⟩, ⟨"Blue",2,"Blue",3,false⟩]
#guard tied.latest "Blue" == some 2
#guard (tied.advance (fun _ => true)).isSome
end ModelingExamples.RematchSerials
```

By {name Gamelib.ReadyCheck.Sequenced.deliver_preserves}`deliver_preserves`, Blue's withdrawal stands if every packet from Blue in round 3 has serial 1 or lower.
Both the authenticated identity and the claimed sender must be Blue. Serial 9 belongs to round 2, and Red sent serial 8.

{name Gamelib.ReadyCheck.Sequenced.deliver_winner}`deliver_winner` proves that the first packet with the highest eligible serial determines the player's final vote.
Here Blue votes yes and then no with serial 2. The first vote wins the tie, so `advance` can start the next round.

## Recover a session
%%%
tag := "modeling-recover-a-session"
%%%

Pass each authenticated identity alongside its submission. `Session.orders` checks the sender, turn, roster and permissions against the same starting state. The resolver receives one choice per player in roster order. `collectRound_iff` proves that rebuilding the submissions from those choices gives a permutation of the input. Every player appears once and every command belongs to the requested turn.

Import `Gamelib.Simulation.Session`.

```lean
namespace ModelingExamples.RecoverASession
open Gamelib

def matchSession : Session Nat (List Nat) Nat where
  players := [2,1]
  authorized := fun _ player choice => choice ≤ player
  resolve := fun history orders => some (history ++ orders.map Prod.snd)

def checkpoint : Snapshot (List Nat) := ⟨4,[]⟩
def packets : List (Nat × Submission Nat Nat) :=
  [(1,⟨1,4,1⟩),(2,⟨2,4,2⟩)]

#guard matchSession.advance checkpoint packets.reverse == some ⟨5,[2,1]⟩
private def checkResult1 : Bool :=
  match matchSession.replayChecked checkpoint [packets,packets] with
    | .error failure =>
      failure.before == ⟨5,[2,1]⟩ && failure.issue == .wrongTurn 1 4
    | .ok _ => false
#guard checkResult1
end ModelingExamples.RecoverASession
```

The first round succeeds. Reusing the same packets fails because turn 5 requires new submissions. `checkOrders` reports identity mismatches, invalid rosters, wrong turns, missing or duplicate participants, unexpected senders and unauthorized choices. `checkRound` also reports resolver rejection. When several packets fail at the same stage, the reported player can depend on arrival order.

`advance_perm` and `replay_perm` prove that reordering packets within a turn preserves acceptance and the resulting snapshot. Keep the turns themselves in order. Each accepted turn increments the turn number by one. `replayChecked_eq` connects the diagnostic replay to `replay`. On failure, `first_rejection` proves that the earlier rounds replay to the reported snapshot and the next round fails there.

For reconnection, supply a trusted checkpoint, the authoritative current snapshot and all intervening rounds. Recovery requires roster membership and exact replay agreement on both turn and state. `reconnect_suffix` lets you start at a verified intermediate checkpoint and replay only the remaining rounds. The caller handles transport, authentication and storage.

## Pause gameplay while a menu fade continues
%%%
tag := "modeling-pause-gameplay-while-a-menu-fade-continues"
%%%

Import `Gamelib.Time.Clock`.

```lean
namespace ModelingExamples.PauseGameplayWhileAMenuFadeContinues
open Gamelib

inductive Bus where
  | world | soundtrack | menu
  deriving DecidableEq

def live : Clocks Bus := fun _ => ⟨175,false⟩
def stopped := (live.setPaused (· != .menu) true).advance 50
def nextFrame := (stopped.setPaused (fun _ => true) false).advance 1
def fade : Ramp := { start := 1, finish := 0, duration := 50 }
#guard Ramp.fraction 50 25 == 1/2
#guard (stopped .menu).sample fade 200 == 1/2
#guard (stopped .menu).sample fade 175 == 0
#guard ((stopped .soundtrack).phase 100).val == 75
#guard (nextFrame .world).ticks == 176
end ModelingExamples.PauseGameplayWhileAMenuFadeContinues
```

Supply elapsed ticks per update. Paused cursors discard elapsed time. Resuming preserves the cursor position. Use the menu clock for the gain envelope if the sound cursor must stay frozen. The ramp duration and start tick use the sampling clock's units. The caller stores the previous game mode and applies playback commands.

## Give each press to one prompt
%%%
tag := "modeling-give-each-press-to-one-prompt"
%%%

Import `Gamelib.Interaction.Consumption`.

```lean
namespace ModelingExamples.GiveEachPressToOnePrompt
open Gamelib

def cue : Prompt Nat := { key := 1, start := 2, target := ⟨4,6,by decide⟩, stop := 8 }
def traceKeys : Timeline Nat (KeyChange Nat) := [⟨4,1,true⟩,⟨5,1,true⟩]
#guard (Prompt.judge [cue,cue] traceKeys 8).results == [(.hit,some 0),(.missed,none)]
end ModelingExamples.GiveEachPressToOnePrompt
```

Pass the full trace and the keys held before it started. Event IDs are zero-based positions in this trace. Presses follow timestamp order with source order breaking ties. A repeated down event needs an intervening release to count again.

Prompts claim presses in list order. Each takes the earliest unused press of its key between start and stop, including both endpoints. An early or late press consumes the attempt. The target includes both endpoints. A prompt without a press stays pending until its stop tick. The result lists unused fresh presses observed by the supplied tick. `Judgments.unique` proves that assigned IDs never repeat.

For long charts, list prompts by increasing start time when that matches the intended priority. `Prompt.judge` can then skip presses that fall before every remaining prompt. It stops searching at the current prompt’s deadline and tracks used IDs across overlapping windows. Out-of-order starts still work. They can require another scan of earlier presses. Keep the original event order to preserve IDs and break ties.

Use `KeyChange.quiet` for a rest. A key held on entry fails the rest even if the first event at the boundary releases it. Check the complete interval before awarding a rest.

## Judge inputs in beats
%%%
tag := "modeling-judge-inputs-in-beats"
%%%

At 137 BPM, beat 4 falls between milliseconds 1751 and 1752. A quarter beat of tolerance on either side accepts milliseconds 1643 through 1861. The observation span runs from beat 3 through beat 5, so a press at 1642 consumes the attempt as an early input.

Import `Gamelib.Interaction.Rhythm.Cues`.

```lean
namespace ModelingExamples.JudgeInputsInBeats
open Gamelib

def song : Tempo := { bpm := 137, ticksPerMinute := 60000 }
def cue := song.prompt? "tap" (Tempo.around 4 1) (Tempo.around 4 (1/4))
def inputs : Timeline Nat (KeyChange String) :=
  [⟨1642,"tap",true⟩,⟨1643,"tap",false⟩,⟨1752,"tap",true⟩]

#guard cue.map (fun p => (p.target.first,p.target.last)) == some (1643,1861)
#guard (Prompt.judge cue.toList inputs 2200).results == [(.early,some 0)]
#guard song.due 137 == 60000
end ModelingExamples.JudgeInputsInBeats
```

`Tempo` uses a constant BPM and zero-based beats. Set `origin` to the signed tick position of beat zero. For a 48 kHz sample clock use 2,880,000 ticks per minute. `Tempo.ofBpm?` rejects nonpositive tempos and zero resolution. `timeAt` returns the exact rational tick position. `due` rounds up once at the requested beat and clips negative results to zero.

`window?` converts a closed beat span to the nonnegative ticks inside it. Use the result with `KeyChange.quiet` for a rest. A span between samples or entirely before tick zero yields `none`. `prompt?` also rejects targets that extend outside the observation span. Check for `none` when loading a chart so an invalid cue cannot silently disappear. `prompt_iff` proves these acceptance conditions and `prompt_spec` relates both tick ranges to the original beat spans.

## Change tempo inside a judgment window
%%%
tag := "modeling-change-tempo-inside-a-judgment-window"
%%%

The song slows from 120 to 60 BPM at beat 4. The quarter beat before the change lasts 125 ms. The quarter beat after it lasts 250 ms. A symmetric tolerance in beats therefore gives an asymmetric window in milliseconds.

Import `Gamelib.Interaction.Rhythm.Cues`.

```lean
namespace ModelingExamples.ChangeTempoInsideAJudgmentWindow
open Gamelib

def intro : Tempo := { bpm := 120, ticksPerMinute := 60000 }
def chart := (intro.toMap.change 4 60).change 6 240
def tap := chart.prompt? "tap" (Tempo.around 4 1) (Tempo.around 4 (1/4))

#guard chart.timeAt 4 == 2000
#guard tap.map (fun p => (p.target.first,p.target.last)) == some (1875,2250)
#guard chart.beatAt 4250 == 7
def changes : Timeline Rat Rat := [⟨6,240⟩,⟨4,135⟩,⟨4,60⟩]
#guard (intro.toMap.schedule changes).toOption.map (·.due 7) == some 4250
private def checkResult1 : Bool :=
  match intro.toMap.schedule [⟨4,0⟩,⟨4,60⟩] with
    | .error bad => bad == [⟨4,0⟩]
    | .ok _ => false
#guard checkResult1
end ModelingExamples.ChangeTempoInsideAJudgmentWindow
```

`TempoMap.change` keeps the exact time of the supplied beat and replaces the tempo from there onward. Apply changes in beat order to keep earlier segments. Fractional beats and BPMs work even when a change falls between ticks. `timeAt` and `beatAtTime` are exact inverses. Use `due` when you need a whole tick for playback. `TempoMap.le_floor_timeAt_iff` relates a tick at or before the rounded-down time of a beat to its position on the beat map.

Pass beat/BPM pairs to `schedule` in any order. The last row at beat 4 sets the tempo to 60 BPM, so the two beats from 4 to 6 take 2000 ticks. The change at beat 6 sets the next beat’s duration to 250 ticks. `schedule_before` preserves the original timing through the first change. `schedule_segment` gives the exact time from a change through the next one, including both endpoints. `schedule_clock` preserves the number of ticks per minute.

`schedule_ok` requires every BPM to be positive. A later valid row at the same beat cannot hide an invalid one. `schedule_error_iff` proves that the error contains all invalid rows in input order, including duplicates.

For long charts, call `schedule` once and reuse its result. Compiled code sorts the changes and builds a balanced tree. Building the tree takes extra work up front. Both `timeAt` and `beatAtTime` follow one branch per level, making `O(log(n + 1))` comparisons for `n` new changes. This bound excludes the cost of rational arithmetic and any lookup in the original map. Applying `change` repeatedly by hand can leave a linear chain of lookups.

## Schedule bars and subdivisions across tempo changes
%%%
tag := "modeling-schedule-bars-and-subdivisions-across-tempo-changes"
%%%

Use `BeatGrid` to start a layer on the next bar or emit a click for each subdivision in an audio buffer. Set `first` and `step` in beats. Here each bar has four beats. The tempo drops to 60 BPM at beat 4 and rises to 240 BPM at beat 6.

Import `Gamelib.Interaction.Rhythm.Tempo`.

```lean
namespace ModelingExamples.ScheduleBarsAndSubdivisionsAcrossTempoChanges
open Gamelib

def intro : Tempo := { bpm := 120, ticksPerMinute := 60000 }
def song := (intro.toMap.change 4 60).change 6 240
def bars : BeatGrid := { step := 4 }
def triplets : BeatGrid := { step := 1/3 }

#guard bars.nextTick song 2000 == 2000
#guard bars.nextTick song 2001 == 4500
#guard bars.waitTicks song 2000 == 0
#guard bars.waitTicks song 2001 == 2499
#guard (triplets.events song 2000 3001).map (fun e => (e.atTime,e.event)) ==
  [(2000,12),(2334,13),(2667,14),(3000,15)]
end ModelingExamples.ScheduleBarsAndSubdivisionsAcrossTempoChanges
```

Index `i` falls on beat `first + i * step`. Indices start at zero and `step` must be positive. Each position uses the tempo map’s exact beat time, rounded up once and clamped to tick zero. `firstIndex` finds the first position due at or after the requested tick. `nextTick_spec` proves that no earlier playback tick meets the request.

`events` includes the start tick and excludes the stop tick. Each event carries its grid index. Positions that round to the same tick keep their index order, including positions clamped to zero. `events_append` proves that splitting a buffer preserves the entire list. Empty and reversed ranges produce no events.

Use `count` to size a buffer or `indices` to get just the indices. Both compute the boundaries directly without scanning earlier beats. Only `indices` and `events` allocate a list of positions.

## Judge presses and rests in one chart
%%%
tag := "modeling-judge-presses-and-rests-in-one-chart"
%%%

A rest checks the key state across its entire span. In this example, releasing the key at tick 900 leaves it up before the rest starts at tick 1000.

Import `Gamelib.Interaction.Rhythm.Cues`.

```lean
namespace ModelingExamples.JudgePressesAndRestsInOneChart
open Gamelib

def music : Tempo := { bpm := 120, ticksPerMinute := 60000 }
def rows : List (BeatCue String) :=
  [.press "tap" (Tempo.around 1 (1/2)) (Tempo.around 1 (1/4)),
   .rest "tap" ⟨2,3,by decide⟩]
def inputs : Timeline Nat (KeyChange String) := [⟨500,"tap",true⟩,⟨900,"tap",false⟩]

private def checkResult1 : Bool :=
  match BeatCue.compile music.toMap rows with
    | .error _ => false
    | .ok cs =>
      (InputCue.judge cs inputs 1499).results == [(.hit,some 0),(.pending,none)] &&
      (InputCue.judge cs inputs 1500).results == [(.hit,some 0),(.hit,none)]
#guard checkResult1
end ModelingExamples.JudgePressesAndRestsInOneChart
```

`BeatCue.compile` returns every invalid row index in input order, starting at zero. A valid chart produces one cue per row. You can also construct `InputCue.press` and `InputCue.rest` directly in ticks.

Pass the full trace, current tick and any initially held keys to `InputCue.judge`. If you already have observed presses, `Prompt.judgePresses` assigns them in the supplied order. Give each press a unique ID and exclude future presses before calling it. A rest fails as soon as the key is held on entry or pressed during the observed part of the rest. It succeeds only after observing the final tick. Rests consume no presses. If two cues overlap, the same press can fail a rest and satisfy a press prompt. `press_ids` proves that adding rests preserves the sequence of assigned press IDs.

## Diagnose invalid beat rows
%%%
tag := "modeling-diagnose-invalid-beat-rows"
%%%

Use `BeatCue.diagnostics` to inspect all problems in one pass. At two ticks per beat, the clock samples beats 0 and 1/2. The target from 1/8 through 3/8 falls between those ticks and extends beyond both ends of the observation span.

Import `Gamelib.Interaction.Rhythm.Cues`.

```lean
namespace ModelingExamples.DiagnoseInvalidBeatRows
open Gamelib

def song : Tempo := { bpm := 60, ticksPerMinute := 120 }
def target := Tempo.around (1/4) (1/8)
def rows : List (BeatCue String) :=
  [.press "tap" (Tempo.around (1/4) 0) target,
   .rest "tap" (Tempo.around (1/2) 0),
   .rest "tap" target]

#guard BeatCue.diagnostics song.toMap rows ==
  [(0,[.hitStartsEarly,.hitEndsLate,.noHitTick]),(2,[.noRestTick])]
end ModelingExamples.DiagnoseInvalidBeatRows
```

Each invalid row appears once with its zero-based index. `BeatCue.issues` checks a single row. For presses, it checks the start and end against the observation span in beats, then checks whether any nonnegative tick falls inside the hit span. For rests, it checks the rest span for a tick. All endpoints are inclusive.

`compile_error_rows` proves that the indices match the compiler’s error list in order. `diagnostics_empty_iff` connects an empty report to successful compilation. `compile_row` proves that each compiled cue retains its source position. These checks concern individual rows. Use the {ref "modeling-find-a-playable-tap-schedule"}[tap planner] to test whether a sequence is playable.

## Find the first unplayable beat row
%%%
tag := "modeling-find-the-first-unplayable-beat-row"
%%%

The clock runs at 480 ticks per minute. At beat 1 the tempo doubles, so beats 1 and 2 land at ticks 4 and 6. A one-tick hold and two ticks of recovery require three ticks between presses on the same key. Moving the second press to beat 5/2 gives the player exactly enough time.

Import `Gamelib.Interaction.Rhythm.Playability`.

```lean
namespace ModelingExamples.FindTheFirstUnplayableBeatRow
open Gamelib

def intro : Tempo := { bpm := 120, ticksPerMinute := 480 }
def song := intro.toMap.change 1 240
def timing (_ : String) : InputCue.Timing := { hold := 1, recovery := 2 }
def tap (beat : Rat) : BeatCue String :=
  .press "tap" (Tempo.around beat 0) (Tempo.around beat 0)

private def checkResult1 : Bool :=
  match BeatCue.planHeld song timing [tap 1,tap 2] with
    | .error (.blocked i) => i == 1
    | _ => false
#guard checkResult1

def rows := [tap 1,tap (5/2)]
private def checkResult2 : Bool :=
  match BeatCue.planHeld song timing rows, BeatCue.compile song rows with
    | .ok taps, .ok cues =>
      taps == [⟨4,"tap"⟩,⟨7,"tap"⟩] &&
        (InputCue.review timing cues (InputCue.heldTrace timing taps)).passed
    | _, _ => false
#guard checkResult2
end ModelingExamples.FindTheFirstUnplayableBeatRow
```

`BeatCue.planHeld` validates the entire chart first. An `invalid` error carries {ref "modeling-diagnose-invalid-beat-rows"}[all row diagnostics], even when an earlier group of valid rows already conflicts. For valid charts, `blocked i` means the first `i` rows are playable and adding row `i` makes the prefix impossible. Indices start at zero and include rests. A later rest can rule out earlier taps, so several edits may resolve the same failure.

The result gives key-down ticks in chart order. `BeatCue.planHeld_spec` proves that replaying the generated trace passes every judgment and timing check with no unused presses. The model starts with all keys up and uses {ref "modeling-plan-hold-and-release-times"}[per-key timing]. It does not model which fingers the player can use.

`BeatCue.planHeld_toOption` proves that discarding diagnostics gives the same taps as compiling the chart and running the tick planner.

For charts already in ticks, use `InputCue.planHeldChecked`. It calls `planHeld` once on success. On failure it uses binary search to find the first infeasible prefix. `HeldFits.sublist` proves that removing rows preserves feasibility, and `planHeldChecked_spec` characterizes every prefix on failure.

## Isolate conflicting beat rows
%%%
tag := "modeling-isolate-conflicting-beat-rows"
%%%

Three presses on key 0 must fit between ticks 4 and 7 inclusive. With three ticks between presses, any two fit at ticks 4 and 7. The third makes the chart unplayable. The press on key 1 is independent.

Import `Gamelib.Interaction.Rhythm.Playability`.

```lean
namespace ModelingExamples.IsolateConflictingBeatRows
open Gamelib

def music : Tempo := { bpm := 120, ticksPerMinute := 480 }
def timing (_ : Nat) : InputCue.Timing := { hold := 1, recovery := 2 }
def target : Interval Rat := ⟨1,7/4,by grind⟩
def tap (k : Nat) : BeatCue Nat := .press k target target
def rows := [tap 0,tap 1,tap 0,tap 0]

#guard (BeatCue.heldConflict music.toMap timing rows).toOption == some (some [0,2,3])
#guard (BeatCue.heldConflict music.toMap timing [tap 0,tap 0]).toOption == some none
end ModelingExamples.IsolateConflictingBeatRows
```

`BeatCue.heldConflict` returns `.error` with {ref "modeling-diagnose-invalid-beat-rows"}[row diagnostics] for invalid input and `.ok none` for a playable chart. Otherwise it returns one conflicting subsequence in chart order. Each index refers to the original chart, so identical rows remain distinguishable. The last index is the {ref "modeling-find-the-first-unplayable-beat-row"}[first blocking row].

`BeatCue.heldConflict_spec` proves the reported rows cannot be played together and every proper subsequence can. Another conflict may contain fewer rows. Removing one row from this group can leave a different conflict in the full chart.

Use `InputCue.heldConflict?` for tick-based charts. The planner first locates the failing prefix, then tries removing each row in that prefix once. Each removal can require another planning call. Use `planHeldChecked` when only the blocking index matters.

## Find every single-row repair
%%%
tag := "modeling-find-every-single-row-repair"
%%%

Use `BeatCue.heldRepairs` to check which single deletions make the entire chart playable. In the example below, deleting either of the first two presses fixes their conflict. A third press at the same beat leaves a conflict after any single deletion.

Import `Gamelib.Interaction.Rhythm.Playability`.

```lean
namespace ModelingExamples.FindEverySingleRowRepair
open Gamelib

def music : Tempo := { bpm := 120, ticksPerMinute := 480 }
def timing (_ : Nat) : InputCue.Timing := { hold := 1, recovery := 2 }
def tap : BeatCue Nat := .press 0 (Tempo.around 1 0) (Tempo.around 1 0)
def repairs := BeatCue.heldRepairs music.toMap timing

#guard (repairs [tap]).toOption == some none
#guard (repairs [tap,tap]).toOption == some (some [0,1])
#guard (repairs [tap,tap,tap]).toOption == some (some [])
end ModelingExamples.FindEverySingleRowRepair
```

Invalid charts return `.error` with {ref "modeling-diagnose-invalid-beat-rows"}[row diagnostics]. For valid charts, `.ok none` means the chart already plays. Otherwise `.ok (some ids)` lists all zero-based row indices whose individual deletion allows a plan, in source order. An empty list means no single deletion works. The caller chooses whether to edit the chart.

Every successful deletion must remove a row from the {ref "modeling-isolate-conflicting-beat-rows"}[reported conflict]. The planner checks the full remaining chart once per candidate in that conflict. Use `InputCue.heldRepairs?` for tick-based charts. Both `heldRepairs_spec` theorems prove that the list contains exactly the successful deletions. For valid charts, `BeatCue.compile_eraseIdx` proves that deleting a row before compilation gives the same result as deleting it afterward.

## Repair a beat chart within budget
%%%
tag := "modeling-repair-a-beat-chart-within-budget"
%%%

A press on key 0 conflicts with two rests. Removing the press costs 3. Removing both rests costs 2. Row 1 is a required press on key 1.

Import `Gamelib.Interaction.Rhythm.Playability`.

```lean
namespace ModelingExamples.RepairABeatChartWithinBudget
open Gamelib

def music : Tempo := { bpm := 120, ticksPerMinute := 480 }
def timing (_ : Nat) : InputCue.Timing := { hold := 1, recovery := 2 }
def target := Tempo.around 1 0
def rows : List (BeatCue Nat) :=
  [.press 0 target target, .press 1 target target, .rest 0 target, .rest 0 target]
def editable (i : Nat) := i != 1
def cost (i : Nat) := if i == 0 then 3 else 1
def repair := BeatCue.repairHeld music.toMap timing editable cost

#guard (repair 1 rows).toOption == some none
#guard (repair 2 rows).toOption == some (some [2,3])
#guard (BeatCue.planHeld music.toMap timing (BeatCue.removeRows rows [2,3])).toOption.isSome
end ModelingExamples.RepairABeatChartWithinBudget
```

Use the original zero-based indices for both functions. Return `false` from `editable` to lock a row. Assign cost 1 to every row to minimize the number of deletions. On ties, the search keeps the earliest row where two choices differ.

`BeatCue.repairHeld` reports {ref "modeling-diagnose-invalid-beat-rows"}[invalid rows] before considering deletions. For valid charts, `.ok none` means no allowed deletion set works within the inclusive budget. An already playable chart returns `.ok (some [])`. Apply the returned indices together with `BeatCue.removeRows` to avoid shifting later indices.

`BeatCue.repairHeld_spec` proves that a successful result respects the locks and budget, admits a tap plan and minimizes total cost. The planner compiles a valid chart once. It first checks whether the original chart plays. If it fails, the planner tests the locked rows alone. A conflict there rules out every allowed repair.

During the search, keeping a row makes it mandatory for that branch. The planner skips the branch if the mandatory rows alone conflict or if its cost cannot beat the best repair so far. The worst case still takes exponentially many checks. Use {ref "modeling-find-every-single-row-repair"}[single-row repairs] when one deletion is the limit.

## Select a minimum-cost subsequence
%%%
tag := "modeling-select-a-minimum-cost-subsequence"
%%%

Use `SublistCost.cheapest?` with any Boolean check. Use `SublistCost.cheapestUpward?` when adding entries to a passing subsequence preserves acceptance. For example, a player needs at least two upgrades. The three available upgrades cost 4, 1 and 2.

Import `Gamelib.Core.SublistCost`.

```lean
namespace ModelingExamples.SelectAMinimumCostSubsequence
open Gamelib.SublistCost

def enough (xs : List Nat) := decide (2 ≤ xs.length)

theorem upward (xs ys : List Nat) (sub : xs.Sublist ys) (ok : enough xs) : enough ys :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true ok) sub.length_le)

#guard cheapestUpward? id [4,1,2] enough 3 upward == some [1,2]
#guard cheapestUpward? id [4,1,2] enough 2 upward == none
#guard cheapest? id [4,1,2] (fun xs => xs.length == 1) 3 == some [1]
end ModelingExamples.SelectAMinimumCostSubsequence
```

The last check requires exactly one upgrade. Adding a second upgrade breaks that rule, so the search must still consider subsequences when the full list fails.

`cheapest_spec` proves minimum total cost within the inclusive budget. `cheapestUpward_eq` proves that pruning returns the same result, including the choice on ties. Use `cheapestBetween?` for two checks when adding entries preserves the first and removing entries preserves the second. For example, {ref "text-choose-caption-bundles-across-screens"}[caption coverage] survives additions, and panel capacity survives removals. After skipping an entry, the search checks whether all remaining entries together with the chosen ones can still cover every screen. After taking an entry, it checks whether the chosen entries fit the panel. `cheapestBetween_eq` proves equality with `cheapest?` on the conjunction.

All three searches prefer skipping the earliest differing entry. An accepted empty list always wins, even if some entries cost zero.

## Prefer fewer upgrades at equal cost
%%%
tag := "modeling-cost-then-length"
%%%

A player needs two armor points. Each upgrade costs one coin per point. The heavy plate grants two points and the two light plates grant one each. Both choices cost two coins. To leave a slot free, prefer the heavy plate.

Import `Gamelib.Core.SublistCost`, `Gamelib.Core.SublistCost.Length`.

```lean
namespace ModelingExamples.Armor
open Gamelib.SublistCost

def plates := [2, 1, 1]
def protects (xs : List Nat) := decide (2 ≤ xs.sum)

def equip (coins : Nat) :=
  cheapest? (costThenLength id plates.length) plates protects
    (lengthBudget plates.length coins)

#guard cheapest? id plates protects 2 == some [1, 1]
#guard equip 2 == some [2]
#guard equip 1 == none
end ModelingExamples.Armor
```

Use the same catalog length for both arguments. For a catalog of size `n`, multiply the cost by `n + 1` and add the number of selected entries. Saving one coin outweighs any difference in length. With `lengthBudget`, even a selection of all `n` entries fits at the exact coin limit. If cost and length both tie, the search skips the earliest differing entry.

## Reuse a selection after a budget change
%%%
tag := "modeling-change-selection-budget"
%%%

A player must choose exactly two abilities. Each costs two points. All three pairs tie at four points, so the search skips Dash and selects Glide and Jump. Raising the budget leaves that choice intact.

Import `Gamelib.Core.SublistCost`.

```lean
namespace ModelingExamples.ChangeBudget
open Gamelib.SublistCost

def choose (budget : Nat) :=
  cheapest? (fun _ => 2) ["Dash","Glide","Jump"] (fun xs => xs.length == 2) budget

theorem atFour : choose 4 = some ["Glide","Jump"] := by decide

theorem atAnyBudget (budget : Nat) :
    choose budget = if 4 ≤ budget then some ["Glide","Jump"] else none := by
  unfold choose at *
  simpa using cheapest_change_budget (fun _ => 2) atFour budget

#guard choose 3 == none
#guard choose 100 == some ["Glide","Jump"]

example (catalog : List String) (price : String → Nat) (budget : Nat)
    (allowed : List String → Bool) :
    cheapest? price (catalog.filter fun x => decide (price x ≤ budget)) allowed budget =
      cheapest? price catalog allowed budget := by
  apply cheapest_filter
  intro x _ removed affordable
  simp [affordable] at removed

end ModelingExamples.ChangeBudget
```

`cheapest_skip` proves the tie rule. If the tail can supply an accepted selection at the winning price, skipping the first entry gives the same result. With a successful search in hand, `cheapest_change_budget` proves the answer for any new budget. Compare the selected price with the new budget to reuse the answer. A failed search alone gives no answer for a larger budget.

Before searching, you can discard abilities that cost more than the entire budget. {name Gamelib.SublistCost.cheapest_filter}`cheapest_filter` proves that filtering preserves the exact selection. To drop an affordable entry too, prove that removing it from any accepted list leaves an accepted list. A zero price alone gives no such guarantee.

For {ref "modeling-budget-deletion"}[row deletions], `Assignment.repairByDeletion_change_budget` gives the same guarantee for the exact indices. Keep the input, solver, editable rows and costs fixed.

The compiled searches keep the running cost and skip further price checks once a branch reaches zero. On long lists they store pending choices on the heap. For 100,000 individually unaffordable items, only the empty selection reaches the acceptance test. If every subset fits the budget and none passes your test, the search can still visit all subsets.

## Find a playable tap schedule
%%%
tag := "modeling-find-a-playable-tap-schedule"
%%%

Use `InputCue.plan` after compiling a beat chart or when working directly in ticks. In this chart, the first prompt observes ticks 1 through 6. A tap at tick 3 for the second prompt would count as an early press on the first. The planner delays the second tap until tick 5, where both targets accept it.

Import `Gamelib.Interaction.TapPlan.Instant`.

```lean
namespace ModelingExamples.FindAPlayableTapSchedule
open Gamelib

def chart : List (InputCue Nat) :=
  [.press { key := 0, start := 1, target := ⟨5,6,by decide⟩, stop := 6 },
   .press { key := 0, start := 2, target := ⟨3,5,by decide⟩, stop := 5 }]

private def checkResult1 : Bool :=
  match InputCue.plan chart with
    | .error _ => false
    | .ok taps =>
      let inputs := InputCue.tapTrace taps
      taps == [⟨5,0⟩,⟨5,0⟩] &&
        (InputCue.judge chart inputs 6).results == [(.hit,some 0),(.hit,some 2)]
#guard checkResult1

private def checkResult2 : Bool :=
  match InputCue.plan (chart ++ [.rest 0 ⟨5,5,by decide⟩]) with
    | .error row => row == 1
    | .ok _ => false
#guard checkResult2
end ModelingExamples.FindAPlayableTapSchedule
```

The planner reserves every rest on its key, including both endpoints. It then chooses the earliest available target tick for each press in chart order. It excludes the interval from the observation start up to that tap from later choices on the same key. Choosing a later tick would only extend the exclusion. Adding the rest above pushes the first tap to tick 6 and leaves the second prompt without a legal tick.

When each target starts at or after every earlier observation start on its key, compiled `plan` indexes rests once per key and tracks the last tap on each key. Otherwise it retains the individual exclusions. Lean proves that both execution paths preserve the chosen taps and the exact failure row.

The result contains one tap per press in chart order. `tapTrace` emits a down and release at the same tick for each tap. The model starts with all keys up and allows multiple taps per tick. Use {ref "modeling-plan-hold-and-release-times"}[per-key timing] to model hold and recovery requirements.

`plan_spec` proves the result satisfies `InputCue.Fits`, which checks target membership, priority and rest exclusions. On failure the result identifies the zero-based row where the search ran out of ticks, counting rest rows too. `plan_iff` proves that a plan exists exactly when these constraints have a solution. Use `InputCue.judge` to replay the generated trace as shown above.

## Prove a tap replay hits every row
%%%
tag := "modeling-prove-a-tap-replay-hits-every-row"
%%%

`InputCue.replayEnd` takes the latest target end or rest end, including both endpoints. A prompt can keep observing late inputs after that tick. For a fitting schedule, each prompt has already consumed its tap by then.

Import `Gamelib.Interaction.TapReplay`, `Gamelib.Interaction.TapPlan.Instant`.

```lean
namespace ModelingExamples.ProveATapReplayHitsEveryRow
open Gamelib Gamelib.InputCue

example {K : Type} [DecidableEq K] {rows : List (InputCue K)}
    {taps : Timeline Nat K} (ok : plan rows = .ok taps) :
    let result := judge rows (tapTrace taps) (replayEnd rows)
    (∀ r ∈ result.results, r.1 = .hit) ∧ result.unused = [] :=
  (plan_fits ok).replay (Nat.le_refl _)
end ModelingExamples.ProveATapReplayHitsEveryRow
```

For a spaced plan, import `Gamelib.Interaction.TapPlan.Spaced` and use `planSpaced_fits ok` in the same proof. `Fits.replay` applies at any tick at or after `replayEnd`. It assumes every key starts up and each tap releases immediately. The theorem covers simultaneous taps and prompts listed out of time order. For `heldTrace`, use the {ref "modeling-prove-a-held-replay-hits-every-row"}[held replay proof].

`Timed.sort_flatMap` proves that expanding each event into a batch at its own tick preserves stable sort order. In `tapTrace`, this keeps each down event next to its release. `rest_tapTrace_iff` characterizes a rest hit even before the rest of the chart ends.

## Require a gap between taps
%%%
tag := "modeling-require-a-gap-between-taps"
%%%

Set a minimum start-to-start distance in ticks for each key. Here the second row needs a tap at tick 4. The first row starts observing at tick 5, so it cannot claim that tap. A three-tick gap moves its earliest possible tap from tick 5 to tick 7.

Import `Gamelib.Interaction.TapPlan.Spaced`.

```lean
namespace ModelingExamples.RequireAGapBetweenTaps
open Gamelib

def rows : List (InputCue Nat) :=
  [.press { key := 0, start := 5, target := ⟨5,9,by decide⟩, stop := 9 },
   .press { key := 0, start := 1, target := ⟨4,4,by decide⟩, stop := 4 }]

def gap (key : Nat) := if key == 0 then 3 else 1
#guard InputCue.planSpaced gap rows == some [⟨7,0⟩,⟨4,0⟩]
#guard InputCue.greatestGap rows 20 == some 5
end ModelingExamples.RequireAGapBetweenTaps
```

`planSpaced` returns taps in chart order. A gap of zero allows simultaneous taps. A gap of one requires distinct ticks on the same key. Different keys can still fire together. Use `planHeld` when the release time also matters.

`planSpaced_iff` proves that the search succeeds exactly when a schedule satisfies both `Fits` and `Spaced`. For each key, the planner checks whether every target begins at or after the observation starts of all preceding prompts on that key. If so, it indexes the rests once and visits the chart in order, tracking the next allowed tick per key. Rows on different keys can appear in any order. This also applies to `planHeld`.

If a later target can precede an earlier observation on the same key, the planner solves each key independently and merges the taps in chart order. A conflict on one key never forces a retry on another. All rests on a key apply, including those listed after the affected prompts.

For each key that needs a search, the planner tries a finite set of candidate ticks. It starts from tick zero, target starts and the first tick after each blocked interval. From each of these positions it adds whole multiples of the key’s gap, up to the number of remaining rows. For example, if a rest forces one tap to tick 9 and the gap is 10, the planner also considers ticks 19 and 29 for later taps.

Chart size bounds the number of candidates, even for intervals spanning trillions of ticks. The search can still backtrack over many combinations when several prompts compete for the same key.

`greatestGap rows cap` searches for the largest uniform gap through the inclusive cap. It returns `none` when the chart fails even at zero. If every key appears only once in a feasible chart, it returns the cap. `greatestGap_spec` proves feasibility and maximality within that bound.

## Find the first row that blocks a spaced tap plan
%%%
tag := "modeling-first-spaced-conflict"
%%%

The first tap must land at tick 1. A two-tick gap leaves ticks 3 and 4 for the second tap. The third row requires silence at both ticks, so the planner reports row 2 even though another press follows it.

Import `Gamelib.Interaction.TapPlan.Spaced`.

```lean
namespace ModelingExamples.FirstSpacedConflict
open Gamelib Gamelib.InputCue

def first : InputCue Nat :=
  .press { key := 0, start := 0, target := ⟨1,1,by decide⟩, stop := 1 }
def second : InputCue Nat :=
  .press { key := 0, start := 2, target := ⟨2,4,by decide⟩, stop := 4 }
def gap (_ : Nat) := 2
def rows := [first,second,.rest 0 ⟨3,4,by decide⟩,first]

#guard (planSpacedChecked gap (rows.take 2)).toOption == some [⟨1,0⟩,⟨3,0⟩]
def conflictIndex := match planSpacedChecked gap rows with
  | .error i => some i
  | .ok _ => none
#guard conflictIndex == some 2
end ModelingExamples.FirstSpacedConflict
```

`planSpacedChecked_spec` counts presses and rests from zero. After `.error i`, every prefix of length at most `i` admits a plan and every longer prefix fails. `planSpacedChecked_toOption` proves that discarding the index gives the same result as `planSpaced`. With zero hold and recovery, `planHeldChecked_gap` in `Gamelib.Interaction.TapPlan.Held` proves that both planners return the same taps or the same index.

Both planners call `Threshold.checkPrefixes` from `Gamelib.Core.Threshold.Prefix`. To reuse it with another solver, make sure the solver accepts an empty list and that a solution for any list implies a solution for each shorter prefix. The search tries the full list once and uses binary search only on failure. If a later row can restore feasibility, the index guarantee does not apply.

## Repair a spaced tap chart
%%%
tag := "modeling-spaced-repairs"
%%%

The tap at tick 1 forces the next tap to tick 3 or 4. A rest blocks both ticks. Removing any of these three rows fixes this conflict. A second rest at tick 1 leaves only one way to repair the full chart with a single deletion.

Import `Gamelib.Interaction.TapPlan.Spaced.Diagnosis`.

```lean
namespace ModelingExamples.SpacedRepairs
open Gamelib Gamelib.InputCue

def gap (_ : Nat) := 2
def rows : List (InputCue Nat) :=
  [.press { key := 0, start := 0, target := ⟨1,1,by decide⟩, stop := 1 },
   .press { key := 0, start := 2, target := ⟨2,4,by decide⟩, stop := 4 },
   .rest 0 ⟨3,4,by decide⟩, .rest 0 ⟨1,1,by decide⟩]

#guard spacedConflict? gap rows == some [0,1,2]
#guard spacedRepairs? gap (rows.take 3) == some [0,1,2]
#guard spacedRepairs? gap rows == some [0]
#guard spacedRepairs? gap (rows.eraseIdx 0) == none
#guard spacedRepairs? gap (rows ++ rows) == some []
end ModelingExamples.SpacedRepairs
```

`spacedConflict_spec` proves that every proper sublist of the reported conflict admits a plan. Its last index is the first blocking row. `spacedRepairs_spec` covers the entire chart. It distinguishes a playable chart (`none`) from one that needs more than one deletion (`some []`).

Import `Gamelib.Interaction.TapPlan` for `heldConflict_gap` and `heldRepairs_gap`. Both prove that zero hold and recovery give the same row indices as the spaced planner.

## Repair a tick chart within budget
%%%
tag := "modeling-tick-repair"
%%%

Two keys each have two presses at tick 1. With a one-tick gap, one press per key must go. Deleting row 2 costs three points. Every other deletion costs one.

Import `Gamelib.Interaction.TapPlan.Repair`.

```lean
namespace ModelingExamples.TickRepair
open Gamelib Gamelib.InputCue

def press (k : Nat) : InputCue Nat :=
  .press { key := k, start := 0, target := ⟨1,1,by decide⟩, stop := 1 }
def rows := [press 0,press 1,press 0,press 1]
def cost (i : Nat) := if i == 2 then 3 else 1
def gap (_ : Nat) := 1
def timing (_ : Nat) : Timing := { hold := 1 }

#guard repairSpaced gap (fun _ => true) cost 2 rows == some [0,3]
#guard repairSpaced gap (· != 0) cost 2 rows == none
#guard repairHeld timing (· != 0) cost 4 rows == some [2,3]
#guard (planHeld timing (Assignment.removeRows rows [2,3])).isSome
end ModelingExamples.TickRepair
```

On the second key, rows 1 and 3 cost the same. The planner keeps row 1. Locking row 0 forces deletion of row 2 and raises the minimum total cost from two to four. The budget includes its upper endpoint.

Use `repairSpaced` for instantaneous taps and `repairHeld` for hold and recovery rules. `repairHeld_gap` proves that both return the same indices when hold and recovery are zero. For rows in beats, {ref "modeling-repair-a-beat-chart-within-budget"}[validate and compile the chart] before editing. `BeatCue.compile_removeRows` proves that deleting the same original indices before or after compilation produces the same tick rows for a valid chart.

## Plan hold and release times
%%%
tag := "modeling-plan-hold-and-release-times"
%%%

The first press starts at tick 2 and must last at least two ticks. Releasing at tick 4 leaves the key up for the rest at tick 5. The second press can start at tick 6.

Import `Gamelib.Interaction.TapPlan.Held`.

```lean
namespace ModelingExamples.PlanHoldAndReleaseTimes
open Gamelib

def rules (_ : Nat) : InputCue.Timing := { hold := 2, recovery := 1, gap := 3 }
def rows : List (InputCue Nat) :=
  [.press { key := 0, start := 2, target := ⟨2,2,by decide⟩, stop := 2 },
   .rest 0 ⟨5,5,by decide⟩,
   .press { key := 0, start := 5, target := ⟨5,8,by decide⟩, stop := 8 }]

private def checkResult1 : Bool :=
  match InputCue.planHeld rules rows with
    | none => false
    | some starts =>
      let trace := InputCue.heldTrace rules starts
      starts == [⟨2,0⟩,⟨6,0⟩] && (InputCue.judge rows trace 10).results.all (·.1 == .hit)
#guard checkResult1

#guard InputCue.greatestHold rules rows 10 == some 2
end ModelingExamples.PlanHoldAndReleaseTimes
```

Each key has three tick counts, all zero by default. `hold` measures the minimum time from press to release. `recovery` measures the minimum time from release to the next press. `gap` measures the minimum time between press starts. The required start spacing is `max gap (hold + recovery)`.

A release at the first tick of a rest is too late because the key was down on entry. With zero recovery, a release and a new press may share a tick. `heldTrace` sorts starts before expanding the pairs, so the release comes first even if the chart lists the later tap first. The last release can follow the final prompt deadline.

`planHeld_iff` proves that a plan exists exactly when the chart meets the `HeldFits` conditions. The generated trace uses the minimum hold for each key. Longer holds can extend into a rest or delay the next press. `greatestHold` finds the largest common minimum through the given cap while retaining any stricter per-key settings. In this example a three-tick hold would release the first key at tick 5 and violate the rest.

## Prove a held replay hits every row
%%%
tag := "modeling-prove-a-held-replay-hits-every-row"
%%%

`HeldFits.replay` proves that a successful hold plan hits every row and leaves no unused presses at or after `replayEnd`. Start with all keys up. The proof allows a final release after the observation tick. For example, a press at tick 5 with a three-tick hold can score at tick 5 even though the release occurs at tick 8.

Import `Gamelib.Interaction.HeldReplay`, `Gamelib.Interaction.TapPlan.Held`.

```lean
namespace ModelingExamples.ProveAHeldReplayHitsEveryRow
open Gamelib Gamelib.InputCue

example {K : Type} [DecidableEq K] {rows : List (InputCue K)}
    {rules : K → Timing} {starts : Timeline Nat K}
    (ok : planHeld rules rows = some starts) :
    let result := judge rows (heldTrace rules starts) (replayEnd rows)
    (∀ r ∈ result.results, r.1 = .hit) ∧ result.unused = [] :=
  (planHeld_fits ok).replay (Nat.le_refl _)
end ModelingExamples.ProveAHeldReplayHitsEveryRow
```

`heldTrace_edges` proves that each scheduled start produces a fresh press in stable time order under the spacing rule. IDs refer to positions in the generated trace, so an intervening release can change a press ID. Use `Press.toTap` to compare the key and tick alone. `Press.edges_unique` proves that fresh press IDs are distinct for any recording.

For a custom recording, `Matches.replay` requires its fresh presses to match the scheduled keys and ticks in stable chronological order. Every rest must stay quiet. This checks the judgment outcome. A recording can meet those conditions without holding each key for the planned duration.

## Check a complete input recording
%%%
tag := "modeling-check-a-complete-input-recording"
%%%

Use `InputCue.review` to check a chart and its timing rules together. The recording starts with all keys up and must include the final release of each pressed key. Here the press hits the target at tick 5. The player releases it at tick 6, two ticks before the earliest legal release.

Import `Gamelib.Interaction.HeldReplay`, `Gamelib.Interaction.TapPlan.Held`.

```lean
namespace ModelingExamples.CheckACompleteInputRecording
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
end ModelingExamples.CheckACompleteInputRecording
```

`reviewEnd` includes the last recorded event and every prompt deadline and rest endpoint. An extra press after the final prompt appears in `judgments.unused`. By `review_passed_iff`, a recording passes exactly when every row hits, every fresh press is used and all keys satisfy `Timing.Valid`. Use `InputCue.judge` for a recording still in progress.

To check timing alone, import `Gamelib.Interaction.TimingAudit` and run `Timing.audit rules events`. It returns the first violation on each affected key, listing keys in order of first appearance in the source. The scan sorts by tick, preserves ties and ignores repeated reports of the current key state.

:::table +header
*
  * Issue
  * Meaning
*
  * `earlyRelease start actual earliest`
  * The release at `actual` came before `start + hold`.
*
  * `earlyPress actual gapUntil recoveryUntil`
  * The new press must wait until both the previous start plus `gap` and the actual release plus `recovery`.
*
  * `missingRelease start earliest`
  * The recording ended with the key down. The earliest legal release is `start + hold`.
:::

`Timing.audit_iff` proves that an empty issue list is equivalent to satisfying the limits on every key. `heldTrace_audit` proves that generated recordings satisfy them when the starts meet the spacing rule.

To try several timing rules on the same recording, build a `KeyChange.RecordingIndex` once. Key 3 appears first in the source even though key 0 plays earlier. Changing the minimum hold from two ticks to one clears the early release on key 0. Key 3 still needs a release.

Import `Gamelib.Interaction.InputIndex`.

```lean
namespace ModelingExamples.IndexInputRecording
open Gamelib Gamelib.InputCue

def changes : Timeline Nat (KeyChange Nat) :=
  [⟨9,3,true⟩,⟨2,0,false⟩,⟨1,0,true⟩]
def idx := KeyChange.prepare changes
def rules (hold : Nat) (_ : Nat) : Timing := {hold, gap := 0, recovery := 0}

#guard idx.keys == [3,0]
#guard idx.audit (rules 2) == [(3,.missingRelease 9 11),(0,.earlyRelease 1 2 3)]
#guard idx.audit (rules 1) == [(3,.missingRelease 9 10)]
#guard (rules 1 0).firstIssue? (idx.lookup 0) == none
#guard idx.quiet 0 ⟨3,8,by decide⟩
#guard !idx.quiet 3 ⟨3,9,by decide⟩

def chart : List (InputCue Nat) :=
  [.press {key := 0, start := 1, target := ⟨1,1,by decide⟩, stop := 2},
   .rest 3 ⟨3,8,by decide⟩]
#guard (idx.judge chart 1).results == [(.hit,some 2),(.pending,none)]
#guard (idx.judge chart 8).unused == []
#guard (idx.review (rules 1) chart).judgments.unused == [⟨0,3,9⟩]
#guard !(idx.review (rules 1) chart).passed

example (r : Nat → Timing) : idx.review r chart = review r chart changes :=
  KeyChange.prepare_review changes r chart

example (r : Nat → Timing) : idx.audit r = Timing.audit r changes :=
  KeyChange.prepare_audit changes r
end ModelingExamples.IndexInputRecording
```

`KeyChange.prepare` needs decidable equality and hashing for keys. Each key keeps its own chronological list, including repeated state reports. `KeyChange.prepare_quiet` proves agreement with a direct rest check, including the initial held state. `KeyChange.prepare` assumes that all keys start released.

At tick 1 the first prompt consumes input 2, its position in the unsorted source. The rest ends at tick 8. The press on key 3 at tick 9 appears only in the full report. `idx.judge chart now` includes presses through `now`. `idx.review rules chart` includes the last input even when it comes after the last chart row. Both reuse the same list of fresh presses after its first computation.

For a recording that starts mid-gesture, pass the held keys to `KeyChange.prepareChart`. Here key 0 starts down. The first report repeats that state. The release and press at tick 2 let input 2 claim the prompt. Key 3 stays down without sending a report, so its rest fails.

Import `Gamelib.Interaction.ChartIndex`.

```lean
namespace ModelingExamples.HeldChart
open Gamelib

def changes : Timeline Nat (KeyChange Nat) :=
  [⟨1,0,true⟩,⟨2,0,false⟩,⟨2,0,true⟩]
def idx := KeyChange.prepareChart changes [0,3]
def chart : List (InputCue Nat) :=
  [.press {key := 0, start := 1, target := ⟨2,2,by decide⟩, stop := 2},
   .rest 3 ⟨1,2,by decide⟩]
#guard (idx.judge chart 1).results == [(.pending,none),(.missed,none)]
#guard (idx.judge chart 2).results == [(.hit,some 2),(.missed,none)]

example (now : Nat) : idx.judge chart now = InputCue.judge chart changes now [0,3] :=
  KeyChange.prepareChart_judge changes [0,3] chart now
end ModelingExamples.HeldChart
```

## Check many rests on one key
%%%
tag := "modeling-check-many-rests-on-one-key"
%%%

`InputCue.judge` builds one index per key with at least two rests that have started. For repeated queries on the same input trace, keep a `KeyChange.index` and call `quiet` on it.

Import `Gamelib.Interaction.Consumption`.

```lean
namespace ModelingExamples.CheckManyRestsOnOneKey
open Gamelib

def trace : Timeline Nat (KeyChange Nat) :=
  [⟨8,1,true⟩,⟨3,1,true⟩,⟨3,1,false⟩]
def idx := KeyChange.index 1 trace
#guard idx.quiet ⟨4,7,by decide⟩
#guard !idx.quiet ⟨3,7,by decide⟩
#guard !idx.quiet ⟨4,8,by decide⟩
end ModelingExamples.CheckManyRestsOnOneKey
```

The index sorts the key’s changes once. Two binary searches locate the last change before the interval and the first down event at or after its start. Equal timestamps retain input order. Here the release at tick 3 leaves the key up at tick 4, but the press at tick 3 still violates any rest containing that tick. Pass `true` as the second argument to `idx.quiet` if the key was held before the trace. `KeyChange.index_quiet` proves agreement with `KeyChange.quiet` for every closed interval.

## Find an exposed input area
%%%
tag := "modeling-find-an-exposed-input-area"
%%%

Import `Gamelib.Interaction.Access.Exposure`.

```lean
namespace ModelingExamples.FindAnExposedInputArea
open Gamelib

def overlay : Panel Nat Bool Unit Unit := ⟨⟨0,0,100,100⟩,[
  {id := 0, frame := ⟨0,0,100,100⟩, handle := fun _ _ => some ()},
  {id := 1, frame := ⟨24,0,52,100⟩, visible := id,
    enabled := fun _ => false, handle := fun _ _ => none}]⟩

#guard overlay.smallTargets true (40,40) == []
#guard overlay.pointerGaps true (40,40) == some [0]
#guard overlay.pointerGaps true (24,100) == some []
#guard overlay.pointerGaps false (40,40) == some []
#guard overlay.pointerGaps true (0,40) == none
#guard (overlay.exposed true 0 (40,40)).isNone
#guard (overlay.exposed true 0 (24,100)).isSome

def sizes := [(24,100),(25,1),(0,1)]
#guard (overlay.prepareExposure true 0).map (fun find => sizes.map find) ==
  some [some ⟨0,0,24,100⟩,none,none]

example (size : Point2) :
    (overlay.prepareExposure true 0).bind (· size) = overlay.exposed true 0 size :=
  overlay.prepareExposure_eq true 0 size
end ModelingExamples.FindAnExposedInputArea
```

The disabled overlay leaves two strips 24 pixels wide. Button 0 passes the frame-size check but has no contiguous 40 by 40 target. Hiding the overlay restores the full button.

For several sizes on one widget, call `prepareExposure` once. The outer option reports whether the panel is valid and the widget is visible and enabled. Each inner option answers a size query. A fully covered widget can still appear in focus order, so preparation succeeds even when every query fails.

`Panel.pointerGaps` lists focus candidates that lack a pointer target of the requested size, in focus order. Use `(1,1)` to find completely covered controls. A valid panel needs unique IDs and positive frames inside the viewport, including hidden widgets. An invalid panel or a zero dimension gives `none`. A valid check with no gaps gives `some []`.

For several widgets, call `prepareExposures` once per screen state. In this toolbar, a disabled cover leaves only one column of the back button exposed. The play button keeps its full frame.

Import `Gamelib.Interaction.Access.LargestExposure`.

```lean
namespace ModelingExamples.CheckToolbar
open Gamelib

def bar : Panel String Unit Unit Unit := ⟨⟨0,0,8,4⟩,[
  {id := "back", frame := ⟨0,0,4,4⟩, handle := fun _ _ => some ()},
  {id := "play", frame := ⟨4,0,4,4⟩, handle := fun _ _ => some ()},
  {id := "cover", frame := ⟨1,0,3,4⟩, enabled := fun _ => false, handle := fun _ _ => none}]⟩

def screen := bar.prepareExposures ()
#guard screen.bind (·.pointerGaps (1,4)) == some []
#guard screen.bind (·.pointerGaps (2,2)) == some ["back"]
#guard screen.map (·.exposed (2,2)) == some [("back",none),("play",some ⟨4,0,2,2⟩)]
#guard screen.map (·.largestExposed (1,1)) ==
  some [("back",some (1,⟨0,0,1,1⟩)),("play",some (4,⟨4,0,4,4⟩))]

example (size : Point2) : screen.bind (·.pointerGaps size) = bar.pointerGaps () size :=
  bar.prepareExposures_pointerGaps () size
end ModelingExamples.CheckToolbar
```

The index keeps candidates in focus order and shares the visible layers in front of them. Each size still requires a free-space search per candidate. Build a new index when visibility, enablement or layout changes. For a fixed size across many states, use `pointerGapTest` to stop at the first failing candidate.

`Panel.hit_mem_focusOrder` proves every successful hit names a focus candidate. A candidate can still be unreachable through the current navigation bindings. See {ref "controls-find-focus-traps-on-one-screen"}[focus paths] to check device navigation.

`Panel.exposed_iff` and `Panel.pointerGaps_iff` characterize the search using `Panel.hit` at every point of a rectangle. A hit checks visibility, stacking and enablement. Use `Panel.diagnose` to test the handler at a point.

`Rect.findSpace` tries the container origin first. It then considers right edges as candidate x positions and bottom edges as candidate y positions, with x as the outer loop. Both lists start with the container coordinate and follow blocker order. Compiled code skips repeated coordinates and impossible columns. It stops at the first fit without allocating the full grid of candidates. The first rectangle depends on blocker order, even when two orders leave the same space free.

To scale a target without changing its proportions, pass the base dimensions to `largestSpace`. A divider at column 4 leaves two four-pixel squares. The search returns the left one because it tries the container origin first.

Import `Gamelib.Space.Clearance.LargestSpace`.

```lean
namespace ModelingExamples.ScaleTarget
open Gamelib

def frame : Rect := ⟨0,0,9,4⟩
def divider : Rect := ⟨4,0,1,4⟩
#guard frame.largestSpace [divider] (2,2) == some (2,⟨0,0,4,4⟩)
#guard frame.largestSpace [divider] (5,1) == none
#guard frame.largestSpace [] (0,1) == none
end ModelingExamples.ScaleTarget
```

`largestSpace_spec` proves that the rectangle avoids every blocker and no larger integer scale fits. The scale counts multiples of both supplied dimensions. A base of `(2,2)` allows even side lengths only.

## Find a region that triggers one action
%%%
tag := "modeling-find-a-region-that-triggers-one-action"
%%%

A widget can route taps to different actions by position. This control uses the first 20 columns for the previous page and the remaining 40 for the next page.

Import `Gamelib.Interaction.Access.LargestExposure`.

```lean
namespace ModelingExamples.FindARegionThatTriggersOneAction
open Gamelib

def pager : Panel Nat Unit Unit String := ⟨⟨0,0,60,32⟩,[
  {id := 1, frame := ⟨0,0,60,32⟩, handle := fun _ pt =>
    some (if pt.1 < 20 then "previous" else "next")}]⟩

#guard (pager.exposed () 1 (32,32)).isSome
#guard (pager.actionArea () 1 () "previous" (32,32)).isNone
#guard pager.actionArea () 1 () "next" (32,32) == some ⟨20,0,32,32⟩
#guard pager.largestExposed () 1 (2,1) == some (30,⟨0,0,60,30⟩)
#guard pager.largestActionArea () 1 () "next" (2,1) == some (20,⟨20,0,40,20⟩)

example (base : Point2) :
    ((pager.largestActionArea () 1 () "next" base).map Prod.fst).getD 0 ≤
      ((pager.largestExposed () 1 base).map Prod.fst).getD 0 :=
  pager.largestActionArea_le_largestExposed () 1 () "next" base
end ModelingExamples.FindARegionThatTriggersOneAction
```

The entire control accepts hits, so a two-to-one rectangle can span all 60 columns. Only the last 40 columns send “next”. `largestExposed` checks the target ID without calling the handler. `largestActionArea` checks the action too. The inequality counts a failed search as scale zero.

`Panel.actionArea` takes the state, widget ID, control, expected action and requested size. It checks every integer point in the returned rectangle. A different widget that sends the same action still blocks the named widget. Invalid panels, missing or inactive widgets and zero dimensions yield `none`.

`Panel.actionArea_spec` proves that every point reaches the named widget and resolves to the expected action through the panel binding. On failure it rules out every rectangle meeting those conditions in the active widget frame. The check ends at input dispatch. Use {ref "controls-find-a-button-that-stops-working"}[`Panel.checkAction`] to check whether game rules accept the action and produce the expected change.

For other point tests, use `Rect.findPatch`. It tries top edges in increasing y order and picks the leftmost passing run of columns. Compiled code visits candidate rows and column pixels on demand. It stops a column at the first failing pixel and abandons a band when too few columns remain. A search can still revisit pixels in overlapping bands. For rectangular blockers alone, `Rect.findSpace` avoids scanning individual coordinates.

## Find the first failing pixel
%%%
tag := "modeling-find-the-first-failing-pixel"
%%%

A banner covers part of the playfield. Report the first covered pixel and its horizontal offset within the banner. The playfield clips the left edge of the banner.

Import `Gamelib.Space.Clearance.Region`.

```lean
namespace ModelingExamples.FindTheFirstFailingPixel
open Gamelib

def view : Rect := ⟨100,20,800,600⟩
def banner : Rect := ⟨80,50,160,40⟩
def check (p : Point2) : Option Nat :=
  if banner.contains p then some (p.1 - banner.x) else none

#guard view.sampleCount [banner] == 6
#guard view.samplePoints [banner] ==
  [(100,20),(240,20),(100,50),(240,50),(100,90),(240,90)]
def axes := view.sampleAxes [banner]
#guard axes.foldl (fun total p => if banner.contains p then total + 1 else total) 0 == 1
#guard view.firstRegionIssue [banner] check == some ((100,50),20)

example : Rect.RegionTest [banner] (fun p => (check p).isNone) := by
  intro p q same
  cases h : banner.contains q <;> simp [check,same banner (by simp),h]
end ModelingExamples.FindTheFirstFailingPixel
```

`Rect.sampleCount` counts the samples without constructing the grid. Here two column coordinates and three row coordinates give six samples. The fold counts one sample inside the banner. This counts cells, so it gives no measure of the covered pixel area. Reuse `sampleAxes` when running several checks on the same boundaries. `foldl_sampleAxes` proves that the fold visits the samples in list order without building the point list.

The search stops at the third sample. Compiled code for `firstRegionIssue` stores the row and column coordinates and visits their intersections on demand.

`Rect.firstRegionIssue` checks the top-left point of each cell formed by the listed boundaries. `firstRegionIssue_spec` guarantees the first failure in increasing y order, then increasing x within a row. A result of `none` means every point passes, including the case of an empty view.

The guarantee requires `RegionTest`. Points with the same membership in the listed rectangles must agree on whether they fail. The reported offset can vary within a failing cell. Include any additional boundaries that change the pass condition. For {ref "controls-reproduce-a-blocked-button-at-a-fixed-position"}[pointer targets], `RegionPanel.diagnose_stable` supplies the proof for `inputRegions`.

# Placement and constraints
%%%
tag := "modeling-placement-and-constraints"
%%%

## Cover a board with multi-cell pieces
%%%
tag := "modeling-cover-a-board-with-multi-cell-pieces"
%%%

Import `Gamelib.Verification.Cover.Placements`, `Gamelib.Verification.Cover.Search`.

```lean
namespace ModelingExamples.CoverABoardWithMultiCellPieces
open Gamelib Gamelib.Motion

def board : List Point := [(0,0),(1,0),(0,1),(1,1)]
def domino := Cover.placements board board [.identity,.left] [(0,0),(1,0)]
#guard (Cover.solve (fun _ => domino) board [0,1]).length == 4
#guard !Cover.exactFit [0,1,2] [[0,1],[1,2]]
end ModelingExamples.CoverABoardWithMultiCellPieces
```

Supply the target cells, candidate pivots, allowed quarter turns and local shape offsets. `placements` removes duplicate footprints after sorting cells. Supply custom footprints directly for other geometries.

`Cover.exactFit_iff` characterizes exact coverage by cell membership and absence of duplicates. `Cover.solve_iff` proves that a solution appears exactly when each item has an allowed nonempty footprint in input order and the footprints cover the board exactly. The example counts both orders of the two labeled pieces. Search prunes occupied cells but enumerates all solutions, so the cost can grow exponentially.

## Check a saved inventory layout
%%%
tag := "modeling-check-a-saved-inventory-layout"
%%%

A saved layout assigns a two-cell item and a token to four slots. Slot 2 must stay occupied. The first proposal leaves slot 3 free. The second leaves slot 2 free, even though the two items fit.

Import `Gamelib.Verification.Cover.Basic`.

```lean
namespace ModelingExamples.SavedInventory
open Gamelib.Cover

def options (token : Bool) : List (List Nat) :=
  if token then [[0],[3]] else [[0,1],[1,2]]

def check (ps : List (List Nat)) :=
  validate? options [0,1,2,3] [false,true] ps (· != 2)

#guard check [[1,2],[0]] == some ⟨[[1,2],[0]],[3]⟩
#guard check [[0,1],[3]] == none
#guard check [[0,1],[0]] == none
#guard check [[0],[1,2]] == none
#guard decide (Fits options (· != 2) [0,1,2,3] [false,true] ⟨[[1,2],[0]],[3]⟩)
end ModelingExamples.SavedInventory
```

`validate?` checks one nonempty footprint per item in item order. Each footprint must match a declared list, including the order of its cells. A duplicate board cell, an overlap, an off-board cell or an empty required slot fails the check. The result keeps the proposed footprints and lists unused cells in board order.

If the save also records unused cells, use `decide (Fits ...)` to verify that list. Its order can differ from board order. To search for a replacement, use {ref "modeling-pack-an-inventory-with-spare-cells"}[`pack?`]. `pack_iff_validate` proves that search succeeds exactly when some proposal passes validation.

## Pack an inventory with spare cells
%%%
tag := "modeling-pack-an-inventory-with-spare-cells"
%%%

A bag has two rows of three cells. Two horizontal items fit with room to spare. A third needs a vertical placement. Give each item its own list of permitted rotations.

Import `Gamelib.Verification.Cover.Placements`, `Gamelib.Verification.Cover.Search`.

```lean
namespace ModelingExamples.PackAnInventoryWithSpareCells
open Gamelib Gamelib.Motion

def bag : List Point := [(0,0),(1,0),(2,0),(0,1),(1,1),(2,1)]
def options (rotate : Bool) :=
  Cover.placements bag bag (if rotate then [.identity,.left] else [.identity])
    [(0,0),(1,0)]

#guard (Cover.pack? options bag [false,false]).map (·.free.length) == some 2
#guard (Cover.pack? options bag [false,false,false]).isNone
#guard (Cover.pack? options bag [false,false,true]).isSome

-- A placement puzzle requires the two cells in the last column.
def spare (cell : Point) := cell.1 != 2
#guard (Cover.pack? options bag [false] spare).isNone
#guard (Cover.pack? options bag [true] spare).isSome
end ModelingExamples.PackAnInventoryWithSpareCells
```

`pack?` tries footprints in order and backtracks when a later item cannot fit. It stops at the first solution. `footprints` follows input order, so repeated item values still occupy separate cells. `free` lists the unused cells. Remove blocked cells from the board before generating placements. A duplicate board cell invalidates the board.

The optional `spare` predicate defaults to allowing any cell to remain free. Pass `fun _ => false` to find one exact cover. `pack_iff` proves that a result exists exactly when every item has an allowed nonempty footprint, all occupied cells are distinct and on the board, and every required cell is covered on a valid board. The worst case still requires exploring exponentially many combinations.

## Explain an inventory capacity failure
%%%
tag := "modeling-explain-an-inventory-capacity-failure"
%%%

Use `Cover.capacityIssue` to check each item against the remaining cells before trying combinations. A footprint must be nonempty and every occurrence of a cell must fit on the board.

Import `Gamelib.Verification.Cover.Search`.

```lean
namespace ModelingExamples.ExplainAnInventoryCapacityFailure
open Gamelib.Cover

def options (item : Nat) :=
  if item == 0 then [[0,1],[1,2]] else [[0]]

#guard capacityIssue options [0,1] [0,1] == some (.tooSmall 3 2)
#guard capacityIssue options [0,2] [0,1] == some (.stranded 0)
#guard capacityIssue options [0,1,2,3] [0,1] (· != 3) == some (.uncovered 0 1)
#guard capacityIssue options [0,1,2] [0,1] == none
#guard pack? options [0,1,2] [0,1] == some ⟨[[1,2],[0]],[]⟩
end ModelingExamples.ExplainAnInventoryCapacityFailure
```

- `.stranded item` means the item has no usable footprint.
- `.tooSmall minimum available` compares the sum of the smallest usable footprints with the board size.
- `.uncovered maximum required` sums the most required cells each item can cover. The sum can count overlapping cells more than once. Even this upper bound falls short.

`Cover.reachableIssue` also counts which cells the items can use. Both checks below see two items and three cells. Each item can reach cell 0. Neither can reach cell 2. The first check counts cell 0 twice when estimating how many required cells the items can cover.

Import `Gamelib.Verification.Cover.Capacity`.

```lean
namespace ModelingExamples.ExplainAnInventoryCapacityFailure2
open Gamelib.Cover

def slots (_ : Nat) := [[0],[1]]
def board := [0,1,2]

#guard capacityIssue slots board [0,1] (· == 1) == none
#guard reachableIssue slots board [0,1] (· == 1) == some (.uncovered 1 2)
#guard reachableIssue slots board [0,1,2] == some (.tooSmall 3 2)
#guard reachableIssue slots board [0,1] (· == 2) == none
end ModelingExamples.ExplainAnInventoryCapacityFailure2
```

For a board with distinct cells, `reachableIssue` counts each usable cell once. It caps the coverage estimate at the number of usable required cells. `capacityIssue_sound` and `reachableIssue_sound` prove that any reported issue rules out every valid packing. A clean report still allows conflicts between items or duplicate board cells.

Both `pack?` and `solve` run `reachableIssue` on the remaining board before branching. This costs an extra scan of candidate cells. It can reject 31 items competing for the same 30 cells in a larger inventory before trying any arrangement.

## Find an overloaded region
%%%
tag := "modeling-find-an-overloaded-region"
%%%

Two small pieces can use only cells 0 and 1. A long piece must occupy one of those cells and one outside. The four cells on the board meet the overall demand, but the two shared cells would have to hold three occupied positions.

Import `Gamelib.Verification.Cover.Search`.

```lean
namespace ModelingExamples.FindAnOverloadedRegion
open Gamelib.Cover

def pieces (long : Bool) :=
  if long then [[0,2],[1,3]] else [[0],[1]]

def board := [0,1,2,3]
def inventory := [true,false,false]

#guard reachableIssue pieces board inventory == none
#guard overload? pieces board inventory == some ([0,1],3)
#guard (pack? pieces board inventory).isNone
#guard (pack? pieces board [true,false]).isSome
end ModelingExamples.FindAnOverloadedRegion
```

`overload?` forms one region per item from the union of its individually valid footprints. For each distinct region smaller than the board, it sums the fewest cells each item must use inside that region. An item with no usable footprint contributes zero. Use `capacityIssue` to identify stranded items.

If the individual regions pass, `overload?` can also find a conflict across overlapping regions. Here two pairs of dominoes share the middle two cells. Each pair fits its own four-cell region. Together they need eight cells out of six. The last piece can use only the three cells outside that region.

Import `Gamelib.Verification.Cover.Search`.

```lean
namespace ModelingExamples.FindAnOverloadedRegion2
open Gamelib.Cover

def choices : Nat → List (List Nat)
  | 0 => [[0,1],[2,3]]
  | 1 => [[2,3],[4,5]]
  | _ => [[6],[7],[8]]

#guard reachableIssue choices (List.range 9) [0,0,1,1,2] == none
#guard overload? choices (List.range 9) [0,0,1,1,2] == some ([0,1,2,3,4,5],8)
#guard (pack? choices (List.range 9) [0,0,1,2]).isSome
end ModelingExamples.FindAnOverloadedRegion2
```

Cover imports `Gamelib.Verification.Matching` to propose a combined region. A piece whose smallest footprint uses two cells gets two independent requests for any cells it can reach. Each cell accepts one request. If matching reports an overload, Cover checks that region against the original footprints before rejecting the inventory.

`overload_region` proves that a report lists a nonempty proper sublist of the board in board order and that demand exceeds its size. `overload_sound` proves that no packing exists, even if all cells may stay empty. A result of `none` leaves other conflicts possible. For example, independent requests can fit even when every horizontal placement intersects every vertical placement.

`pack?` and `solve` run this check once before searching. Each distinct region adds a scan of the valid footprints. For deeper branches the search uses the cheaper whole-inventory bounds from `reachableIssue`.

## Isolate competing items
%%%
tag := "modeling-isolate-competing-items"
%%%

Three rings share two sockets. A charm uses its own slot. The inventory has four cells, so the capacity check passes.

Import `Gamelib.Verification.Cover.Conflict`.

```lean
namespace ModelingExamples.IsolateCompetingItems
open Gamelib.Cover

inductive Item where
  | ring | charm
  deriving BEq
open Item

def slots : Item → List (List Nat)
  | ring => [[0], [1]]
  | charm => [[3]]

def board := [0,1,2,3]
def items := [ring,charm,ring,ring]

#guard (capacityIssue slots board items).isNone
#guard conflict? slots board items == some [ring,ring,ring]
#guard (conflict? slots board items).map (candidateCells slots board) == some [0,1]
#guard conflict? slots board [ring,charm,ring] == none
end ModelingExamples.IsolateCompetingItems
```

`conflict_minimal` proves that the returned sublist fails and every shorter sublist of it fits. Input order can change which conflict you get. Another conflict elsewhere in the inventory may be smaller. A board with duplicate cells returns `some []` because even an empty inventory fails.

`candidateCells` lists cells in board order. It includes a cell if any single footprint fits there, even when the footprints cannot coexist. Two pieces can conflict on a square board if one must fill a row and the other must fill a column.

Use `conflict?` for diagnostics on small inventories. It repeats the packing search as it removes items. Every cell must allow empty space for this check. Removing an item could otherwise leave a required cell uncovered. The sublist search uses `Gamelib.Verification.Assignment.Isolation`.

## Find incompatible occupancy requirements
%%%
tag := "modeling-find-incompatible-occupancy-requirements"
%%%

A two-cell piece can slide along a three-cell strip. Either end can be occupied on its own. Requiring both ends makes placement impossible, even though the piece covers two cells.

Import `Gamelib.Verification.Cover.Conflict`.

```lean
namespace ModelingExamples.FindIncompatibleOccupancyRequirements
open Gamelib.Cover

def slide (_ : Unit) := [[0,1],[1,2]]
def board := [0,1,2]

#guard capacityIssue slide board [()] (· == 1) == some (.uncovered 1 2)
#guard coverageConflict? slide board [()] (· == 1) == some [0,2]
#guard coverageConflict? slide board [()] (fun _ => false) == some [0,2]
#guard coverageConflict? slide board [()] (· == 0) == none
#guard coverageConflict? slide board [()] (· == 2) == none
#guard coverageConflict? slide board [(),()] (· == 1) == some []
end ModelingExamples.FindIncompatibleOccupancyRequirements
```

Pass the same `spare` predicate as for `pack?`. A value of `true` lets that cell stay empty. The search keeps every item and relaxes occupancy requirements one at a time.

- `none` means the original packing succeeds.
- `some []` means packing fails even with all cells optional. Check for duplicate board cells and use `conflict?` to isolate competing items.
- `some cells` with a nonempty list identifies one conflict in board order. Requiring just those cells fails. Every proper sublist succeeds with the remaining board cells optional, as proved by `coverageConflict_minimal`.

Other conflicts can coexist. After changing a requirement, run `pack?` again with all remaining requirements.

## Check whether a design choice is forced
%%%
tag := "modeling-check-whether-a-design-choice-is-forced"
%%%

Two clothing slots accept several asset IDs. In this example each ID's first digit identifies its color family. The slots must use different families. The helmet can use two files, but each valid outfit has the same color scheme.

Import `Gamelib.Verification.Assignment.Constraints`, `Gamelib.Verification.Assignment.Optimization.Alternatives`.

```lean
namespace ModelingExamples.CheckWhetherADesignChoiceIsForced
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
end ModelingExamples.CheckWhetherADesignChoiceIsForced
```

`classifyBy` compares the list of keys in row order. With `id`, every distinct file ID counts. With `family`, the two helmets count as the same choice. `classifyBy_sound` proves that a unique result fixes every key across all valid assignments. An empty problem has one solution, the empty list.

`support` checks each distinct key in the requested row and returns those that work in at least one complete assignment. It returns an empty list for a missing row. For a single condition, use `solveAt` to search once.

Use `classifyMinimumBy` to compare only the least expensive assignments. With `price`, file 11 costs less than file 12, so the minimum fixes both IDs. Charging by family gives two optimal assignments with different file IDs. The search first finds a minimum, then tries to change one key at a time under that cost cap. Other rows can change too. It stops at the first alternative and may run one extra search per row.

`classifyMinimumBy_sound` proves that both witnesses have minimum cost and different key sequences, or that every minimum has the same keys as the unique result. `classifyMinimumBy_impossible_iff` rules out every feasible assignment when the result is `.impossible`.

Use `optimalSupport` to identify every fixed row, even when several assignments tie. Here the first row can use file 11 or 12 and the second must use file 22. The search computes the minimum once. For each row it keeps the first solution’s key and checks the remaining distinct keys under that cost cap. `optimalSupport_spec` proves that each listed key occurs in a minimum-cost solution and no such key is missing. A feasible empty assignment returns its score and an empty list. Infeasible inputs give `none`.

## Explain the cost of combined requests
%%%
tag := "modeling-explain-the-cost-of-combined-requests"
%%%

Two rows offer variants priced in ticks. Pinning both rows to their slower variants raises the total from two ticks to five. A third request repeats the first one.

Import `Gamelib.Verification.Assignment.Impact`.

```lean
namespace ModelingExamples.ExplainTheCostOfCombinedRequests
open Gamelib

def pin (p : Nat × Nat) := Assignment.Restriction.pin id p.1 p.2
def check := Assignment.requestCost (fun _ _ => true) pin [] [] (.additive id)
  [[1,2],[1,3]]

#guard check [(0,2),(1,3),(0,2)] == some (.priced 2 [2,3] 5 [(1,3),(0,2)])
#guard check [(0,1),(0,2)] == some (.conflict [(0,1),(0,2)])
#guard check [(2,1)] == none
end ModelingExamples.ExplainTheCostOfCombinedRequests
```

- `.priced baseline choices total core` gives the minimum before the requests, one selection satisfying them and the new minimum. The core alone forces the full new minimum. Every proper sublist admits a cheaper selection. An unchanged price gives an empty core.
- `.conflict core` means the original problem has a solution but the requests prevent one. Removing any request from the core makes that smaller set feasible.
- `.impossible` means the original problem already has no solution.
- `none` indicates an invalid row index.

Counts, hard limits and the final predicate stay fixed. The solver computes the minimum before and after applying the requests. An empty request list reuses the original result. To isolate a cause, the solver can run one extra search per request. For a conflict, each search stops at the first feasible selection. For a price increase to `n`, it stops at the first selection costing at most `n - 1`. The core is minimal under deletion. A shorter explanation may exist elsewhere in the input.

For a custom optimizer that accepts a list of limits and an objective, use `Assignment.compareWithin`. It uses the same feasibility checks as `requestCost`. If the optimizer only returns a minimum for each request list, use `Assignment.compareCosts`. The theorem `compareWithin_eq` proves that both produce the same selections, prices and cores when the optimizer finds exact minima and the cost cap admits exactly the selections within its bound.

## Find single deletions that restore feasibility
%%%
tag := "modeling-prefix-repairs"
%%%

A scene can display three badges. Each row requests a number of slots. Rows 0 and 2 together require four. With one more slot requested later, removing either row suffices. With two more slots, no single removal suffices.

Import `Gamelib.Verification.Assignment.Prefix`.

```lean
namespace ModelingExamples.PrefixRepairs
open Gamelib.Assignment

def slots (rows : List Nat) : Option Nat :=
  if rows.sum ≤ 3 then some (3 - rows.sum) else none

#guard prefixConflict? slots [2,0,2,1] == some [0,2]
#guard singleRepairs? slots [2,0,2,1] == some [0,2]
#guard singleRepairs? slots [2,0,2,2] == some []
#guard singleRepairs? slots [2,0,1] == none
end ModelingExamples.PrefixRepairs
```

Supply a solver that accepts the empty list and preserves success when you remove any rows without reordering the rest. A rule that requires a prerequisite row can violate this condition. In that case the search may miss repairs.

`prefixConflict?` finds the first failing prefix and drops dispensable rows. Another conflict may contain fewer rows. Each single deletion that repairs the full input must remove a row in this conflict. `singleRepairs?` tests those candidates against the full input and returns all successful indices in their original order.

## Minimize the cost of removing rows
%%%
tag := "modeling-budget-deletion"
%%%

A panel has room for two entries. Pin the title at index 0. Removing the map costs three points, and removing either hint costs one. The solver accepts the entries that remain after deletion.

Import `Gamelib.Verification.Assignment.Deletion`.

```lean
namespace ModelingExamples.BudgetDeletion
open Gamelib.Assignment

def panel (rows : List String) : Option Nat :=
  if rows.length ≤ 2 then some (2 - rows.length) else none

theorem smaller {xs ys : List String} (sub : ys.Sublist xs)
    (ok : (panel xs).isSome) : (panel ys).isSome := by
  simp [panel] at ok ⊢
  exact Nat.le_trans sub.length_le ok

def rows := ["Title","Map","Hint","Hint"]
def cost (i : Nat) := if i == 1 then 3 else 1
def repair (budget : Nat) := repairByDeletion? panel (· != 0) cost budget rows smaller

#guard repair 1 == none
#guard repair 2 == some [2,3]
#guard removeRows rows [3,2,3,99] == ["Title","Map"]
end ModelingExamples.BudgetDeletion
```

The proof `smaller` lets the search skip a branch when even deleting every remaining editable row cannot satisfy the rule. The solver may still run exponentially many times. A rule that requires a prerequisite row may fail this proof obligation.

`repairByDeletion_spec` proves minimum cost over the allowed indices. `repairByDeletion_none_iff` characterizes failure under the budget. An input that already passes returns `some []`, even when some deletions cost zero. At equal cost the search keeps the earliest row where two choices differ. Apply indices together with `removeRows` to preserve original positions. Duplicate and out-of-range indices have no additional effect.

## Isolate conflicting design requests
%%%
tag := "modeling-isolate-conflicting-design-requests"
%%%

Three player markers must use distinct colors. Each marker can use red, blue or green. A designer asks to reserve green for the environment. Any two markers can avoid green. All three cannot.

Import `Gamelib.Verification.Assignment.Constraints`.

```lean
namespace ModelingExamples.IsolateConflictingDesignRequests
open Gamelib

def markers := List.replicate 3 ["red","blue","green"]
def avoidGreen (i : Nat) : Assignment.Restriction String :=
  ⟨i, fun color => color != "green"⟩

#guard Assignment.restrictRows avoidGreen markers [3] == none
#guard Assignment.supportWith (· != ·) id avoidGreen markers [0,2] 1 == ["green"]
#guard Assignment.supportWith (· != ·) id avoidGreen markers [0,1,2] 1 == []
#guard Assignment.solveWith (· != ·) avoidGreen markers [0,2] ==
  some ["red","green","blue"]
#guard Assignment.diagnose (· != ·) avoidGreen markers [0,1,2] ==
  .conflict [0,1,2]
#guard Assignment.diagnose (· != ·) avoidGreen markers [3] == .invalidRow 3
#guard Assignment.diagnose (· != ·) avoidGreen [["red"],["red"]] [] == .impossible
end ModelingExamples.IsolateConflictingDesignRequests
```

Supply requests in your own type and map each one to a zero-based row and a predicate. Use `Assignment.Restriction.pin key i k` to require a specific key. Multiple requests on one row must all hold.

When markers 0 and 2 avoid green, marker 1 must use it. {name Gamelib.Assignment.supportWith}`Assignment.supportWith` lists the keys that can appear at one row in a complete solution. It keeps the first occurrence of each key after filtering. A missing row or an impossible request gives an empty list. Use {name Gamelib.Assignment.restrictRows}`Assignment.restrictRows` to distinguish a missing request row (`none`) from a row with no remaining candidates (`some` with an empty row).

Use `solveWith` for a witness and `diagnose` to explain failures. The diagnostic checks row indices first. It returns `.assigned` with a complete solution, `.impossible` when the original design has no solution, or `.conflict` with a nonempty sublist of requests. The original rows remain in place throughout the check.

`diagnose_sound` proves that every proper sublist of the reported conflict admits a solution. A separate conflict elsewhere in the request list can still prevent a solution. Diagnosis may rerun the search once per request.

## Minimize the cost of unmet preferences
%%%
tag := "modeling-minimize-the-cost-of-unmet-preferences"
%%%

Keep green off marker 0. Using green on marker 1 costs eight points and using it on marker 2 costs three. With three distinct colors, the cheapest assignment puts green on marker 2.

Import `Gamelib.Verification.Repair.Rows`.

```lean
namespace ModelingExamples.MinimizeTheCostOfUnmetPreferences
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
end ModelingExamples.MinimizeTheCostOfUnmetPreferences
```

Pass required requests first, then preferences. An invalid row in either list takes precedence over infeasibility. Use `diagnose` on the required requests to investigate an `.impossible` result.

`repair_sound` proves that the assignment satisfies every required request and minimizes the sum of penalties over all such assignments. The result lists unmet preferences in input order. Each occurrence contributes its own cost, including duplicates. A zero-cost preference can still appear on the list.

Use `repairWithin` to set an inclusive cost limit. The theorem `repairWithin_iff` characterizes success by valid indices and the existence of an assignment within budget. The theorem `repairWithin_valid` proves that the returned assignment minimizes cost among all assignments that meet the requirements.

The unbounded search first tries to satisfy every request. If that fails, it splits each affected row into candidates that satisfy the next preference and candidates that violate it. It explores the satisfying group first and skips branches that cannot lower the best cost. Ties favor the first solution found. Repeated preferences still count toward the total, but each complete assignment belongs to only one branch at each split. The search can still take exponential time as the number of rows grows.

# Related guides
%%%
tag := "modeling-related-guides"
%%%

## {ref "systems"}[Checking interacting systems]
%%%
tag := "modeling-ref-systemschecking-interacting-systems"
%%%

- <a name="check-a-complete-feedback-recording"></a>{ref "systems-check-a-complete-feedback-recording"}[Check a complete feedback recording]
- <a name="assign-each-cue-to-one-trigger"></a>{ref "systems-assign-each-cue-to-one-trigger"}[Assign each cue to one trigger]
- <a name="synchronize-ui-sound-and-effects"></a>{ref "systems-synchronize-ui-sound-and-effects"}[Synchronize UI, sound and effects]

## {ref "planning"}[Planning routes and AI behavior]
%%%
tag := "modeling-ref-planningplanning-routes-and-ai-behavior"
%%%

- <a name="find-a-reachable-goal"></a>{ref "planning-find-a-reachable-goal"}[Find a reachable goal]
- <a name="find-the-cheapest-action-sequence"></a>{ref "planning-find-the-cheapest-action-sequence"}[Find the cheapest action sequence]
- <a name="minimize-energy-under-a-deadline"></a>{ref "planning-minimize-energy-under-a-deadline"}[Minimize energy under a deadline]
- <a name="compare-time-and-energy-across-deadlines"></a>{ref "planning-compare-time-and-energy-across-deadlines"}[Compare time and energy across deadlines]
- <a name="resume-or-interrupt-a-running-behavior"></a>{ref "planning-resume-or-interrupt-a-running-behavior"}[Resume or interrupt a running behavior]
- <a name="detect-a-routine-that-keeps-running"></a>{ref "planning-detect-a-routine-that-keeps-running"}[Detect a routine that keeps running]
- <a name="query-a-distant-tick"></a>{ref "planning-query-a-distant-tick"}[Query a distant tick]
- <a name="find-the-maximum-reachable-value"></a>{ref "planning-find-the-maximum-reachable-value"}[Find the maximum reachable value]
- <a name="check-for-an-escape-from-every-reachable-state"></a>{ref "planning-check-for-an-escape-from-every-reachable-state"}[Check for an escape from every reachable state]
- <a name="find-the-longest-return-to-a-goal"></a>{ref "planning-find-the-longest-return-to-a-goal"}[Find the longest return to a goal]

## {ref "economy"}[Economy and production]
%%%
tag := "modeling-ref-economyeconomy-and-production"
%%%

- <a name="sum-production-and-consumption-over-many-cycles"></a>{ref "economy-sum-production-and-consumption-over-many-cycles"}[Sum production and consumption over many cycles]
- <a name="size-a-reserve-for-repeated-production"></a>{ref "economy-size-a-reserve-for-repeated-production"}[Size a reserve for repeated production]
- <a name="find-the-first-inventory-shortage"></a>{ref "economy-find-the-first-inventory-shortage"}[Find the first inventory shortage]

## {ref "assets"}[Character assets and assembly]
%%%
tag := "modeling-ref-assetscharacter-assets-and-assembly"
%%%

- <a name="require-exactly-one-matching-accessory"></a>{ref "assets-require-exactly-one-matching-accessory"}[Require exactly one matching accessory]
- <a name="check-a-character-and-its-mounted-assets"></a>{ref "assets-check-a-character-and-its-mounted-assets"}[Check a character and its mounted assets]
- <a name="compare-mounted-assets"></a>{ref "assets-compare-mounted-assets"}[Compare mounted assets]
- <a name="select-compatible-assets-from-a-catalog"></a>{ref "assets-select-compatible-assets-from-a-catalog"}[Select compatible assets from a catalog]
- <a name="identify-conflicting-asset-rules"></a>{ref "assets-identify-conflicting-asset-rules"}[Identify conflicting asset rules]
- <a name="assemble-nested-assets"></a>{ref "assets-assemble-nested-assets"}[Assemble nested assets]
- <a name="check-a-supplied-assembly-against-the-plan"></a>{ref "assets-check-a-supplied-assembly-against-the-plan"}[Check a supplied assembly against the plan]
- <a name="rebuild-a-costume-after-a-rule-change"></a>{ref "assets-rebuild-a-costume-after-a-rule-change"}[Rebuild a costume after a rule change]

## {ref "audio"}[Audio and channel scheduling]
%%%
tag := "modeling-ref-audioaudio-and-channel-scheduling"
%%%

- <a name="limit-overlapping-sounds-and-effects"></a>{ref "audio-limit-overlapping-sounds-and-effects"}[Limit overlapping sounds and effects]
- <a name="simulate-voice-stealing-on-an-audio-bus"></a>{ref "audio-simulate-voice-stealing-on-an-audio-bus"}[Simulate voice stealing on an audio bus]
- <a name="guarantee-a-minimum-playback-time"></a>{ref "audio-guarantee-a-minimum-playback-time"}[Guarantee a minimum playback time]
- <a name="choose-effects-under-a-shared-budget"></a>{ref "audio-choose-effects-under-a-shared-budget"}[Choose effects under a shared budget]
- <a name="schedule-uninterrupted-clips-on-one-channel"></a>{ref "audio-schedule-uninterrupted-clips-on-one-channel"}[Schedule uninterrupted clips on one channel]
- <a name="play-every-clip-with-the-fewest-channels"></a>{ref "audio-play-every-clip-with-the-fewest-channels"}[Play every clip with the fewest channels]
- <a name="route-clips-to-eligible-channels"></a>{ref "audio-route-clips-to-eligible-channels"}[Route clips to eligible channels]
- <a name="keep-channel-changes-within-budget"></a>{ref "audio-keep-channel-changes-within-budget"}[Keep channel changes within budget]

## {ref "text"}[Localization and captions]
%%%
tag := "modeling-ref-textlocalization-and-captions"
%%%

- <a name="check-translations-and-display-budgets"></a>{ref "text-check-translations-and-display-budgets"}[Check translations and display budgets]
- <a name="fit-translated-dialogue-into-a-text-box"></a>{ref "text-fit-translated-dialogue-into-a-text-box"}[Fit translated dialogue into a text box]
- <a name="size-one-dialogue-box-for-several-translations"></a>{ref "text-size-one-dialogue-box-for-several-translations"}[Size one dialogue box for several translations]
- <a name="check-captions-against-audible-playback"></a>{ref "text-check-captions-against-audible-playback"}[Check captions against audible playback]
- <a name="size-a-panel-for-overlapping-captions"></a>{ref "text-size-a-panel-for-overlapping-captions"}[Size a panel for overlapping captions]
- <a name="share-a-caption-panel-across-locales"></a>{ref "text-share-a-caption-panel-across-locales"}[Share a caption panel across locales]
