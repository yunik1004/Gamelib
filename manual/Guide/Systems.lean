import VersoManual
import Gamelib.AI.Belief
import Gamelib.AI.TeamLearning
import Gamelib.Interaction.Contrast
import Gamelib.Interaction.Feedback
import Gamelib.Interaction.LightLayer
import Gamelib.Interaction.Palette
import Gamelib.Interaction.SRGB
import Gamelib.Interaction.TextFade
import Gamelib.Logic.Bands.Diff
import Gamelib.Logic.Leaderboard
import Gamelib.Logic.RankRewards
import Gamelib.Logic.Unlock
import Gamelib.Presentation.Attribution
import Gamelib.Presentation.Attribution.Basic
import Gamelib.Presentation.Attribution.Cost
import Gamelib.Presentation.Attribution.Diagnosis
import Gamelib.Presentation.Attribution.Labeled
import Gamelib.Presentation.Attribution.Slack
import Gamelib.Presentation.CueCompletion
import Gamelib.Presentation.CueConflict
import Gamelib.Presentation.CueIndex
import Gamelib.Presentation.CuePool
import Gamelib.Presentation.CuePricing
import Gamelib.Presentation.Feedback
import Gamelib.Presentation.Lifecycle
import Gamelib.Presentation.Markers.Seek
import Gamelib.Presentation.Playback
import Gamelib.Presentation.RemoteView
import Gamelib.Simulation.Checkpoint
import Gamelib.Simulation.Claims
import Gamelib.Simulation.Combat
import Gamelib.Simulation.Combat.Feedback
import Gamelib.Simulation.Combat.Sequence
import Gamelib.Simulation.CurrencyNetwork
import Gamelib.Simulation.MarketConvergence
import Gamelib.Simulation.MarketDynamics
import Gamelib.Simulation.EconomyStability
import Gamelib.Simulation.LagCompensation
import Gamelib.Simulation.Matchmaking
import Gamelib.Simulation.MetaDynamics
import Gamelib.Simulation.Milestone
import Gamelib.Simulation.Outbox
import Gamelib.Simulation.Population
import Gamelib.Simulation.Prediction.Recovery
import Gamelib.Simulation.Prediction.Snapshot
import Gamelib.Simulation.ReceiptBook
import Gamelib.Simulation.Recording
import Gamelib.Simulation.Season
import Gamelib.Simulation.StackBag.Pickup
import Gamelib.Simulation.Standing
import Gamelib.Simulation.StandingIndex
import Gamelib.Simulation.StrategyPopulation
import Gamelib.Simulation.StrategyConvergence
import Gamelib.Simulation.StreamRecovery
import Gamelib.Time.Schedule.Quota
import Gamelib.Time.TimeTrial
import Gamelib.Time.TrialClock
import Gamelib.Verification.Branch
import Gamelib.Verification.Checkpoint
import Gamelib.Verification.CueWindow
import Gamelib.Verification.Cues
import Gamelib.Verification.DialogueReward
import Gamelib.Verification.FlowRoute.Search
import Gamelib.Verification.Matching.Minimum
import Gamelib.Verification.Matching.Pairs
import Gamelib.Verification.Matching.Solve
import Gamelib.Verification.Migration
import Gamelib.Verification.Mounts.Slots
import Gamelib.Verification.Save
import Gamelib.Verification.Save.Batch
import Gamelib.Verification.Save.Conversion
import Gamelib.Verification.Save.Envelope
import Gamelib.Verification.Save.Recovery
import Gamelib.Verification.Save.Slots
import Gamelib.Verification.Save.Index
import Gamelib.Verification.Save.Storage
import Gamelib.Verification.Save.Upgrade
import Gamelib.Verification.Save.UpgradeSearch
import Gamelib.Verification.Search
import Gamelib.Verification.Search.Trace
import Gamelib.Verification.TableAudit
import Gamelib.Verification.Temporal

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Checking interacting systems" =>
%%%
tag := "systems"
%%%

# Replay and save data
%%%
tag := "systems-replay-and-save-data"
%%%

## Replay a failing input
%%%
tag := "systems-replay-a-failing-input"
%%%

Suppose a counter can reach three but the display can show at most one. Search for the shortest input that violates the display constraint.

Import `Gamelib.Verification.Search.Trace`.

```lean
namespace SystemsExamples.ReplayAFailingInput
open Gamelib

def counter : Gamelib.System Nat Bool Unit :=
  ⟨0, fun n inc => some ⟨if inc then min 3 (n+1) else n, []⟩⟩

def display : Check Nat := ⟨"display capacity", (· ≤ 1)⟩
def failure := counter.violation [false, true] 3 [display]

#guard failure.map Trace.actions == some [true, true]
#guard (counter.replay [true, true]).map Change.state == some 2
#guard Check.failures [display] 2 == ["display capacity"]
end SystemsExamples.ReplayAFailingInput
```

Use `Check.on` to apply a rule to a field of a larger state and `Check.when` to restrict it to a mode. Use `Check.solution` to find a state that passes every rule. With `Check.inconsistent_iff`, a failed search proves inconsistency over the supplied domain. Include every legal state if you need a global conclusion.

For systems that share actions, `left.sync right` accepts an action only when both sides accept it. Signals from the left precede signals from the right. Use `left.disagreement right actions limit` to find an accepted prefix followed by an action that only one side accepts. The limit counts the prefix. Use `System.breach` to get a failing input sequence and the first failed contract on an accepted run.

### Scope and cost
%%%
tag := "systems-scope-and-cost"
%%%

`System.counterexample` checks the initial state, then successful runs in order of increasing length. Ties follow the order of the supplied actions. Distinct histories survive even if they end in the same state. With two always-available actions, length 20 alone yields 1,048,576 traces. Prefer a small bound for event histories. For a finite state graph, use `Transitions.audit` to check reachability without enumerating histories.

- `counterexample_sound` proves that replay reproduces the outcome and the predicate fails.
- `safe_replay` proves that a clean search covers every successful replay within the bound over the given actions. Rejected actions lie outside that guarantee.

## Count one hit per target during a sword swing
%%%
tag := "systems-combat-hits"
%%%

A swing takes two ticks to start. The blade can hit on ticks 2, 3 and 4. Recovery takes ticks 5 and 6. The player can cancel on ticks 3 or 4. A cancel takes effect before contact on the same tick.

Import `Gamelib.Simulation.Combat`.

```lean
namespace SystemsExamples.CombatHits
open Gamelib Gamelib.Combat

def swing : Action :=
  { startup := 2, active := 3, recovery := 2, cancels := [{start := 3, stop := 5}] }

def blade : Rect := ⟨1,2,3,1⟩
def pair (tick : Nat) (target : String) (x : Nat) : Timed Nat (Contact String) :=
  ⟨tick,target,blade,⟨x,2,1,1⟩⟩

def samples :=
  [pair 4 "guard" 2, pair 2 "scout" 4, pair 2 "guard" 3,
   pair 3 "scout" 3, pair 5 "archer" 2]

#guard swing.phase 2 == .active
#guard swing.phase 5 == .recovery
#guard swing.phase 7 == .done
#guard swing.hits samples == [pair 2 "guard" 3, pair 3 "scout" 3]
#guard swing.hits samples (some 3) == [pair 2 "guard" 3]
#guard !swing.canCancel 2
#guard swing.hits samples (some 2) == swing.hits samples
end SystemsExamples.CombatHits
```

Supply one {name Gamelib.Combat.Contact}`Contact` per candidate hitbox and hurtbox pair in a common grid. At tick 2, the scout touches the blade’s right edge at x = 4. The two boxes share no cell until tick 3. The guard overlaps twice. {name Gamelib.Combat.Action.hits}`Action.hits` keeps the tick 2 sample even though tick 4 appears first in the recording. At equal ticks, input order breaks ties.

Use one call per swing with ticks relative to its start. A new swing can hit the same target again. The check covers the supplied samples and skips motion between them. {name Gamelib.Combat.Action.canCancel}`canCancel` tests whether a request falls inside a cancel window before the action ends. An invalid request leaves the swing unchanged. {name Gamelib.Combat.Action.hits_of_valid_cancel}`hits_of_valid_cancel` proves that a valid request keeps the prefix of the uncancelled hit list strictly before the cancel tick. It drops every hit on that tick, including ties.

## Update the HUD and schedule three cues for each hit
%%%
tag := "systems-combat-feedback"
%%%

A sword hit adds one to the combo counter, starts a flinch animation and shows sparks. The impact sound follows one tick later. Bind all three assets once and use the same {ref "systems-combat-hits"}[hit selection] for the counter and the cues.

Import `Gamelib.Simulation.Combat.Feedback`.

```lean
namespace SystemsExamples.CombatFeedback
open Gamelib Gamelib.Combat

inductive Channel where
  | animation | effect | audio
  deriving DecidableEq

def assets : Catalog String Channel :=
  ⟨[("flinch",[.animation]),("sparks",[.effect]),("impact",[.audio])]⟩

def response : HitFeedback assets String Nat where
  update combo _ := combo + 1
  responses _ :=
    [.on .animation {id := "flinch"},.on .effect {id := "sparks"},.on .audio {id := "impact"} 1]

def swing : Action :=
  { startup := 2, active := 3, recovery := 2, cancels := [{start := 3, stop := 5}] }
def touch (t : Nat) (target : String) : Timed Nat (Contact String) :=
  ⟨t,target,⟨1,2,3,1⟩,⟨2,2,1,1⟩⟩
def samples := [touch 2 "guard",touch 2 "guard",touch 3 "scout"]
def full := swing.feedback samples response 4
#guard full.state == 6
#guard full.hud == [⟨2,"guard",5⟩,⟨3,"scout",6⟩]

def stopped := swing.feedback samples response 4 (some 3)
#guard stopped.hud == [⟨2,"guard",5⟩]
#guard stopped.cues ==
  [⟨2,"guard",.animation,"flinch"⟩,⟨2,"guard",.effect,"sparks"⟩,⟨3,"guard",.audio,"impact"⟩]

def first := stopped.atStart 10 "swing-1"
def nextSwing := (swing.feedback samples response first.state).atStart 13 "swing-2"
#guard first.hud == [⟨12,("swing-1","guard"),5⟩]
#guard nextSwing.hud == [⟨15,("swing-2","guard"),6⟩,⟨16,("swing-2","scout"),7⟩]
#guard (first.cues ++ nextSwing.cues).filter (fun c => c.event.channel == .audio) ==
  [⟨13,("swing-1","guard"),.audio,"impact"⟩,⟨16,("swing-2","guard"),.audio,"impact"⟩,
   ⟨17,("swing-2","scout"),.audio,"impact"⟩]
end SystemsExamples.CombatFeedback
```

{name Gamelib.Combat.Response.on}`Response.on` requires a reference for the chosen channel. Putting `"impact"` on the animation channel would fail the binding check. Use a slot from {name Gamelib.Catalog.bindSlots}`Catalog.bindSlots` for assets chosen at runtime.

{name Gamelib.Combat.Action.feedback}`Action.feedback` updates the HUD once for the guard despite the repeated contact. Canceling on tick 3 prevents the scout’s hit. The guard’s sound remains scheduled for tick 3. Cues at the same tick follow hit order, then declaration order. Each cue uses the target as its cause within this swing.

Use {name Gamelib.Combat.HitReport.atStart}`HitReport.atStart` to add the start tick to both timelines and pair each target with a unique activation ID. The guard takes another hit on tick 15. Pass the first swing’s final counter into the second swing to continue the combo. Here the first swing’s last sound precedes the next swing’s first cue. If cue times overlap, use {name Gamelib.TimeOrder.sort}`TimeOrder.sort` with `Timed.atTime` on the combined list.

Overlapping actions can change the HUD in different ways. A sweep adds one point per hit. A second attack triples the current score. Starting from one point, the guard takes the first hit on tick 12. The second attack lands on tick 13, before the sweep hits the scout on tick 14.

Import `Gamelib.Simulation.Combat.Sequence`.

```lean
namespace SystemsExamples.OverlappingHits
open Gamelib Gamelib.Combat

def sounds : Catalog String String := ⟨[("clang",["audio"])]⟩
def contact (tick : Nat) (name : String) : Timed Nat (Contact String) :=
  ⟨tick,name,⟨0,0,3,2⟩,⟨2,1,1,1⟩⟩
def sweep : Activation sounds String Nat where
  start := 10
  action := {startup := 2, active := 3, recovery := 2}
  samples := [contact 2 "guard",contact 4 "scout"]
  binding :=
    { update := fun score _ => score + 1
      responses := fun _ => [.on "audio" {id := "clang"} 1] }
def triple : Activation sounds String Nat where
  start := 11
  action := sweep.action
  samples := [contact 2 "guard"]
  binding := {update := fun score _ => score * 3}

def result := Activation.feedback [sweep,triple] 1
#guard result.hud ==
  [⟨12,(0,"guard"),2⟩,⟨13,(1,"guard"),6⟩,⟨14,(0,"scout"),7⟩]
#guard result.state == 7
#guard result.cues == [⟨13,(0,"guard"),"audio","clang"⟩,⟨15,(0,"scout"),"audio","clang"⟩]
end SystemsExamples.OverlappingHits
```

{name Gamelib.Combat.Activation.feedback}`Activation.feedback` orders hits on the shared clock before applying any score updates. Finishing the sweep first would give nine points. Each action keeps its own cancellation rules and passes relative ticks to its callbacks. The first number in each cause is the action’s zero-based list position. At the same tick, hits follow that list order and then the order of contact samples. Delayed cues with the same due tick follow hit order and then response order.

## Find a stale equipment icon
%%%
tag := "systems-find-stale-equipment"
%%%

Removing the lamp clears the character's hand but leaves its icon on the HUD.
Both slots should be empty. Use {name Gamelib.Assembly.findSlotIssue}`Assembly.findSlotIssue`
to find a shortest sequence of inputs that exposes the stale icon.

Import `Gamelib.Verification.Mounts.Slots`.

```lean
namespace SystemsExamples.StaleEquipment
open Gamelib

inductive Input where
  | equip | remove
  deriving DecidableEq

structure Gear where
  equipped : Bool := false
  icon : Bool := false
  deriving DecidableEq, Hashable

def game : Gamelib.System Gear Input Unit where
  initial := {}
  step s
    | .equip => some ⟨⟨true,true⟩,[]⟩
    | .remove => some ⟨{s with equipped := false},[]⟩

def parts (s : Gear) : Assembly String String Unit :=
  [⟨⟨"hero","",()⟩,if s.equipped then [⟨"hand","lamp"⟩] else []⟩,
   ⟨⟨"hud","",()⟩,if s.icon then [⟨"hand","lamp-icon"⟩] else []⟩,
   ⟨⟨"lamp","",()⟩,[]⟩,⟨⟨"lamp-icon","",()⟩,[]⟩]

def requirements (s : Gear) : List (SlotExpectation String String String) :=
  [⟨⟨"hero",[]⟩,"hand",if s.equipped then some "lamp" else none⟩,
   ⟨⟨"hud",[]⟩,"hand",if s.equipped then some "lamp-icon" else none⟩]

def search := Assembly.findSlotIssue parts Asset.id requirements game [.equip,.remove]
#guard search 1 == .cutoff
#guard search 2 == .found [.equip,.remove] ⟨false,true⟩
  (⟨⟨"hud",[]⟩,"hand",none⟩,.mismatch 1 none (some "lamp-icon"))

def stale : Gear := ⟨false,true⟩
#guard (parts stale).index.firstSlotFailure? Asset.id (requirements stale) ==
  (search 2).diagnostic

example (limit : Nat) :
    Assembly.Index.findSlotIssue (fun s => (parts s).index) Asset.id requirements game
      [.equip,.remove] limit = search limit :=
  Assembly.index_findSlotIssue parts Asset.id requirements game [.equip,.remove] limit
end SystemsExamples.StaleEquipment
```

The search checks the opening state and explores paths up to the inclusive limit.
It stops early if it finds a failure or exhausts the reachable states for the supplied inputs.
One input leaves the search at `.cutoff`. With two inputs, the first requirement
passes and the second fails. Index 1 identifies the HUD requirement in the final
state. The report includes the parent path, slot, expected absence and actual icon ID.
A missing parent or dangling link yields `.broken` even when the slot should be empty.

{name Gamelib.Assembly.findSlotIssue_sound}`Assembly.findSlotIssue_sound` proves
shortest length among the supplied inputs.
{name Gamelib.Assembly.findSlotIssue_found}`Assembly.findSlotIssue_found` ties the
diagnostic to the first failed requirement at the replay endpoint.
With coverage of every accepted input, `.unreachable` establishes that all
reachable states pass, as in {name Gamelib.Assembly.slots_of_unreachable}`Assembly.slots_of_unreachable`.
A `.cutoff` excludes failures only through the limit for the supplied inputs.
An `.invalidCertificate` result gives no guarantee about the slots.
Slot lookup uses the first matching declaration. Check duplicate slots and cycles separately.

For many slot checks, build `parts.index` once and call
{name Gamelib.Assembly.Index.firstSlotFailure?}`Index.firstSlotFailure?` on the result.
Pass a state-to-index function to {name Gamelib.Assembly.Index.findSlotIssue}`Index.findSlotIssue`.
Rebuild the index when IDs, links or declaration order change. If only the payload
changes, apply the same edit with {name Gamelib.Assembly.Index.mapContent}`Index.mapContent`.
An old index can hide a new color or model mismatch.
{name Gamelib.Assembly.index_findSlotIssue}`Assembly.index_findSlotIssue` proves that indexing
each state's assembly preserves the entire report, including the choice between equally short paths.

## Restore a checkpoint without resetting the timer
%%%
tag := "systems-partial-checkpoint"
%%%

A runner reaches a gate on tick 2, advances one more step and falls. The retry costs three ticks. The runner returns to position 2 with six ticks on the clock.

Import `Gamelib.Simulation.Checkpoint`.

```lean
namespace SystemsExamples.RetryClock
open Gamelib

inductive Input where
  | advance | gate | fall

def cost : Input → Nat
  | .fall => 3
  | _ => 1

def course : Gamelib.System (Nat × Nat) Input Input where
  initial := (0,0)
  step s a := some ⟨(s.1 + 1, s.2 + cost a), [a]⟩

def mode (_ : Nat × Nat) (a : Input) (_ : Change (Nat × Nat) Input) : Checkpoint.Mode :=
  match a with
  | .advance => .keep
  | .gate => .save
  | .fall => .retry

def checkpoint : Checkpoint (Nat × Nat) Nat := .first
def race := checkpoint.system course mode

#guard (race.replay [.advance,.gate,.advance,.fall]).map Change.state == some ((2,6),2)
#guard (race.replay [.advance,.fall]).map Change.state == some ((0,4),0)
#guard (race.replay [.gate,.gate,.fall]).map Change.state != some ((2,2),2)

example {xs : List Input} {out : Change ((Nat × Nat) × Nat) Input}
    (h : race.replay xs = some out) :
    out.state.1.2 = xs.foldl (fun t a => t + cost a) 0 := by
  apply checkpoint.run_record course mode Prod.snd (fun t a => t + cost a)
    (by intros; rfl) _ (x := race.initial) h
  intro s a c step
  simp [course] at step
  subst c
  rfl
end SystemsExamples.RetryClock
```

{name Gamelib.Checkpoint.system}`Checkpoint.system` pairs the live state with the latest saved data. The opening position is the first checkpoint. A gate stores the position after the step. A fall restores the saved position into the state after the fall penalty. Rejected inputs cannot change the checkpoint. Accepted inputs keep the original signals.

{name Gamelib.Checkpoint.first}`Checkpoint.first` saves the first component of a pair. For a custom state, supply a capture function and a restore function that takes the live state and saved data. Keep spent lives, claimed rewards or elapsed time outside the restored fields when the design requires them to persist.

{name Gamelib.Checkpoint.run_record}`Checkpoint.run_record` proves the timer formula for every accepted input sequence. The proof needs two facts. Restoring a checkpoint leaves the timer untouched, and each accepted step adds the input cost. {name Gamelib.Checkpoint.saved_origin}`Checkpoint.saved_origin` characterizes where a reachable checkpoint can come from.

## Find a retry that refunds elapsed time
%%%
tag := "systems-checkpoint-diagnosis"
%%%

Crossing a gate takes one tick and saves the new position. A retry costs three ticks. The faulty restore resets the clock only after the player has crossed a gate, so retrying from the start misses the bug.

Import `Gamelib.Verification.Checkpoint`.

```lean
namespace SystemsExamples.RetryAudit
open Gamelib

def course : Gamelib.System (Nat × Nat) Bool Unit where
  initial := (0,0)
  step s gate := some ⟨(s.1 + 1, s.2 + (if gate then 1 else 3)),[]⟩

def mode (_ : Nat × Nat) (gate : Bool) (_ : Change (Nat × Nat) Unit) : Checkpoint.Mode :=
  if gate then .save else .retry

def faulty : Checkpoint (Nat × Nat) Nat :=
  ⟨Prod.fst,fun live saved => (saved, if saved == 0 then live.2 else 0)⟩

#guard faulty.findFailure Prod.snd course mode [true,false] 1 == .cutoff
#guard faulty.findFailure Prod.snd course mode [true,false] 2 == .found [true,false]
#guard faulty.diagnose Prod.snd course mode [true,false] == some [.retained 4 0]

def fixed : Checkpoint (Nat × Nat) Nat := .first
#guard fixed.diagnose Prod.snd course mode [true,false] == some []

end SystemsExamples.RetryAudit
```

{name Gamelib.Checkpoint.findFailure}`Checkpoint.findFailure` counts the retry in the depth limit. The shortest failure here takes two inputs. The clock should read four ticks after the penalty, but the restore returns zero.

{name Gamelib.Checkpoint.diagnose}`Checkpoint.diagnose` checks the last input. Rejection anywhere returns `none`. An empty trace, a non-retry or a successful check returns `some []`. To collect every mismatch, replay the trace with {name Gamelib.Checkpoint.audit}`Checkpoint.audit`. It replaces game signals with diagnostics and preserves the final state and rejection behavior.

An `.unreachable` result covers the supplied inputs. If they include every enabled input at each reachable state, {name Gamelib.Checkpoint.findFailure_clear}`Checkpoint.findFailure_clear` proves that every reachable retry restores the saved fields and preserves the selected live fields. Neither `.cutoff` nor `.invalidCertificate` establishes that guarantee.

## Prove a timer formula through a search limit
%%%
tag := "systems-checkpoint-record"
%%%

The timer grows on every step, so the search cannot visit every state. A cutoff at three inputs still lets us prove the timer formula for every accepted trace of length at most three, including the last retry.

Import `Gamelib.Verification.Checkpoint`.

```lean
namespace SystemsExamples.RetryTimer
open Gamelib

def tick (t : Nat) (gate : Bool) := t + (if gate then 1 else 3)

def course : Gamelib.System (Nat × Nat) Bool Unit where
  initial := (0,0)
  step s gate := some ⟨(s.1 + 1, tick s.2 gate),[]⟩

def mode (_ : Nat × Nat) (gate : Bool) (_ : Change (Nat × Nat) Unit) : Checkpoint.Mode :=
  if gate then .save else .retry

def fixed : Checkpoint (Nat × Nat) Nat := .first

#guard fixed.findFailure Prod.snd course mode [true,false] 3 == .cutoff

example {path : List Bool} (short : path.length ≤ 3)
    {out : Change ((Nat × Nat) × Nat) Unit}
    (run : (fixed.system course mode).replay path = some out) :
    out.state.1.2 = path.foldl tick 0 := by
  apply fixed.findFailure_record Prod.snd course mode (actions := [true,false])
    (limit := 3) _ _ tick _ run
  · rw [show fixed.findFailure Prod.snd course mode [true,false] 3 = .cutoff by native_decide]
    exact short
  · intro a _
    cases a <;> simp
  · intro s a c _ step
    simp [course] at step
    subst c
    rfl

end SystemsExamples.RetryTimer
```

{name Gamelib.Checkpoint.findFailure_record}`Checkpoint.findFailure_record` combines two checks. Each accepted game step charges the specified time, and restoring a checkpoint preserves that charge. Every input in the trace must belong to the search list. Other inputs may exist in the game.

{name Gamelib.RouteResult.ExcludesThrough}`RouteResult.ExcludesThrough` gives the usable length bound. An unreachable result covers all lengths. A shortest failure at length four covers lengths zero through three. A cutoff at three covers those same lengths. An invalid certificate supplies no bound.

For a system without checkpoints, {name Gamelib.System.run_record}`System.run_record` lets you prove the update rule at each step using the preceding inputs and their endpoint.

## Save a time trial after the final lap
%%%
tag := "systems-save-a-time-trial-after-the-final-lap"
%%%

A two-lap course requires the bridge and the tunnel in that order. The driver crosses the finish line before reaching the tunnel. The HUD still points to the tunnel, and the clock keeps running.

Import `Gamelib.Time.TimeTrial`.

```lean
namespace SystemsExamples.SaveATimeTrialAfterTheFinalLap
open Gamelib TimeTrial

inductive Gate where
  | bridge | tunnel
  deriving DecidableEq

def course : TimeTrial Gate := { gates := [.bridge,.tunnel], laps := 2 }
def old : Records := { lap := some 5, total := some 10 }

def missed : List (Crossing Gate) :=
  [⟨2,.gate .bridge⟩,⟨1,.finish⟩]
def rest : List (Crossing Gate) :=
  [⟨2,.gate .tunnel⟩,⟨2,.finish⟩,
   ⟨1,.gate .bridge⟩,⟨2,.gate .tunnel⟩,⟨1,.finish⟩]

#guard (course.run missed).next == some (.gate .tunnel)
#guard (course.finish old missed).isNone
#guard (course.run missed).resume rest == course.run (missed ++ rest)

def result := course.finish old (missed ++ rest)
#guard result.any fun r =>
  r.laps == [7,4] && r.total == 11 && r.delta == some 1 &&
    r.updated == ⟨some 4,some 10⟩
#guard course.finish old (missed ++ rest ++ [⟨10,.finish⟩]) == result
end SystemsExamples.SaveATimeTrialAfterTheFinalLap
```

Each crossing carries the active ticks since the preceding crossing or the start. Exclude paused time before submitting the event. Zero ticks allow simultaneous crossings in input order. Each event advances at most one mark, even when a route repeats a gate. Use a positive lap count. A course with no gates requires only a finish crossing per lap.

Use `State.resume` to continue from a saved state. `TimeTrial.run_append` proves that resuming after any prefix gives the same state as replaying the entire log. `TimeTrial.done_iff` requires the complete route as an ordered subsequence. `TimeTrial.frozen` proves that later crossings cannot change a completed run.

Save `Result.updated` for the course only when `finish` returns a result. The lap times add up to the elapsed ticks at the first valid finish of the last lap. The second lap improves the best lap by one tick, but the total is one tick slower than the old record. `delta` compares totals against the previous record. Negative values mean faster, zero means a tie, and `none` means there was no prior total. The caller chooses which saved records belong to this course.

## Read time trials from wall timestamps
%%%
tag := "systems-read-time-trials-from-wall-timestamps"
%%%

Start the trial at tick 10. Two overlapping pauses cover ticks 12 through 17. The checkpoint at 12 does not count. The same checkpoint at 18 counts, and the finish at 21 gives five active ticks.

Import `Gamelib.Time.TrialClock`.

```lean
namespace SystemsExamples.ReadTimeTrialsFromWallTimestamps
open Gamelib TimeTrial

def course : TimeTrial String := { gates := ["bridge"] }
def index := (PausePlan.prepare [⟨15,18,by decide⟩,⟨12,16,by decide⟩]).index

def first : Timeline Nat (Mark String) := [⟨12,.gate "bridge"⟩,⟨16,.finish⟩]
def rest : Timeline Nat (Mark String) := [⟨18,.gate "bridge"⟩,⟨21,.finish⟩]

def checkpoint := (course.beginAt 10).read index first
#guard checkpoint.toOption.any fun c =>
  c.state.elapsed == 2 && c.state.next == some (.gate "bridge")

def finalClock := checkpoint.bind fun c => c.read index rest
#guard finalClock.toOption.any fun c =>
  c.wall == 21 && (c.result {}).map Result.total == some 5

private def checkResult1 : Bool :=
  (course.beginAt 10).read index (first ++ [⟨14,.finish⟩]) matches
    .error ⟨16,14⟩
#guard checkResult1
end SystemsExamples.ReadTimeTrialsFromWallTimestamps
```

Use absolute timestamps for both the pause schedule and the log. Each pause includes its start and excludes its end. A paused mark contributes no route progress. The clock still counts the active ticks leading up to it. Simultaneous marks retain input order. Before the final finish, a timestamp earlier than the last reading returns `Rewind` with the previous and received timestamps. The clock ignores all input after the finish.

Keep the `TrialClock` in memory between batches and reuse the same schedule. `TrialClock.read_append` proves that splitting a log preserves both success and failure. `TrialClock.done_iff` checks route completion against the unpaused marks. `TrialClock.result_total` proves that the saved total equals the difference between the active clock readings at the start and finish.

## Verify a saved time trial against its log
%%%
tag := "systems-verify-a-saved-time-trial-against-its-log"
%%%

A saved run claims two three-tick laps. The total agrees with the race clock, but the crossings show laps of two and four ticks. Compare each split before updating personal records.

Import `Gamelib.Time.TrialClock`.

```lean
namespace SystemsExamples.VerifyASavedTimeTrialAgainstItsLog
open Gamelib TimeTrial

def course : TimeTrial String := { gates := ["bridge"], laps := 2 }
def start := course.beginAt 10
def index := (PausePlan.prepare [⟨13,15,by decide⟩]).index
def first : Timeline Nat (Mark String) := [⟨11,.gate "bridge"⟩,⟨12,.finish⟩]
def rest : Timeline Nat (Mark String) := [⟨16,.gate "bridge"⟩,⟨18,.finish⟩]

def saved : TrialClock.Snapshot := ⟨12,2,0,[2]⟩
#guard (start.read index first).toOption.map TrialClock.snapshot == some saved
#guard (start.restore index first saved).toOption.any fun clock =>
  (clock.read index rest).toOption.any fun finalClock =>
    (finalClock.result {}).map Result.total == some 6

private def checkResult1 : Bool :=
  start.restore index first {saved with remaining := 0} matches
    .error (.remaining 2 0)
#guard checkResult1
private def checkResult2 : Bool :=
  start.restore index (first ++ rest) ⟨18,0,0,[3,3]⟩ matches
    .error (.lap ⟨0,some 2,some 3⟩)
#guard checkResult2
end SystemsExamples.VerifyASavedTimeTrialAgainstItsLog
```

Store the wall timestamp, the number of remaining marks including finish lines, the ticks in the current lap and the completed lap times in chronological order. `TrialClock.snapshot_injective` proves that these fields distinguish all states reachable from the same starting clock under the same pause plan.

Give `restore` the trusted starting clock, pause index and log up to the save point. It checks the replay for a timestamp reversal, then compares the fields in the order above. The first differing lap has a zero-based index, an expected time and a saved time. A missing side means that list ended. On success, `restore` returns the replayed clock. `TrialClock.restore_resume` proves that continuing from it matches uninterrupted replay.

The snapshot omits course identity and pause history. Keep those with the trusted replay inputs. This check cannot authenticate the log or distinguish different histories that lead to the same state.

## Rank personal bests and display ties
%%%
tag := "systems-rank-personal-bests-and-display-ties"
%%%

Ada and Zoe share first place. The display has room for one player, so it shows Ada first by ID. Zoe still sees her own first-place rank. Sam ranks third because two players scored higher.

Import `Gamelib.Logic.Leaderboard.Basic`.

```lean
namespace SystemsExamples.RankPersonalBestsAndDisplayTies
open Gamelib.Leaderboard

def scores : List (String × Int) :=
  [("Zoe",8), ("Sam",5), ("Ada",10), ("Zoe",10), ("Sam",4)]

#guard rows scores == [⟨"Ada",10,1⟩, ⟨"Zoe",10,1⟩, ⟨"Sam",5,3⟩]
#guard rankSorted (ordered scores) == rows scores
#guard view scores 1 "Zoe" == ⟨[⟨"Ada",10,1⟩],some ⟨"Zoe",10,1⟩⟩
#guard (view scores 0 "Sam").me == some ⟨"Sam",5,3⟩
#guard (view scores 5 "Pat").me == none
end SystemsExamples.RankPersonalBestsAndDisplayTies
```

Pass accepted results for one competition. `best` keeps the largest signed integer score per ID. `ordered` sorts by descending score and then ascending ID. `rows` assigns each player one plus the number of players with strictly higher scores. `view` limits the display by row count, even through a tie, and looks up the requested ID on the full board. `rows_perm` proves that changing submission order preserves the entire board.

If you already have one result per player in best-to-worst order, `rankSorted` assigns ranks in one pass. It preserves the supplied order within each tie. It does not sort, remove repeated IDs or check the order. `Direction.rankSorted_eq` proves the ranks agree with counting strictly better results when the input follows the scoring direction.

## Rank lower times first
%%%
tag := "systems-rank-lower-times-first"
%%%

Pass completed runs to `Leaderboard.lower.rows` in their original units. Lee improves from 13 ticks to 11. Jo never finishes, so the board has no entry for Jo.

Import `Gamelib.Time.TimeTrial`, `Gamelib.Logic.Leaderboard.Basic`.

```lean
namespace SystemsExamples.RankLowerTimesFirst
open Gamelib TimeTrial

def sprint : TimeTrial Unit := { gates := [] }
def runs : List (String × List (Crossing Unit)) :=
  [("Lee",[⟨13,.finish⟩]), ("Jo",[]), ("Kim",[⟨12,.finish⟩]), ("Lee",[⟨11,.finish⟩])]

def results := runs.filterMap fun (id,log) =>
  (sprint.finish {} log).map fun r => (id,r.total)

#guard Leaderboard.lower.rows results == [⟨"Lee",11,1⟩, ⟨"Kim",12,2⟩]
#guard (Leaderboard.lower.view results 1 "Kim").me == some ⟨"Kim",12,2⟩
#guard (Leaderboard.lower.view results 1 "Jo").me == none
end SystemsExamples.RankLowerTimesFirst
```

Use `lower` for times, move counts or penalties and `higher` for points or distances. Both directions keep the submitted value type, including `Nat`, `Int` and `Rat`. The value type needs a linear order with decidable comparisons and equality. Player IDs also need a hash function. Ties use ascending ID order in both directions.

## Reuse a leaderboard across player queries
%%%
tag := "systems-reuse-a-leaderboard-across-player-queries"
%%%

Build an index from accepted scores. Reuse it for personal lookups, pages and the rows around a player. {ref "systems-merge-a-batch-of-new-scores"}[Merge new scores] when more results arrive.

Import `Gamelib.Logic.Leaderboard.Index`.

```lean
namespace SystemsExamples.ReuseALeaderboardAcrossPlayerQueries
open Gamelib.Leaderboard

def scores : List (String × Nat) :=
  [("Ada",10), ("Zoe",10), ("Sam",5), ("Kim",3), ("Ada",8)]
def board := higher.index scores

#guard board.position "Zoe" == some 1
#guard board.lookup "Zoe" == some ⟨"Zoe",10,1⟩
#guard board.page 1 2 == [⟨"Zoe",10,1⟩, ⟨"Sam",5,3⟩]
#guard board.around "Zoe" 1 == some [⟨"Ada",10,1⟩, ⟨"Zoe",10,1⟩, ⟨"Sam",5,3⟩]
#guard board.around "Pat" 1 == none
#guard board.view 1 "Sam" == higher.view scores 1 "Sam"
end SystemsExamples.ReuseALeaderboardAcrossPlayerQueries
```

Zoe shares rank one with Ada and occupies the second row. Use the zero-based `position` to scroll to Zoe. Subtracting one from her rank would select Ada.

`page offset count` returns up to `count` rows with their original ranks. `around player radius` includes the player and up to `radius` neighbors on each side. At an edge it returns a shorter window. A missing player gives `none`. `Index.around_player` proves that the requested player appears at offset `min position radius` in this window.

The index stores the sorted rows in an array and maps player IDs to offsets. `Direction.view_eq` proves that indexed and direct views agree for every limit and player in either scoring direction.

## Include every player tied at a cutoff
%%%
tag := "systems-include-every-player-tied-at-a-cutoff"
%%%

The podium has room for two names. The prize goes to everyone ranked first or second. Three players share second place, so four players qualify.

Import `Gamelib.Logic.Leaderboard.Range`.

```lean
namespace SystemsExamples.IncludeEveryPlayerTiedAtACutoff
open Gamelib.Leaderboard

def scores : List (String × Nat) :=
  [("Zoe",12), ("Ada",10), ("Pat",10), ("Sam",10), ("Kim",8)]
def board := higher.index scores
#guard (board.page 0 2).map Row.player == ["Zoe","Ada"]
#guard (board.ranks 1 2).map Row.player == ["Zoe","Ada","Pat","Sam"]
#guard board.rankCount 1 2 == 4
#guard board.rankCount 3 4 == 0
#guard board.rankOffset 3 == 4
#guard board.ranks 3 4 == []
#guard board.ranks 5 5 == [⟨"Kim",8,5⟩]
end SystemsExamples.IncludeEveryPlayerTiedAtACutoff
```

`ranks lo hi` includes both endpoints and keeps global competition ranks. A reversed interval or a range containing only skipped ranks returns no rows. Both boundaries use binary search. To count qualifiers without copying rows, use `rankCount lo hi`. It subtracts the offset at `lo` from the offset at `hi + 1`. Each offset counts players strictly above that rank in the standings. `Direction.rankCount_eq` proves the count equals the number of rows that pass the same rank filter.

`Direction.ranks_eq` proves that the slice equals filtering the full standings by rank in either scoring direction. `Index.rankOffset_eq` gives the count for any index with nondecreasing ranks.

## Budget rank rewards with ties
%%%
tag := "systems-budget-rank-rewards-with-ties"
%%%

Pay 100 coins for first place, 50 for second and 20 for third. Every player also gets five coins. Three players share second place, so nobody gets the third-place prize.

Import `Gamelib.Logic.RankRewards`.

```lean
namespace SystemsExamples.BudgetRankRewardsWithTies
open Gamelib Leaderboard

def board := higher.index
  [("Zoe",12), ("Ada",10), ("Pat",10), ("Sam",10), ("Kim",8)]
def prizes : List (Band Nat) :=
  [⟨"first",1,some 2,100⟩, ⟨"second",2,some 3,50⟩,
   ⟨"third",3,some 4,20⟩, ⟨"participation",1,none,5⟩]

#guard prizes.map board.rewardCount == [1,3,0,5]
#guard board.rewardBudget prizes id == 275
#guard grants board.board.toList prizes ==
  [("Zoe",100), ("Zoe",5), ("Ada",50), ("Ada",5), ("Pat",50),
   ("Pat",5), ("Sam",50), ("Sam",5), ("Kim",5)]
#guard (board.update [("Kim",10)]).rewardBudget prizes id == 325
end SystemsExamples.BudgetRankRewardsWithTies
```

A `Band` includes its first rank and excludes its stop. Use `none` to include all remaining ranks. Empty and reversed bands pay nobody. Every matching rule pays once per player, including duplicate rules. `grants` lists the awards in board order and then table order. It does not record claims.

`rewardBudget` searches the rank boundaries of each band without building the grant list. For a reward with several resources, supply a cost function for each resource. For example, use `Prod.fst` for coins and `Prod.snd` for tickets in a pair of natural numbers. `Direction.rewardBudget_eq` proves that the budget equals the sum of that cost over the grants.

## Close a season after a submission grace period
%%%
tag := "systems-close-a-season-after-a-submission-grace-period"
%%%

Play runs from tick 10 through 19. Allow three more ticks for results to arrive. A run finished at 19 can arrive at 22. A run finished at 20 belongs outside this season, even if it arrives before settlement.

Import `Gamelib.Simulation.Season`, `Gamelib.Logic.RankRewards`.

```lean
namespace SystemsExamples.CloseASeasonAfterASubmissionGracePeriod
open Gamelib

def season : Season := {play := ⟨10,20,by decide⟩, grace := 3}
abbrev Key := String × Nat
def verify (_ : Key) (result : Timed Nat Nat) := some result
def log : Timeline Nat (Key × Timed Nat Nat) :=
  [⟨22,("Ada",1),⟨19,80⟩⟩, ⟨14,("Sam",1),⟨13,70⟩⟩,
   ⟨21,("Kim",1),⟨20,95⟩⟩, ⟨23,("Sam",2),⟨19,90⟩⟩]

#guard season.accepted verify 20 log == [(("Sam",1),70)]
#guard season.settle verify 22 log == none
def finalScores := (season.settle verify 23 log).map fun results =>
  results.map fun (key,score) => (key.1,score)
#guard finalScores == some [("Sam",70),("Ada",80)]
#guard finalScores.map (fun scores =>
  (Leaderboard.higher.index scores).rewards [⟨"winner",1,some 2,100⟩] "Ada") == some [100]
end SystemsExamples.CloseASeasonAfterASubmissionGracePeriod
```

The outer timestamp is the trusted receipt time. This example supplies verified results directly. For raw submissions, have `verify` return the finish tick and score after checking the run, or `none` on failure. Receipt must fall on or after the finish and strictly before `play.stop + grace`. Use zero grace to close both windows together.

`accepted` sorts visible records by receipt time. The first valid submission per key wins, with input order breaking equal-time ties. `Season.accepted_prefix` proves that reading a fixed log through a later tick only appends accepted records. Rankings can still change as new scores arrive.

`settle` returns `none` until the deadline and `some []` for a closed season with no accepted scores. `Season.settled_stable` proves that appending receipts timestamped at or after the deadline preserves the result. Backdated imports can change it. Keep the settled data and rules together for {ref "systems-claim-a-season-reward-as-one-bundle"}[reward claims].

## Reject backdated submissions during live play
%%%
tag := "systems-reject-backdated-submissions-during-live-play"
%%%

Supply one trusted receipt tick per batch. Keep the returned ledger for the next call. A retry at the same tick returns the first accepted score. A batch with an earlier tick cannot insert a new winner.

Import `Gamelib.Simulation.Season`.

```lean
namespace SystemsExamples.RejectBackdatedSubmissionsDuringLivePlay
open Gamelib

def race : Season := {play := ⟨10,20,by decide⟩, grace := 3}
def verify (_ : String) (result : Timed Nat Nat) := some result
def start := race.beginLedger verify
def first := start.ingest 21 [("Ada",⟨19,80⟩)]
def retry := first.1.ingest 21 [("Ada",⟨19,90⟩), ("Sam",⟨18,70⟩)]
#guard retry.2.toOption == some [.replayed "Ada" 80, .accepted "Sam" 70]
private def checkResult1 : Bool :=
  (retry.1.ingest 20 [("Kim",⟨18,95⟩)]).2 matches .error .backdated
#guard checkResult1
#guard retry.1.settlement == none

def finalLedger := retry.1.advance race.deadline
#guard finalLedger.settlement == some [("Ada",80), ("Sam",70)]
private def checkResult2 : Bool :=
  (finalLedger.ingest 22 [("Kim",⟨18,95⟩)]).2 matches .error .closed
#guard checkResult2
end SystemsExamples.RejectBackdatedSubmissionsDuringLivePlay
```

Use `advance` when the clock moves without submissions. The first call to `advance` or `ingest` at or beyond the deadline freezes the results. *Keep the returned state even on a closed batch.* That call may have closed the season. Once frozen, every submission returns `.closed` and preserves the ledger. Earlier clock readings cannot reopen it.

The ledger keeps the last tick, receipts and accepted results in reverse order internally. It processes only the incoming batch. Read `results` for acceptance order or use `book.lookup` for one key. `Ledger.tracks_ingest` and `advance_tracks` preserve agreement with the admitted log. `results_eq` and `settlement_eq` connect those states to full replay. These guarantees assume one sequence of updates with a trusted clock. Restoring an older ledger can lose later receipts.

## Claim a season reward as one bundle
%%%
tag := "systems-claim-a-season-reward-as-one-bundle"
%%%

Sam shares second place. His wallet holds 10 coins and can hold 60. The 50-coin prize fits, but the five participation coins would overflow. Reject both credits and let him try again after spending five coins.

Import `Gamelib.Logic.RankRewards`, `Gamelib.Simulation.Claims`.

```lean
namespace SystemsExamples.ClaimASeasonRewardAsOneBundle
open Gamelib Leaderboard

def finalBoard := higher.index [("Zoe",12), ("Ada",10), ("Sam",10)]
def prizes : List (Band Nat) :=
  [⟨"second",2,some 3,50⟩, ⟨"participation",1,none,5⟩]
def rewards (season : Nat) :=
  if season = 7 then finalBoard.rewards prizes "Sam" else []
#guard rewards 7 == [50,5]

def wallet : Gamelib.System Nat Nat Nat :=
  ⟨10,fun balance spend => some ⟨balance - spend,[]⟩⟩
def credit (_ : Nat) (balance coins : Nat) : Option (Change Nat Nat) :=
  if balance + coins ≤ 60 then some ⟨balance + coins,[coins]⟩ else none

def plan := Claims.bundles wallet rewards credit
def result := (plan.system []).replay [.inr 7, .inl 5, .inr 7, .inr 7]
#guard result.map Change.state == some (60,[7])
#guard result.map Change.signals == some
  [.denied 7 .blocked, .source 50, .source 5, .granted 7, .denied 7 .paid]
end SystemsExamples.ClaimASeasonRewardAsOneBundle
```

Freeze the standings and prize rules at season close. `Direction.rewards_eq` proves that the personal lookup preserves every matching entry in the full grant list, including repeats. This wallet belongs to one player. Use a player and season pair as the receipt key for shared accounts.

`Claims.bundles` takes a game, a reward list per key and a transition for one item. An empty list is locked. A nonempty list earns one receipt after every item succeeds. `Claims.bundles_rollback` proves that a failed item leaves the state and receipts unchanged and emits only the denial. Apply external effects only from the returned signals. Save the resulting wallet and receipts together.

## Merge a batch of new scores
%%%
tag := "systems-merge-a-batch-of-new-scores"
%%%

Use `Index.update` when new results arrive for the same competition. Keep the returned index for the next batch. The index remembers whether higher or lower values win.

Import `Gamelib.Logic.Leaderboard.Index`.

```lean
namespace SystemsExamples.MergeABatchOfNewScores
open Gamelib.Leaderboard

def opening : List (String × Nat) := [("Ada",10),("Zoe",10),("Sam",5)]
def board := higher.index opening
def batch : List (String × Nat) := [("Sam",10),("Sam",8),("Zoe",12),("Pat",10)]
def nextBoard := board.update batch

#guard nextBoard.page 0 4 ==
  [⟨"Zoe",12,1⟩,⟨"Ada",10,2⟩,⟨"Pat",10,2⟩,⟨"Sam",10,2⟩]
#guard nextBoard.view 2 "Sam" == higher.view (opening ++ batch) 2 "Sam"
#guard (nextBoard.update batch).board == nextBoard.board
end SystemsExamples.MergeABatchOfNewScores
```

The update sorts the personal bests in the incoming batch. If nobody joins or improves, it returns the existing index. Otherwise it merges the changes with the retained rows and recomputes ranks and offsets in display order. It does not read older submissions. `Direction.update_eq` proves that the entire index equals a rebuild from the concatenated submissions.

The index keeps one value per player. If a score is revoked or the scoring direction changes, rebuild from the accepted history so earlier attempts can count again.

## Count a submitted run only once
%%%
tag := "systems-count-a-submitted-run-only-once"
%%%

Give each run a stable key. Here the key combines the player ID and a run number, so two players can both submit run one. The check accepts a claimed score only when it matches a replayed score. The example supplies both numbers directly to illustrate the decision.

Import `Gamelib.Simulation.ReceiptBook`, `Gamelib.Logic.Leaderboard.Index`.

```lean
namespace SystemsExamples.CountASubmittedRunOnlyOnce
open Gamelib

abbrev Key := String × Nat
abbrev Score := String × Nat
def receipts : ReceiptBook Key Score := {}

def check (key : Key) (scores : Nat × Nat) : Option Score :=
  if scores.1 == scores.2 then some (key.1,scores.2) else none

def initial := receipts.run check
  [(("Lee",1),(90,40)), (("Kim",1),(60,60)), (("Lee",1),(40,40))]
def later := initial.state.run check
  [(("Lee",1),(99,99)), (("Lee",2),(80,80))]

#guard initial.signals == [.rejected ("Lee",1), .accepted ("Kim",1) ("Kim",60),
  .accepted ("Lee",1) ("Lee",40)]
#guard later.signals == [.replayed ("Lee",1) ("Lee",40), .accepted ("Lee",2) ("Lee",80)]

def newScores (events : List (ReceiptBook.Event Key Score)) :=
  (events.filterMap ReceiptBook.Event.fresh).map Prod.snd

def board := Leaderboard.higher.index (newScores initial.signals)
#guard (board.update (newScores later.signals)).page 0 2 ==
  [⟨"Lee",80,1⟩, ⟨"Kim",60,2⟩]
end SystemsExamples.CountASubmittedRunOnlyOnce
```

Rejection leaves the key available. After acceptance, the book returns the original value for that key without checking another payload. Lee's retry claiming 99 therefore returns 40. Only the new run adds 80 to the board. Use `Event.fresh` to select the new results from a batch, and retain the returned state for the next batch.

`ReceiptBook.lookup_run` identifies the first valid result per key. `fresh_nodup` rules out duplicate accepted keys. `run_append` proves that splitting the request stream preserves the final state and reply order. With the same check, `retry_state` and `retry` prove that repeating the batch preserves the book and produces no fresh results.

The model processes requests sequentially. Supply trusted replay results and scope keys to the player and competition before lookup. The model does not coordinate concurrent writers or persist the book and leaderboard together.

## Retry a timed out submission
%%%
tag := "systems-retry-a-timed-out-submission"
%%%

The server accepts run 7, but the first reply arrives after the client starts another attempt. Keep the saved submission until the current attempt succeeds.

Import `Gamelib.Simulation.Outbox`.

```lean
namespace SystemsExamples.RetryATimedOutSubmission
open Gamelib

def job := (7,80)
def saved := some job
def queue := ({} : Outbox Nat Nat).enqueue job
def active := {queue with running := true}
#guard queue.start = some (active,0,job)
#guard active.enqueue (7,99) = active

def book : ReceiptBook Nat Nat := {}
def check (_ : Nat) (score : Nat) := some score
def posted := book.submit check job
def timeout : Outbox Nat Nat := {ticket := 1}
#guard active.finish 0 7 = some timeout

def retry := timeout.enqueue job
def current := {retry with running := true}
#guard retry.start = some (current,1,job)
#guard current.resolve saved 0 posted.2 = (current,saved)

def reply := (posted.1.submit check job).2
#guard reply = .replayed 7 80
#guard current.resolve saved 1 reply = ({ticket := 2},none)
#guard current.resolve (some (8,90)) 1 reply = ({ticket := 2},some (8,90))

def pending := current.enqueue (8,90)
def batch := [(7,99),(9,60),(8,10),(9,70),(10,50)]
#guard pending.enqueueMany batch ==
  {current with jobs := [(7,80),(8,90),(9,60),(10,50)]}
#guard (pending.enqueueMany batch).jobs.lookup 9 == some 60

example (q : Outbox Nat Nat) (jobs : List (Nat × Nat)) :
    q.system.replay (jobs.map Outbox.Action.enqueue) = some ⟨q.enqueueMany jobs,[]⟩ :=
  q.replay_enqueueMany jobs
end SystemsExamples.RetryATimedOutSubmission
```

Use the ticket returned by `start` in the callback. A timeout calls `finish` and leaves the saved job alone. A reply calls `resolve` instead. Rejection releases the worker and keeps the saved job. The caller chooses when to enqueue it again. If callbacks survive a restart, preserve the next unused ticket or include a session identifier in the key.

`Outbox.resolve_clears` gives the exact conditions for clearing the saved job. `finish_valid` proves that completing an attempt removes the head, preserves the order of the remaining keys and advances the ticket. `resolve_stale` rules out changes from older tickets. Use a pair of operation and run ID as the key when submitting and fetching the same run must occupy separate positions. Compiled `finish` checks the running flag, ticket and head job without visiting waiting jobs. `enqueue` stops at the first matching key. A new key still requires a scan of the whole queue.

When several submissions arrive together, use `enqueueMany` with hashable keys.
Run 7 keeps its active score of 80, and run 8 keeps its place in line.
The first score for run 9 wins. The worker keeps ticket 1.

For two or more requests, `enqueueMany` indexes the existing keys once and appends
the new jobs in one batch. {name Gamelib.Outbox.enqueueMany_eq}`Outbox.enqueueMany_eq`
proves that the result matches repeated calls to `enqueue` in input order.
{name Gamelib.Outbox.enqueueMany_append}`Outbox.enqueueMany_append` shows that splitting
the batch preserves the result when no other operation intervenes.
{name Gamelib.Outbox.replay_enqueueMany}`Outbox.replay_enqueueMany` proves that replaying
the enqueue actions reaches the same queue without dispatching a job. Call `start`
when the worker is idle to dispatch the head job.

## Resume a queue after a restart
%%%
tag := "systems-resume-a-queue-after-a-restart"
%%%

A submission starts before a second job arrives. On restart, retry the interrupted submission first. Its old completion must leave the new attempt running.

Import `Gamelib.Simulation.Outbox`.

```lean
namespace SystemsExamples.ResumeAQueueAfterARestart
open Gamelib

def worker := ({} : Outbox Nat Nat).system
def inputs : List (Outbox.Action Nat Nat) :=
  [.enqueue (7,80), .start, .enqueue (8,90), .recover,
   .start, .finish 0 7, .start, .finish 1 7, .start]

#guard (worker.replay inputs).map (·.signals) =
  some [(0,7,80), (1,7,80), (2,8,90)]
#guard (worker.replay inputs).map (·.state.jobs) = some [(8,90)]
end SystemsExamples.ResumeAQueueAfterARestart
```

Each signal carries the ticket, key and payload to dispatch. A busy or empty worker emits nothing on `.start`. Use `.finish` for both replies and timeouts when tracking only the queue. Use `resolve` separately when the same transition must also update a saved submission.

`Outbox.recover` assumes the latest queue snapshot survived, including its running flag and ticket. Save that snapshot before dispatch. Restoring an older copy can reuse a ticket. If only one saved submission survives, create an empty queue with the persisted `nextTicket` as its ticket and enqueue that submission.

`Outbox.reachable_valid` preserves unique keys and a nonempty queue while running from any valid initial state. `run_tickets` proves that the dispatch numbers in any replay form a consecutive range starting at the initial state's `nextTicket`. This counts attempts. A job may appear more than once.

## Keep late results off the current panel
%%%
tag := "systems-keep-late-results-off-the-current-panel"
%%%

Run 8 starts loading while the worker is still fetching run 7. Run 7 supplies a personal rank but no top rows. Keep run 8 loading and save that rank for fallback. When run 8 times out, display the cached rank.

Import `Gamelib.Presentation.RemoteView`, `Gamelib.Logic.Leaderboard.Index`.

```lean
namespace SystemsExamples.KeepLateResultsOffTheCurrentPanel
open Gamelib

abbrev Board := Leaderboard.View String Nat
def usable (b : Board) := !b.top.isEmpty || b.me.isSome
def board := Leaderboard.higher.index [("Kim",(25 : Nat)),("Lee",10)]
def rankOnly := board.view 0 "Lee"
def panel : RemoteView Nat Board := {status := .loading 8}
def worker : Outbox Nat Unit := {jobs := [(7,()),(8,())],running := true}

def old := panel.complete usable worker 0 7 (some rankOnly)
#guard old.2.status = .loading 8
#guard old.2.cache = some rankOnly
def next := {old.1 with running := true}
#guard old.1.start = some (next,1,8,())

def timeout := old.2.complete usable next 1 8 none
#guard timeout.2.status = .cached rankOnly
#guard timeout.2.complete usable timeout.1 1 8 (some (board.view 5 "Lee")) = timeout
end SystemsExamples.KeepLateResultsOffTheCurrentPanel
```

Use `request` with a fresh key for each generation and `close` when the player leaves. Keep one cache per player and competition. Pass `some` for a validated response, including an empty board. Pass `none` for timeout, failure or invalid data. The latest successful fetch replaces the cache. On failure, `usable` decides whether to show that snapshot or switch to `.offline`.

`RemoteView.complete_changes_iff` proves that the display changes exactly when the active ticket, queue head and loading generation match the callback. `complete_twice` proves that a duplicate callback cannot change the queue, display or cache. Use `receive` directly only when the caller has already checked the attempt. It accepts every successful cache write in arrival order.

## Merge receipts from two devices
%%%
tag := "systems-merge-receipts-from-two-devices"
%%%

Two devices record the same score for Lee's first run. Import the second device's new run once. If the devices disagree about an earlier score, inspect the conflicting values before applying any changes.

Import `Gamelib.Simulation.ReceiptBook`, `Gamelib.Logic.Leaderboard.Index`.

```lean
namespace SystemsExamples.MergeReceiptsFromTwoDevices
open Gamelib

abbrev Key := String × Nat
def initial : ReceiptBook Key (String × Nat) := {}
def accepted (k : Key) (points : Nat) := some (k.1,points)

def localBook := (initial.run accepted [(("Lee",1),40)]).state
def remoteBook := (initial.run accepted [(("Lee",1),40),(("Lee",2),80)]).state
def board := Leaderboard.higher.index [("Lee",(40 : Nat))]

private def checkResult1 : Bool :=
  match localBook.merge remoteBook with
    | .error _ => false
    | .ok merged =>
      let updated := board.update (merged.signals.map Prod.snd)
      updated.lookup "Lee" == some ⟨"Lee",80,1⟩ &&
        (merged.state.merge remoteBook).toOption.any (fun retry => retry.signals.isEmpty)
#guard checkResult1

def disputed := (initial.run accepted [(("Lee",1),50),(("Lee",2),80)]).state
private def checkResult2 : Bool :=
  localBook.merge disputed matches
    .error [⟨("Lee",1),("Lee",40),("Lee",50)⟩]
#guard checkResult2
end SystemsExamples.MergeReceiptsFromTwoDevices
```

Use `merge` on already validated books. On success, keep `merged.state` and apply only `merged.signals` to the local board. Each signal pairs a previously absent key with its accepted value. On failure, the error lists every disputed key with its local and incoming values. No partial update accompanies the error. Hash table traversal determines the order of both lists.

For two batches from the same starting book with the same check, `ReceiptBook.merge_runs_iff` proves that merging succeeds exactly when both serial orders yield the same stored values. The order can still affect which request receives the first acceptance. `merge_retry` proves that importing the same book again emits no new rows. It cannot undo effects that both devices already applied independently.

## Check which save survives a restart
%%%
tag := "systems-save-slot-restart"
%%%

The player saved at room 4. At room 5 the game can keep a copy only for this session.
A later attempt to save room 6 fails. Check which room the player can load before and after a restart.

Import `Gamelib.Verification.Save.Storage`, `Gamelib.Interaction.Feedback`.

```lean
namespace SystemsExamples.SaveSlotRestart
open Gamelib

def confirm : Feedback SaveSlot.Outcome String := ⟨(· == .persisted),fun _ => "Saved"⟩
def attempt (slot : SaveSlot Nat) (room : Nat) (result : SaveSlot.Outcome) :=
  (slot.write room result,respond [confirm] result)

def saved := attempt {} 4 .persisted
def fallback := attempt saved.1 5 .sessionOnly
def failed := attempt fallback.1 6 .failed

#guard fallback.2 == [] && failed.2 == []
#guard failed.1 == fallback.1
#guard failed.1.read == some 5
#guard failed.1.restart.read == some 4

def retry := attempt failed.1 6 .persisted
#guard retry.2 == ["Saved"]
#guard retry.1.temporary == none
#guard retry.1.read == some 6
#guard retry.1.restart.read == some 6
end SystemsExamples.SaveSlotRestart
```

{name Gamelib.SaveSlot.read}`SaveSlot.read` prefers the session copy. A successful retry replaces the durable save and clears that copy.
With the `confirm` rule, {name Gamelib.respond}`respond` emits “Saved” only for `.persisted`.
The caller supplies each write outcome. This example checks the fallback policy without writing to disk.

## Recover a prebattle save without changing the regular save
%%%
tag := "systems-recover-prebattle-save"
%%%

The player saved in room 4 and reached a battle in room 7.
Keep the prebattle checkpoint in a separate slot. A later session copy contains room 0, outside the campaign's range of 1 through 10.

Import `Gamelib.Verification.Save.Index`, `Gamelib.Verification.Save.Slots`, `Gamelib.Verification.Save.Recovery`, `Gamelib.Verification.Save.Basic`.

```lean
namespace SystemsExamples.PreBattleSave
open Gamelib

inductive Slot where
  | regular | prebattle
  deriving DecidableEq, Hashable

def decodeRoom (room : Nat) : Except String Nat :=
  if room == 0 then .error "missing room"
  else if room > 10 then .error "unknown room"
  else .ok room

def start : SaveSlots Slot Nat := {}
def regular := start.write .regular 4 .persisted
def battle := regular.write .prebattle 7 .persisted
def damaged := battle.write .prebattle 0 .sessionOnly

#guard (regular.get .prebattle).recover decodeRoom == .empty
#guard damaged.get .regular == regular.get .regular
#guard (damaged.get .prebattle).read == some 0
#guard (damaged.get .prebattle).recover decodeRoom == .fallback "missing room" 7
#guard (damaged.restart.get .prebattle).recover decodeRoom == .loaded 7
#guard (damaged.restart.get .regular).recover decodeRoom == .loaded 4

def noBackup := regular.write .prebattle 0 .sessionOnly
#guard (noBackup.get .prebattle).recover decodeRoom == .rejected (some "missing room") none

def badBackup := (regular.write .prebattle 11 .persisted).write .prebattle 0 .sessionOnly
#guard (badBackup.get .prebattle).recover decodeRoom ==
  .rejected (some "missing room") (some "unknown room")
def rooms : SaveCodec Nat Nat := ⟨id, fun room => (decodeRoom room).toOption⟩
#guard (damaged.get .prebattle).recover rooms.readChecked == .fallback 0 7

def indexed := battle.index.write .prebattle 0 .sessionOnly
#guard indexed.get .prebattle == damaged.get .prebattle
#guard (indexed.restart.get .prebattle).read == some 7
#guard (indexed.restart.get .regular).read == some 4
end SystemsExamples.PreBattleSave
```

{name Gamelib.SaveSlot.read}`read` returns the raw session value.
When that value fails validation, {name Gamelib.SaveSlot.recover}`recover` tries the durable copy in the same slot and keeps the session error in the result. It leaves both copies untouched.
With no prebattle backup, recovery fails even though the regular save is valid.
For a plain codec, {name Gamelib.SaveCodec.readChecked}`readChecked` returns the rejected record itself as the error. Here the fallback contains room 0 and the restored room 7.
{name Gamelib.SaveSlots.restart}`restart` clears the session copies across all slots.

For frequent reads between writes, call {name Gamelib.SaveSlots.index}`index` before the stream begins.
The index keeps one entry per changed slot and reads untouched slots from the original snapshot.
{name Gamelib.SaveSlots.Index.toSlots_writes}`toSlots_writes` proves that applying a batch through the index gives the same snapshot as applying it directly.

## Check a save format for lost progress
%%%
tag := "systems-check-a-save-format-for-lost-progress"
%%%

Supply a `SaveCodec` with an encoder and decoder for the data the game actually stores. Use `findLoss` to check whether a permitted save restores exactly. Use `findCollision` to see which two distinct states encode to the same data.

This game saves a room number after leaving room 0. Keeping only the low bit restores room 2 as room 0. Rooms 1 and 3 also produce identical saves.

Import `Gamelib.Verification.Save.Loss`, `Gamelib.Verification.Save.Collision`.

```lean
namespace SystemsExamples.CheckASaveFormatForLostProgress
open Gamelib

def rooms : Gamelib.System Nat Unit Unit :=
  ⟨0, fun room _ => if room < 3 then some ⟨room + 1, []⟩ else none⟩

def canSave (room : Nat) := decide (0 < room)
def oneBit : SaveCodec Nat Nat := ⟨(· % 2), some⟩

#guard oneBit.findLoss rooms canSave [()] 2 == .found [(), ()]
#guard oneBit.diagnose 2 == some (.changed 0 0)
#guard oneBit.diagnoseLoss rooms canSave [()] 2 == .found [(),()] 2 (.changed 0 0)

def menu (room : Nat) : List Unit := if room < 2 then [()] else []
#guard oneBit.diagnoseLossBy rooms canSave menu 1 == .cutoff
#guard oneBit.diagnoseLossBy rooms canSave menu 2 == .found [(),()] 2 (.changed 0 0)
#guard oneBit.findCollision rooms canSave [()] 3 == .cutoff
private def checkResult1 : Bool :=
  match oneBit.findCollisionIndexed rooms canSave [()] 4 with
    | .found left right =>
      let a := rooms.endpoint rooms.initial left
      let b := rooms.endpoint rooms.initial right
      (a == some 1 && b == some 3) || (a == some 3 && b == some 1)
    | _ => false
#guard checkResult1

def full : SaveCodec Nat Nat := ⟨id, some⟩
#guard full.findLoss rooms canSave [()] 3 == .unreachable
end SystemsExamples.CheckASaveFormatForLostProgress
```

`findLoss_sound` proves that a found path is shortest. `diagnose` returns the encoded data and either the changed state or an unreadable-data error. States outside `canSave` can still appear on the way to a checkpoint.

Use `diagnoseLoss` to see the failing checkpoint and the stored data alongside the shortest route. The report above shows that room 2 encodes as 0 and restores as room 0. An unreadable save yields `.unreadable data`. The limit counts inputs to the checkpoint. Saving there costs no extra input.

`findLossBy` and `diagnoseLossBy` follow a menu at each state. Here the menu stops at room 2, so the check says nothing about room 3. To infer losslessness for unrestricted play from `.unreachable`, supply `lossless_of_unreachableBy` with a proof that the menu covers every accepted step at reachable states.

Both collision searches minimize the *sum* of the two path lengths. A limit of three in this example can reach any room individually. It takes four inputs in total to exhibit the collision. `findCollision_sound` and `findCollisionIndexed_sound` prove the same guarantees. The order of the paths and the choice among ties can differ.

- `findCollision` explores pairs of states and can stop at an early collision. It needs only equality on the stored representation. The number of pairs can grow quadratically.
- `findCollisionIndexed` also requires `Hashable` for the stored representation. It explores the single game graph through the limit and keeps one nearest state per encoding. The number of stored entries grows linearly with the number of discovered states. The checker replays the winning paths and uses the recorded depths to exclude a shorter collision.

`SaveCodec.collision_length_eq` proves that when both searches find a collision, their combined lengths agree even if the limits differ. `SaveCodec.collision_loss` proves that at least one of the two recordings reaches a checkpoint that fails exact restoration.

Both searches compare encoded data only. An injective encoder can still have a faulty decoder, so check restoration too. If restoration already passes for every eligible state, `SaveCodec.injective` rules out collisions without running either search.

For all three searches, `.unreachable` covers paths over the supplied actions. `.cutoff` covers only paths within the limit. `.invalidCertificate` gives no guarantee. With all reachable enabled actions listed, `lossless_of_unreachable`, `injective_of_unreachable` and `injective_of_indexed_unreachable` extend the guarantees to all permitted reachable saves.

For an update that changes the save format, {ref "systems-check-converted-save"}[check the converted data before resuming play]. `Migration.resume_converted` proves that the new save supports the translated continuation when the migration is compatible and both codecs restore their respective states. The theorem covers saves produced by the supplied encoder.

## Check a save version, checksum and restored progress
%%%
tag := "systems-save-envelope"
%%%

The game stores the number of completed rooms, from 0 through 12. On load it replaces the timestamp with the current tick. Require the same progress and allow the timestamp to change.

Import `Gamelib.Verification.Save.Envelope`.

```lean
namespace SystemsExamples.SaveEnvelope
open Gamelib

structure Player where
  rooms : Nat
  timestamp : Nat
  deriving DecidableEq

def payload (now : Nat) : SaveCodec Player Nat :=
  ⟨Player.rooms, fun n => if n ≤ 12 then some ⟨n,now⟩ else none⟩

def digest (n : Nat) := n % 10
def save := (payload 90).enveloped 3 digest
def inspect := (payload 90).readEnvelope 3 digest
def before : Player := ⟨2,50⟩
def stored := save.encode before
def progress (old loaded : Player) : Option String :=
  if old.rooms = loaded.rooms then none else some "room count changed"

#guard save.decode stored == some ⟨2,90⟩
#guard save.checkRestore progress before == none
#guard save.checkRestore SaveCodec.checkExact before == some (.rejected stored ⟨2,90⟩ ())
#guard (save.decode {stored with version := 2}).isNone
#guard (save.decode {stored with checksum := 7}).isNone
#guard (save.decode ⟨3,13,3⟩).isNone
#guard save.checkRestore progress ⟨13,50⟩ == some (.unreadable ⟨3,13,3⟩)
#guard save.decode {stored with payload := 12} == some ⟨12,90⟩

def failure (record : SaveCodec.Envelope Nat Nat Nat) :=
  match inspect record with
  | .ok _ => none
  | .error issue => some issue

#guard failure stored == none
#guard failure {stored with version := 2} == some (.version 3 2)
#guard failure {stored with checksum := 7} == some (.checksum 2 7)
#guard failure ⟨3,13,3⟩ == some .unreadable
end SystemsExamples.SaveEnvelope
```

Use `decode` to test an existing record. A version mismatch, a wrong checksum and an invalid room count all return `none`. Use `readEnvelope` to distinguish these failures. Version and checksum errors give the expected value first and the stored value second. The record with 13 rooms has a matching checksum, but the inner decoder rejects it.

`checkRestore` encodes a fresh record and reports `.unreadable` if decoding fails or `.rejected` if the restored state fails the supplied check.

The caller chooses the digest. Here 2 and 12 both give checksum 2, so changing the payload from 2 to 12 goes undetected. `SaveCodec.enveloped_restores_iff` covers records produced by the encoder. It gives no guarantee about later edits.

## Check gameplay after a partial save
%%%
tag := "systems-check-gameplay-after-a-partial-save"
%%%

Import `Gamelib.Verification.Save.Basic` for the codec alone. Use `Gamelib.Verification.Save.Reload` for explicit reload commands that replace the live state. To test a save after each input while continuing from the original state, {ref "assets-restore-equipped-icon"}[check permitted checkpoints].

A save can omit a cache or a visual timer. Use `SaveCodec.findDrift` to test whether the omitted state changes later play. An `Observation` selects the state values and signals to compare. Its event function can omit an event with `[]` or translate one event into several.

Here a counter cycles through three phases. Saving resets the counter. The first game uses the counter only for display. The second also grants a reward on every third tick.

Import `Gamelib.Verification.Save.Loss`, `Gamelib.Verification.Save.Drift`, `Gamelib.Verification.Save.Repair`.

```lean
namespace SystemsExamples.CheckGameplayAfterAPartialSave
open Gamelib

def timer : Gamelib.System Nat Unit String :=
  ⟨0, fun n _ => some ⟨(n + 1) % 3, []⟩⟩

def rewards : Gamelib.System Nat Unit String :=
  ⟨0, fun n _ => some ⟨(n + 1) % 3, if n == 2 then ["reward"] else []⟩⟩

def reset : SaveCodec Nat Unit := ⟨fun _ => (), fun _ => some 0⟩
def view : Observation Nat String Unit String := ⟨fun _ => (), fun event => [event]⟩
def anywhere (_ : Nat) := true

def logCommands : List (SaveCodec.Command Unit) := [.input (), .reload, .input (), .input ()]
#guard reset.inspectReloads rewards anywhere [] == .passed 0
#guard reset.inspectReloads rewards (· != 0) [.reload] == .rejected 0 0 .reload
#guard reset.inspectReloads rewards anywhere logCommands ==
  .failed 1 1 .reload 1 [] (.changed () 0)
#guard reset.firstLoss rewards anywhere logCommands == some ⟨2,1,.changed () 0⟩
#guard reset.singleRepairs rewards anywhere view logCommands == [2]
#guard reset.repairRecord rewards anywhere view (· == 2) logCommands ==
  view.record (SaveCodec.reference rewards anywhere) logCommands
#guard view.diagnose view (SaveCodec.reference rewards anywhere)
    (reset.withReload rewards anywhere) logCommands ==
  some (.step 4 (.input ()) (some ((), ["reward"])) (some ((), [])))

#guard reset.findLoss timer anywhere [()] 1 == .found [()]
#guard reset.findDrift timer anywhere view [()] 9 == .unreachable
#guard reset.findDrift rewards anywhere view [()] 3 == .cutoff
private def checkResult1 : Bool :=
  match reset.findDrift rewards anywhere view [()] 4 with
    | .found path =>
      view.diagnose view (SaveCodec.reference rewards anywhere)
        (reset.withReload rewards anywhere) path ==
          some (.step 4 (.input ()) (some ((), ["reward"])) (some ((), [])))
    | _ => false
#guard checkResult1
end SystemsExamples.CheckGameplayAfterAPartialSave
```

The reference game leaves the state unchanged at a permitted reload. The other game encodes and decodes its current state. Both reject reloads where saving is disabled. A failed decode rejects the reload in the second game. Each gameplay input and each reload costs one step, including consecutive reloads.

`Observation.record` collects the initial observation and a separate entry for each accepted input up to the first rejection. Each entry contains the resulting state projection and that step's ordered events. A difference in acceptance, event timing or a projected value distinguishes two runs. Both games rejecting the same input ends the comparison.

In `logCommands`, command two saves counter value 1 as `()` and restores 0. At command four only the reference game pays a reward. `inspectReloads` reports the failure at zero-based index 1. The reference state stays at 1 and the reload emits no signals. The diagnostic `.changed () 0` gives the stored data and the actual restored state. A decoder that returns `none` produces `.unreadable`.

Use `inspectReloads` to distinguish a completed log from a rejected input or disabled reload. A `.passed` report guarantees that both runs finish with the same state and ordered signals. A `.rejected` report stops at the first rejected command. The audit has no opening check.

{name Gamelib.SaveCodec.firstLoss_eq_some_iff}`firstLoss_eq_some_iff` relates the two reports. For a failure at index `n`, `firstLoss` returns position `n + 1` with the same state and issue. It returns `none` for both completion and rejection. `SaveCodec.lossless_iff_firstLoss` relates exact restoration at every reachable save point to the absence of a failure on *every* finite log. Use `findLoss` to search across paths within a supplied limit.

`record_eq_of_no_loss` proves that a log with no failed round trip preserves every observation. `loss_of_drift` places the first failed round trip at or before the first visible change. An earlier loss can be harmless, as in the timer example. The report alone cannot establish which reload caused a later change.

Use `singleRepairs` on a log with visible drift to find every reload that restores the entire observed record when corrected alone. Here the result `[2]` identifies the reload at command two. The check tries each reload through the first visible difference and compares the full log each time. An empty result means the original records agree or no single correction suffices.

To test several corrections together, pass `repairRecord` a predicate on one-based command positions. For example, `fun i => i == 2 || i == 5` restores the current state exactly at those reloads. Gameplay inputs and save permissions stay in effect. The result covers only the supplied log and observation.

`Observation.diagnose` compares a supplied path in one pass. It returns `none` for matching records, `.initial` for a difference at position zero or `.step` with the one-based input position, action and both outcomes. Inside a step, `none` means that side rejected the action.

`diagnose_first` proves that every shorter prefix agrees and every prefix reaching the reported position differs. `findDifference_diagnose` proves that a shortest witness ends at that position.

Use `Observation.findDifference` directly to compare two games with the same input type. Their internal state and event types can differ. `findDifference_sound` and `findDrift_sound` prove shortest distinguishing paths. A cutoff excludes differences through the supplied limit. An unreachable result covers every length over the supplied inputs. This guarantee depends on the projections. Include every value and event that matters to the player. A failed certificate gives no guarantee.

## Check saves across game versions
%%%
tag := "systems-check-saves-across-game-versions"
%%%

Use `Migration` when a release changes the state type, controls or events. Supply a loader for old states, translations for old actions and events, and a predicate for the progress a player must retain. The loader receives the modeled save state. Use {ref "systems-check-a-save-format-for-lost-progress"}[SaveCodec] to check the stored representation.

This game records whether a player has unlocked a room. The update stores the unlock as a number. It accidentally removes the reset action. Loading a completed save still succeeds.

Import `Gamelib.Verification.Migration`.

```lean
namespace SystemsExamples.CheckSavesAcrossGameVersions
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
end SystemsExamples.CheckSavesAcrossGameVersions
```

`findFailure` returns a shortest old input sequence reaching a failing save. The depth limit counts inputs to reach the save. At depth zero, the checker already tries every listed action from the initial save. A cutoff excludes failures through the limit. An unreachable result covers all depths over the supplied actions. A failed certificate gives no guarantee.

`diagnose` first checks whether the save loads and passes `preserves`. For each enabled old action it runs the translated input sequence from the loaded state. The resulting state must equal the conversion of the old successor. Events must match the translated list in order. The check allows new actions and ignores inputs the old game rejected. A translation can emit zero, one or several actions or events. Intermediate states within a translated action can differ.

With full action coverage, `compatible_of_unreachable` establishes compatibility for all reachable saves. `Migration.resume` extends that guarantee to any accepted continuation. The proof concerns the conversion and progress checks you supplied. Include every field whose loss would matter to players.

For two releases, `first.thenUpgrade second` composes the loaders, translations and progress checks. `compatible_chain` requires the first loader to produce states reachable in the intermediate game. `compatible_chain_initial` derives that condition when the first upgrade maps the initial state to the intermediate game's initial state.

## Check a converted save before resuming play
%%%
tag := "systems-check-converted-save"
%%%

The player cleared four rooms and wears a hood. The old format stores a room count and a hood flag.
The update stores the next room number and an optional cosmetic ID. Writing the count into the new room field
would send the player back to room 4.

Import `Gamelib.Verification.Save.Conversion`, `Gamelib.Verification.Save.Upgrade`, `Gamelib.Verification.Save.Batch`, `Gamelib.Verification.Save.UpgradeSearch`.

```lean
namespace SystemsExamples.ConvertedSave
open Gamelib

abbrev Legacy := Nat × Bool
structure Player where
  nextRoom : Nat
  hat : Option String
  deriving DecidableEq

def source : SaveCodec Legacy Legacy := ⟨id,some⟩
def target : SaveCodec Player (Nat × Option String) where
  encode p := (p.nextRoom,p.hat)
  decode data := if data.1 == 0 then none else some ⟨data.1,data.2⟩

inductive Input where
  | finish | showMap

def cosmetic (hood : Bool) : Option String := if hood then some "hood" else none
def upgrade : Migration Legacy Unit Unit Player Input String where
  load old := some ⟨old.1 + 1,cosmetic old.2⟩
  preserves old p := p.nextRoom == old.1 + 1 && p.hat == cosmetic old.2
  action _ := [.finish,.showMap]
  event _ := ["room-cleared","map-opened"]

def saved : Legacy := (4,true)
def offByOne := { target with encode := fun (p : Player) => (p.nextRoom - 1,p.hat) }

def failure? {E V : Type} : Except E V → Option E
  | .error e => some e
  | .ok _ => none

#guard upgrade.convertSave source offByOne saved == some (4,some "hood")
#guard failure? (upgrade.checkedConvert source offByOne saved) ==
  some (.changedTarget (4,some "hood") ⟨5,some "hood"⟩ ⟨4,some "hood"⟩)
#guard failure? (upgrade.checkedConvert source offByOne (0,false)) ==
  some (.unreadableTarget (0,none))

def converted := upgrade.checkedConvert source target saved
#guard converted.toOption == some (5,some "hood")

def updated : Gamelib.System Player Input String where
  initial := ⟨1,none⟩
  step p input := some <| match input with
    | .finish => ⟨{p with nextRoom := p.nextRoom + 1},["room-cleared"]⟩
    | .showMap => ⟨p,["map-opened"]⟩

def resume := do
  let data ← converted.toOption
  let player ← target.decode data
  updated.runFrom player ([()].flatMap upgrade.action)

#guard resume.any fun out =>
  out.state == ⟨6,some "hood"⟩ && out.signals == [()].flatMap upgrade.event

def roomsOnly : SaveCodec Legacy Nat := ⟨Prod.fst,fun n => some (n,false)⟩
#guard (upgrade.checkedConvert roomsOnly target (roomsOnly.encode saved)).toOption == some (5,none)
#guard upgrade.checkpointIssue? roomsOnly target saved ==
  some (.source (.changed 4 (4,false)))
end SystemsExamples.ConvertedSave
```

{name Gamelib.Migration.convertSave}`convertSave` returns the data that the target encoder wrote.
{name Gamelib.Migration.checkedConvert}`checkedConvert` checks progress after loading the old state, then decodes the new data and compares the result with that upgrade.
With no completed rooms, the faulty encoder writes room 0, which the new decoder rejects.

`resume` replays one translated input from the restored save. The player keeps the hood, advances to room 6 and receives the room event before the map event.

`roomsOnly` discards the hood flag before conversion. The converter sees a player without a hood and preserves that state.
When the original state is available, use {name Gamelib.Migration.checkpointIssue?}`checkpointIssue?` to catch the loss in the old format.
For arbitrary external saves, validate the source data separately. The source decoder here accepts every room count, including counts the old game might never reach.

## Convert a batch of player saves
%%%
tag := "systems-batch-save-upgrades"
%%%

The old campaign ends after four rooms. Reject records that claim more progress.
Two players have identical saves. Keep both records in their original positions.

Continue in the same file.

```lean
namespace SystemsExamples.ConvertedSave
open Gamelib

def campaign : SaveCodec Legacy Legacy :=
  { source with decode := fun data => if data.1 ≤ 4 then some data else none }

def records : List Legacy := [(1,false),saved,saved]
#guard (upgrade.checkedBatch campaign target records).toOption ==
  some [(2,none),(5,some "hood"),(5,some "hood")]

def damaged : List Legacy := [saved,(8,false),saved,(9,true)]
#guard failure? (upgrade.checkedBatch campaign target damaged) == some (1,.unreadableSource)
#guard upgrade.conversionIssues campaign target damaged ==
  [(1,.unreadableSource),(3,.unreadableSource)]
end SystemsExamples.ConvertedSave
```

{name Gamelib.Migration.checkedBatch}`checkedBatch` stops at the first error and returns its zero-based position.
Use {name Gamelib.Migration.conversionIssues}`conversionIssues` to list every failure before requesting replacement records.
Both checks start with stored data. Neither can recover a hood flag that the old encoder discarded.

## Find a reachable save that loses an item
%%%
tag := "systems-search-save-upgrades"
%%%

Start a new campaign and award the hood when the player clears room 2.
First allow saves after every room. Then allow saves only when the player has completed exactly three rooms.
The search can still pass through rooms where saving is disabled.

Continue in the same file.

```lean
namespace SystemsExamples.ConvertedSave
open Gamelib

def oldGame : Gamelib.System Legacy Unit Unit where
  initial := (0,false)
  step s _ :=
    if s.1 < 4 then some ⟨(s.1 + 1,s.2 || s.1 == 1),[()]⟩ else none

def afterEveryRoom (s : Legacy) := s.1 != 0
def thirdOnly (s : Legacy) := s.1 == 3

#guard upgrade.findCheckpointIssue roomsOnly target oldGame afterEveryRoom [()] 2 ==
  .found [(),()] (2,true) (.source (.changed 2 (2,false)))
#guard upgrade.findCheckpointIssue roomsOnly target oldGame thirdOnly [()] 2 == .cutoff
#guard upgrade.findCheckpointIssue roomsOnly target oldGame thirdOnly [()] 3 ==
  .found [(),(),()] (3,true) (.source (.changed 3 (3,false)))
#guard upgrade.findCheckpointIssue campaign target oldGame afterEveryRoom [()] 4 == .unreachable

example : ∀ s, oldGame.Reachable s → afterEveryRoom s →
    upgrade.checkpointIssue? campaign target s = none := by
  apply upgrade.checkpoints_of_unreachable campaign target oldGame afterEveryRoom
    (actions := [()]) (limit := 4)
  · native_decide
  · intro _ _ a _ _
    cases a
    simp
end SystemsExamples.ConvertedSave
```

{name Gamelib.Migration.findCheckpointIssue}`findCheckpointIssue` counts inputs from the initial state.
Restricting saves moves the earliest failure from room 2 to room 3. A two-input cutoff misses that failure.
With the full campaign format, the search exhausts the four-room game. The only input is `()`, so this result covers all reachable save points under `afterEveryRoom`.
It says nothing about records from outside the game or gameplay after conversion.

# Multiplayer and balance
%%%
tag := "systems-multiplayer-balance"
%%%

## Choose an opponent as the queue widens
%%%
tag := "systems-choose-opponent"
%%%

Start with a rating gap of 10 points. Each player accepts 5 more points per tick up to a gap of 30. Both players must have a ping of at most 80 milliseconds. At tick 3, Bo has waited one tick and accepts a gap of 15. At tick 4, Bo accepts the full 20-point difference from Ari.

Import `Gamelib.Simulation.Matchmaking`.

```lean
namespace SystemsExamples.ChooseOpponent
open Gamelib Gamelib.Matchmaking

def rules : Matchmaking := ⟨10,5,30,80⟩
def ari : Ticket String := ⟨"Ari",100,0,80⟩
def bo : Ticket String := ⟨"Bo",120,2,74⟩
def cy : Ticket String := ⟨"Cy",80,2,76⟩

#guard !rules.eligible 3 ari bo
#guard rules.eligible 4 ari bo
#guard rules.choose 4 ari [ari,bo,cy] == some bo
#guard rules.choose 4 ari [cy,bo] == some cy
#guard rules.choose 4 ari [{cy with ping := 81},bo] == some bo

end SystemsExamples.ChooseOpponent
```

Use {name}`Gamelib.Matchmaking.choose` for one player in one queue. By {name}`Gamelib.Matchmaking.choose_first`, the earlier queue entry wins a tie at the closest eligible rating. Remove both players before choosing another pair. For a party with role quotas, see {ref "systems-check-match-result"}[role assignments].

## Check a delayed shot against the server history
%%%
tag := "systems-rewind-shot"
%%%

The server receives a shot at tick 10. The player aimed at position 14 when the target was there at tick 7. Allow a rewind of up to three ticks. Use the exact position at the shot tick, even if the target has moved since.

Import `Gamelib.Simulation.LagCompensation`.

```lean
namespace SystemsExamples.RewindShot
open Gamelib

def policy : LagCompensation := ⟨3,.ordered⟩
def history (tick : Nat) := if tick == 8 then none else some (2 * tick)
def shoot (position aim : Nat) := some (position == aim)
def receive := policy.receive history shoot 10 3

#guard receive ⟨3,7,14⟩ matches .ok (4,true)
#guard receive ⟨3,10,14⟩ matches .ok (4,false)
#guard receive ⟨3,6,14⟩ matches .error .expired
#guard receive ⟨3,8,14⟩ matches .error .missing
#guard receive ⟨4,7,14⟩ matches .error .gap
#guard policy.receive history shoot 10 4 ⟨3,7,14⟩ matches .error .stale

end SystemsExamples.RewindShot
```

Keep one expected serial per authenticated stream. Pass the shot time in server ticks. After either a hit or a miss, save the next serial from {name}`Gamelib.LagCompensation.receive`. Keep the old serial on error. Apply the verdict to the live game yourself.

Use `.ordered` for commands that require the missing packet first. Use `.latest` for updates that can replace earlier ones. By {name}`Gamelib.LagCompensation.receive_stale`, neither policy accepts the same packet again after you advance the serial.

## Resume an ordered stream after a lost shot
%%%
tag := "systems-stream-recovery"
%%%

In the {ref "systems-rewind-shot"}[delayed shot example], serial 4 arrived before serial 3. Save the cursor from {name}`Gamelib.StreamRecovery.receive` even on error. If the gap lasts two ticks, retire serial 3 and ask the client to resend pending commands. The server keeps the cursor and the game effects together across reconnects.

Import `Gamelib.Simulation.StreamRecovery`.

```lean
namespace SystemsExamples.RecoverShots
open Gamelib Gamelib.LagCompensation

def fourth : Packet Nat := ⟨4,9,18⟩
def third : Packet Nat := ⟨3,6,12⟩
def fire (c : StreamRecovery) (now : Nat) :=
  c.receive 3 (fun t => some (2*t)) (fun position aim => some (position == aim)) now

#guard fire ⟨3,none⟩ 8 fourth matches (⟨3,none⟩,.error .future)
def waiting := (fire ⟨3,none⟩ 10 fourth).1
#guard waiting.timeout? 11 2 == none
#guard waiting.timeout? 12 2 == some ⟨4,none⟩
#guard fire waiting 10 third matches (⟨4,none⟩,.error .expired)

def resume : Bool := Id.run do
  let some cursor := waiting.timeout? 12 2 | return false
  let [retry] := cursor.reconnect [third,fourth] | return false
  return fire cursor 12 retry matches (⟨5,none⟩,.ok true)

#guard resume
end SystemsExamples.RecoverShots
```

At tick 8, the shot dated tick 9 cannot start a gap timer. At tick 10, the same packet starts the timer. By {name}`Gamelib.StreamRecovery.receive_future`, a future timestamp also leaves an existing timer unchanged.

Use {name}`Gamelib.StreamRecovery.timeout?` once per observed gap. If the missing command arrives expired, retire it without applying a shot. With {name}`Gamelib.StreamRecovery.reconnect`, the client can drop older serials while keeping pending commands in their original order.

## Recover missing inputs after rollback
%%%
tag := "systems-recover-prediction"
%%%

Two clients agree on tick zero but predict different moves for ticks one through three. The server sends a correction for each tick. Use {name}`Gamelib.System.Prediction.missingTicks` to request the lost packet before replaying the batch.

Import `Gamelib.Simulation.Prediction.Recovery`.

```lean
namespace SystemsExamples.RestoreInputs
open Gamelib

def race : Gamelib.System Nat Nat Nat where
  initial := 0
  step x speed := some ⟨x+speed,[x+speed]⟩

def gaps := (race.predict [5] [0,0,0]).toOption.map fun p =>
  p.missingTicks [(3,3),(1,1),(3,3)]
#guard gaps == some [2]

def recover (guess : List Nat) (packets : List (Nat × Nat)) := do
  let p ← (race.predict [5] guess).toOption
  let corrected ← (p.correctMany packets).toOption
  return (corrected.output.state,corrected.output.signals)

#guard recover [0,0,0] [(3,3),(1,1),(3,3),(2,2)] == some (11,[5,6,8,11])
#guard recover [9,9,9] [(1,1),(2,2),(3,3)] == some (11,[5,6,8,11])
end SystemsExamples.RestoreInputs
```

{name}`Gamelib.System.Prediction.converge` proves agreement on the log, final state and ordered signals for clients with the same confirmed inputs and horizon. Both corrections must succeed, cover every provisional tick and carry the same server input for each tick. Check authenticity separately. Conflicting copies can change the result because the last edit wins.

## Restore a race after permanent input loss
%%%
tag := "systems-restore-snapshot"
%%%

When the server cannot {ref "systems-recover-prediction"}[resend missing inputs] for ticks two and three, use the position at the start of tick four. Here the server reports position eight. Keep the prediction for tick four and discard the earlier guesses.

Import `Gamelib.Simulation.Prediction.Snapshot`.

```lean
namespace SystemsExamples.RestoreRace
open Gamelib.System.Prediction

def race : Gamelib.System Nat Nat Nat where
  initial := 0
  step x speed := some ⟨x+speed,[x+speed]⟩

def recover (guess : List Nat) (tick : Nat) := do
  let p ← (Live.start race 2 6 guess).toOption
  let r ← (p.restore ⟨tick,8⟩).toOption
  return (r.provisional,r.forecast.state,r.forecast.signals)

#guard recover [0,0,3] 4 == some ([3],11,[11])
#guard recover [9,9,3] 4 == some ([3],11,[11])
#guard recover [9,9] 4 == some ([],8,[])
#guard recover [9,9] 1 == none
end SystemsExamples.RestoreRace
```

{name}`Gamelib.System.Prediction.Live.restore` rejects snapshots before the current checkpoint and reports any rejected input during replay. Authenticate the snapshot before applying it. By {name}`Gamelib.System.Prediction.Live.restore_covers`, clients whose forecasts end at or before the snapshot agree on receipt. Recovering skipped signals requires a separate event log.

## Plan a defense with two partial reports
%%%
tag := "systems-team-belief"
%%%

Two guards must cover the two doors beside an enemy camp. One guard knows the camp starts at an odd door. The other knows it starts below door 3. Each rival can attack either door, so the team must cover both before seeing the attack.

Import `Gamelib.AI.Belief`.

```lean
namespace SystemsExamples.Guards
open Gamelib

def fog : Belief Nat := ⟨[1,2,3,4]⟩
def odd := fog.observe (· % 2) 1
def team := odd.share (fog.observe (fun n => decide (n < 3)) true)
def attacks (_ : Nat) (_ : Nat × Nat) := [0,1]
def safe (base : Nat) (guards : Nat × Nat) (offset : Nat) :=
  base + offset == guards.1 || base + offset == guards.2
def plans := [(1,3),(1,2),(2,1)]

#guard odd.secure? attacks safe plans == none
#guard team.secure? attacks safe plans == some (1,2)
#guard (team.predict (fun base => [base,base+1])).worlds == [1,2]
end SystemsExamples.Guards
```

Use {name}`Gamelib.Belief.share` for reports about the same instant. After a hidden move, pass the possible destinations to {name}`Gamelib.Belief.predict`. By {name}`Gamelib.Belief.secure?_sound`, the chosen plan handles every listed reply in every remaining world. An empty set of worlds or a world with no legal replies rules out the plan.

## Assign two guards after noisy reports
%%%
tag := "systems-team-learning"
%%%

The intruder can enter through either gate with equal probability. A sensor identifies the gate correctly three times in four. After two independent reports favor the left gate, send the stronger guard there. The two guards must cover different gates.

Import `Gamelib.AI.TeamLearning`.

```lean
namespace SystemsExamples.GuardPosts
open Gamelib Gamelib.TeamLearning

def prior : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩
def sensor (left : Bool) : Distribution Bool := ⟨[(left,3),(!left,1)],by simp⟩
def belief := (posterior prior sensor true).bind fun d => posterior d sensor true
#guard belief.any fun d => d.probability id == 9/10

def plans := [(true,true),(false,true),(true,false)]
def legal (_ : Bool) (a : Bool × Bool) := a.1 != a.2
def reward (left : Bool) (a : Bool × Bool) : Rat := if a.1 == left then 2 else 0
#guard bestPlan? prior plans legal reward == some (false,true)
#guard (belief.bind fun d => bestPlan? d plans legal reward) == some (true,false)
end SystemsExamples.GuardPosts
```

{name}`Gamelib.TeamLearning.posterior` returns none for a reading with zero probability. {name}`Gamelib.TeamLearning.bestPlan?` skips any plan forbidden in a world with positive weight and breaks ties by list order. Its {name}`Gamelib.TeamLearning.bestPlan?_spec` proves optimal expected reward among the remaining plans.

When you only see the reward after each patrol, give {name}`Gamelib.TeamLearning.Bandit.choose?` the legal assignments. It tries each assignment once. After the first patrol earns two points, the guards still try the second assignment. A later penalty lowers the first assignment’s average to zero.

Continue in the same file.

```lean
namespace SystemsExamples.GuardPosts
open Gamelib Gamelib.TeamLearning

def fresh : Bandit (Bool × Bool) := {}
def menu := plans.filter (safe prior legal)
def first := fresh.record (false,true) 2
#guard first.choose? menu == some (true,false)

def learned := first.train [((true,false),1/2),((false,true),-2)]
#guard learned.mean? (false,true) == some 0
#guard learned.choose? menu == some (true,false)
end SystemsExamples.GuardPosts
```

{name}`Gamelib.TeamLearning.Bandit.stats_train` relates each count and total to the matching observations. After exploration, {name}`Gamelib.TeamLearning.Bandit.choose?_optimal` guarantees the highest observed mean. An unlucky first trial can leave a better assignment unexplored on later patrols.

## Measure strategy shifts after a balance patch
%%%
tag := "systems-meta-patches"
%%%

Two in five players rush. A rush scores one point against defense and loses one against another rush. Defense scores zero. Each player samples one peer and copies a strategy with higher expected payoff. Use {name}`Gamelib.MetaDynamics.copyBetter` with a certain adoption decision to model this rule.

Import `Gamelib.Simulation.MetaDynamics`.

```lean
namespace SystemsExamples.MetaPatches
open Gamelib Gamelib.MetaDynamics

def payoff (rush opponentRush : Bool) : Rat :=
  if rush then (if opponentRush then -1 else 1) else 0

def players : Distribution Bool := ⟨[(true,2),(false,3)],by decide⟩
def rules := copyBetter payoff (.certain true)
def updated := rules.step players

#guard updated.probability id == 16/25
#guard (rules.advance players 2).probability id == 256/625
#guard players.expectation (score payoff players) == 2/25
#guard updated.expectation (score payoff players) == 16/125
#guard updated.expectation (score payoff updated) == -112/625

def slower := copyBetter payoff (⟨[(true,1),(false,1)],by decide⟩)
#guard (schedule players [(rules,1),(slower,1)]).probability id == 328/625

end SystemsExamples.MetaPatches
```

By {name}`Gamelib.MetaDynamics.copyBetter_improves`, players earn at least as much on average against the previous population. Against the updated population, the average falls below zero because rushes now face more rushes.

Use {name}`Gamelib.MetaDynamics.schedule` to change the rules between rounds. In the second round here, only half the players who see a better strategy adopt it. The fractions describe the model's population shares. Exact denominators can grow rapidly across rounds.

## Forecast a population with a round budget
%%%
tag := "systems-population"
%%%

Use {name}`Gamelib.Population.forecast` when you need whole player counts and can afford only a fixed number of updates. Suppose all ten players switch strategies after each round. Starting with three rushers, you see seven after one round and three again after two.

Import `Gamelib.Simulation.Population`.

```lean
namespace SystemsExamples.SwitchSides
open Gamelib

def players : Population := ⟨10,by decide⟩
def swap : MetaDynamics Bool := ⟨fun _ rush => .certain (!rush)⟩
def third : MetaDynamics Bool := ⟨fun _ _ => ⟨[(true,1),(false,2)],by decide⟩⟩

#guard players.expected third 7 == 10/3
#guard (players.step third 7).val == 3
#guard ((players.forecast swap 3 1).get? 2).isNone
#guard (players.forecast swap 3 2).get? (10^30+1) matches some (.ok ⟨7,_⟩)
end SystemsExamples.SwitchSides
```

At a budget of one round, you cannot yet confirm a cycle. At two rounds you can reuse it for later lookups. By {name}`Gamelib.Population.forecast_correct`, each available answer agrees with repeated whole-player updates. {name}`Gamelib.Population.step_error` bounds the rounding loss for the true strategy to less than one player per update. Later rounds use the rounded counts, so this bound applies to a single step.

## Distinguish a rotating strategy mix from a fixed point
%%%
tag := "systems-strategy-population"
%%%

Ten players choose between three strategies. Assigning equal shares rounds cumulative totals to three, six and ten players. The last strategy gets four. Compare a policy that restores these shares every round with one that rotates every player to the next strategy.

Import `Gamelib.Simulation.StrategyPopulation`.

```lean
namespace SystemsExamples.ThreeStrategies
open Gamelib

def players : Population := ⟨10,by decide⟩
def thirds : Distribution Nat := ⟨[(0,1),(1,1),(2,1)],by decide⟩
def start := players.counts thirds
def equalize : MetaDynamics Nat := ⟨fun _ _ => thirds⟩
def rotate : MetaDynamics Nat := ⟨fun _ i => .certain ((i+1)%3)⟩

#guard start == [(0,3),(1,3),(2,4)]
#guard players.equilibrium equalize start
#guard !players.equilibrium rotate start
#guard ((players.forecastCounts rotate start 3).get? (10^30)).any fun result =>
  result.toOption == some [(1,3),(2,3),(0,4)]
end SystemsExamples.ThreeStrategies
```

{name}`Gamelib.Population.counts_total` guarantees the whole allocation sums to the population size. {name}`Gamelib.Population.forecastCounts` caches ordered tables up to the round budget and skips cycles. A lookup beyond the budget can return none if no repeat or failure has occurred. By {name}`Gamelib.Population.forecast_equilibrium`, a rounded fixed point found in a forecast persists. The result depends on rounding order and says nothing about incentives to deviate.

## Check every opening strategy allocation
%%%
tag := "systems-all-allocations"
%%%

Split ten players among three strategies. Test all 66 allocations in roster order, including those with zero players on one or two strategies.

Import `Gamelib.Simulation.StrategyConvergence`.

```lean
namespace SystemsExamples.Openings
open Gamelib

def players : Population := ⟨10,by decide⟩
def equalize : MetaDynamics Nat := ⟨fun _ _ => ⟨[(0,1),(1,1),(2,1)],by decide⟩⟩
def rotate : MetaDynamics Nat := ⟨fun _ i => .certain ((i+1)%3)⟩

#guard (Population.allocations [0,1,2] 10).length == 66
#guard !players.allSettleBy equalize [0,1,2] 0
#guard players.allSettleBy equalize [0,1,2] 1
#guard !players.allSettleBy rotate [0,1,2] 20
end SystemsExamples.Openings
```

{name}`Gamelib.Population.allSettleBy` tests whether each allocation reaches a fixed point by the deadline. {name}`Gamelib.Population.allSettleBy_spec` proves that each resulting table persists for every later round. The final table can depend on the opening. A failed check alone cannot distinguish slow convergence from a {ref "systems-strategy-population"}[cycle].

## Keep two currencies under a shared cap
%%%
tag := "systems-coupled-economy"
%%%

Measure coins and tokens in the same value unit. Each round players keep half their coins and convert a quarter to tokens. They keep a quarter of their tokens and convert half to coins. The town then issues two units of coins and one of tokens.

Import `Gamelib.Simulation.EconomyStability`.

```lean
namespace SystemsExamples.Town
open Gamelib

def town : EconomyStability :=
  {keepA := 1/2, toB := 1/4, keepB := 1/4, toA := 1/2, mintA := 2, mintB := 1}

#guard town.step (12,0) == (8,4)
#guard town.stable 12
#guard !town.stable 11

example (rounds : Nat) : EconomyStability.Within 12 (town.advance (1,4) rounds) :=
  town.advance_within (by decide +kernel) (by unfold EconomyStability.Within; decide +kernel) rounds
end SystemsExamples.Town
```

By {name}`Gamelib.EconomyStability.stable_iff`, you can certify the cap for every nonnegative starting portfolio within it by testing two extremes. Place all 12 units in coins, then all 12 in tokens. Use {name}`Gamelib.EconomyStability.advance_within` to carry that guarantee through any number of rounds under the same policy.

## Bound value across a currency cycle
%%%
tag := "systems-currency-network"
%%%

Coins, badges and vouchers form a cycle. Half of each opening balance stays in that currency and a quarter converts to the next one. The town issues one coin after conversion. With four units in circulation, the conversion removes one unit and the issue replaces it.

Import `Gamelib.Simulation.CurrencyNetwork`.

```lean
namespace SystemsExamples.CurrencyCycle
open Gamelib

def town : CurrencyNetwork Nat where
  keys := [0,1,2]
  mint i := if i == 0 then 1 else 0
  rate i j := if i == j then 1/2 else if j == (i+1)%3 then 1/4 else 0

#guard town.maxOutput == 3/4
#guard town.stable 4
#guard !town.stable 3
#guard town.keys.map (town.advance (fun i => if i == 2 then 4 else 0) 1) == [2,0,2]
end SystemsExamples.CurrencyCycle
```

{name}`Gamelib.CurrencyNetwork.stable` checks nonnegative rates and issues, then tests the cap at the largest total output per unit. {name}`Gamelib.CurrencyNetwork.advance_within` carries the shared cap through every round from any nonnegative starting portfolio within it. The guarantee covers the listed currencies in common value units under fixed rates.

## Bound the time for prices and balances to settle
%%%
tag := "systems-market-convergence"
%%%

A higher opening balance lowers the next price. Both values start at zero. Check that the price approaches eight and the balance approaches sixteen.

Import `Gamelib.Simulation.MarketConvergence`.

```lean
namespace SystemsExamples.Market
open Gamelib

inductive Key | price | balance deriving DecidableEq
open Key

def market : LinearMarket Key where
  keys := [price,balance]
  intercept _ := 10
  weight
    | price, balance => -1/4
    | _, _ => 1/4

def target : Key → Rat
  | price => 8
  | balance => 16

def initial : Key → Rat := fun _ => 0

#guard market.contracts target (1/2)
#guard !market.contracts target (1/3)
#guard !market.contracts target 1
#guard !market.contracts initial (1/2)
#guard market.close initial target 16
#guard !market.close initial target 15
#guard market.step initial price == 10
#guard market.advance initial 2 balance == 15
#guard market.close (market.advance initial 10) target (1/64)
#guard LinearMarket.horizon 16 (1/2) (1/8) == 256

example (n : Nat) (h : 256 ≤ n) :
    market.close (market.advance initial n) target (1/8) :=
  market.converge (r := 16) (q := 1/2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.le_trans (by decide +kernel) h)

end SystemsExamples.Market
```

{name}`Gamelib.LinearMarket.contracts` checks the proposed steady state and bounds each absolute row sum. By {name}`Gamelib.LinearMarket.decay`, the maximum error drops by at least half each round here. The tenth round already meets the tolerance. {name}`Gamelib.LinearMarket.horizon` gives a conservative deadline of 256 rounds. {name}`Gamelib.LinearMarket.converge` guarantees the requested tolerance at and after that deadline under the same signed affine update. Check nonnegative balances separately.

## Distinguish nonlinear decay, cycles and rising prices
%%%
tag := "systems-nonlinear-market"
%%%

Track how far a price and a balance sit above their targets. Each round, swap these amounts and replace each positive amount x with x divided by one plus x. Reset negative amounts to zero. With {name}`Gamelib.MarketDynamics.cross`, the pair approaches zero even though no fixed multiplier below one bounds the damping at all scales. See {name}`Gamelib.MarketDynamics.damp_no_factor` for the counterexample to such a bound.

Import `Gamelib.Simulation.MarketDynamics`.

```lean
namespace SystemsExamples.NonlinearMarket
open Gamelib.MarketDynamics

#guard cross (1,0) == (0,1/2)
#guard after cross (1,0) 1000 == (1/1001,0)

example (n : Nat) (h : 3 ≤ n) : excess (after cross (1,0) n) ≤ 1/2 :=
  converge cross (1,0) cross_progress (by decide +kernel)
    (Nat.le_trans (by decide +kernel) h)

def swap (s : Nat × Nat) := (s.2,s.1)
#guard classify swap (5,5) 1 matches .cycle 0 1 (5,5)
#guard classify swap (2,5) 1 matches .cutoff (5,2)
#guard classify swap (2,5) 2 matches .cycle 0 2 (2,5)

def growth (s : Rat × Rat) := (s.1 + 1 + max 0 s.2, s.2+1)

example (s : Rat × Rat) (threshold : Rat) (n : Nat)
    (h : horizon (threshold - s.1) 1 ≤ n) :
    threshold ≤ (after growth s n).1 :=
  diverge growth s Prod.fst (drift := 1) (by decide +kernel)
    (by intro x; simp only [growth]; grind) threshold h
end SystemsExamples.NonlinearMarket
```

For the first rule, {name}`Gamelib.MarketDynamics.cross_progress` supplies a minimum decrease outside each tolerance band. Apply {name}`Gamelib.MarketDynamics.converge` to bound the larger absolute deviation from round three onward. The bound depends on the requested tolerance.

Remove damping and the swap can repeat. Use {name}`Gamelib.MarketDynamics.classify` to find the first repeated state. Consecutive equal states persist by {name}`Gamelib.MarketDynamics.stationary`. A longer cycle rules out eventual constancy by {name}`Gamelib.MarketDynamics.oscillates`. A cutoff leaves the outcome open.

In the last rule the price rises by at least one per round. Apply {name}`Gamelib.MarketDynamics.diverge` with {name}`Gamelib.MarketDynamics.horizon` to find a deadline after which the price stays at or above any chosen threshold.

# Prerequisites and progress
%%%
tag := "systems-prerequisites-and-progress"
%%%

See {ref "recharge"}[Recharge] for timed recovery of stored uses, tuning and replay diagnostics.

## Settle relationship changes at scene boundaries
%%%
tag := "systems-settle-relationship-changes-at-scene-boundaries"
%%%

Give each relationship a key. Here `(1,2,.trust)` means actor 1 trusts actor 2.
The reverse direction and the rapport axis each have their own level and
history. For a symmetric relationship, normalize the actor pair before
submitting it and use the same key for lookups.

Import `Gamelib.Simulation.Standing`.

```lean
namespace SystemsExamples.SettleRelationshipChangesAtSceneBoundaries
open Gamelib

inductive Axis where
  | trust | rapport
  deriving DecidableEq

inductive Cause where
  | helped | lied | returned
  deriving DecidableEq

abbrev Key := Nat × Nat × Axis

def rules (k : Key) : Standing Cause where
  low := 1
  initial := 3
  high := 5
  rise := if k.2.2 == .trust then 1 else 2
  weight := fun c => if c == .lied then -1 else 1

def trust : Key := (1,2,.trust)
def rapport : Key := (1,2,.rapport)
def scene : List (Key × Cause) :=
  [(trust,.helped),(trust,.lied),(rapport,.helped),(rapport,.returned)]

private def checkResult1 : Bool :=
  match (Standing.system rules).replay [scene,[(trust,.helped)]] with
    | none => false
    | some c =>
      (c.state trust).level == 3 && (c.state rapport).level == 5 &&
      (c.state (2,1,.rapport)).level == 3 &&
      c.signals == [(rapport,⟨3,[.helped,.returned],2,5⟩)]
#guard checkResult1
end SystemsExamples.SettleRelationshipChangesAtSceneBoundaries
```

The trust changes cancel. Replaying the help event in the next scene earns
nothing. Use a distinct occurrence ID for each repeatable action, such as
a pair of quest ID and completion number. Save each entry's `seen` list along
with its level. Causes count as seen even when they cancel or hit a bound
(`Standing.seen_run`).

For one track, call `rule.report entry scene` with a list of cause IDs.
It returns the starting level, fresh IDs, signed sum and final level.
`rule.settle` updates the entry. Each scene sums fresh weights before applying
the rise and fall limits, then clamps to the track bounds. Both limits default
to one. Splitting a scene can change the result because each scene gets its
own limits.

`Standing.same_causes` proves that rearranging or duplicating IDs within a
scene preserves the net sum and final level. Reports retain first occurrence
order. `Standing.signal_keys` and `Standing.signal_keys_nodup` give the order
and uniqueness of notifications for changed keys. Use `Standing.valid_reachable`
to prove that a reachable level stays within its bounds.

## Grant a reward once and track re-entry
%%%
tag := "systems-grant-a-reward-once-and-track-re-entry"
%%%

Wrap a system with `Milestone.system` to distinguish a first unlock from
regaining access. Each key names a predicate over the whole state.
In this example a scene requires both trust and rapport. The first scene
raises both levels, the second lowers trust and the third restores it.

Import `Gamelib.Simulation.Milestone`, `Gamelib.Simulation.StandingIndex.Basic`.

```lean
namespace SystemsExamples.GrantARewardOnceAndTrackReEntry
open Gamelib

inductive Axis where
  | trust | rapport
  deriving DecidableEq, Hashable

def rules (_ : Axis) : Standing Nat where
  low := 0
  initial := 1
  high := 2
  weight := fun id => if id == 1 then -1 else 1

def goals : Milestone (Standing.Index rules) String where
  keys := ["invitation"]
  active := fun s _ => (s.read .trust).level ≥ 2 && (s.read .rapport).level ≥ 2

def game := goals.system (Standing.Index.system rules)

private def checkResult1 : Bool :=
  match game.replay [[(.trust,0),(.rapport,0)],[(.trust,1)],[(.trust,2)]] with
    | none => false
    | some c =>
      c.signals.filter (fun e => e.original.isNone) ==
        [.first "invitation",.lost "invitation",.again "invitation"] &&
      c.signals.filterMap Milestone.Event.reward == ["invitation"] &&
      c.state.2 == ["invitation"]
#guard checkResult1
end SystemsExamples.GrantARewardOnceAndTrackReEntry
```

Use `.first` for one-time rewards, `.again` for repeat visits and `.lost` to
close access. Each accepted action emits the original signals as `.source`
first. The wrapper compares the states before and after the action and
emits changes in key declaration order. Duplicate keys count once.
A transient condition inside one action produces no event.

Startup emits nothing. Pass `goals.activeKeys base.initial` as the second
argument to `goals.system base` to count initially active goals as already
earned. Otherwise their first exit and return can earn a reward. When
saving, keep the earned list in `state.2` alongside the source state in
`state.1`. Restore both with `runFrom`. Use `goals.activeKeys` on the
current source state to check which scenes are available now.

`Milestone.replay_rewards` proves that the saved keys and all first rewards
form a list without duplicates after the initial keys are deduplicated.
`Milestone.project` recovers the original run, including rejection and
signal order. The game decides how to deliver a reward in response to an
event.

## Cancel a purchase if delivery fails
%%%
tag := "systems-batch-purchase"
%%%

Charge two coins, then check whether the player can carry the parcel. If delivery fails, the caller keeps the original balance and receives no receipt.

Import `Gamelib.Simulation.Workflow`.

```lean
namespace SystemsExamples.Purchase
open Gamelib

def pay : List (Effect Nat String) :=
  [.require (· ≥ 2), .update (· - 2), .emit "paid"]

def deliver (space : Bool) : List (Effect Nat String) :=
  [.require (fun _ => space), .emit "delivered"]

def buy (coins : Nat) (space : Bool) :=
  (Effect.batch (pay ++ deliver space) coins).map fun c => (c.state,c.signals)

#guard buy 10 true == some (8,["paid","delivered"])
#guard buy 10 false == none
#guard buy 1 true == none
end SystemsExamples.Purchase
```

Use `Effect.batch_append` to reason about payment and delivery separately. On success the signals from payment precede those from delivery. Commit the result only after both succeed. By `Effect.batch_flatten`, you can also group each stage into its own effect and run `Effect.batch [Effect.batch pay, Effect.batch (deliver space)]` with the same result.

## Deliver a quest parcel and play its cues
%%%
tag := "systems-quest-parcel"
%%%

A courier offers two tokens. The player can collect both or leave the parcel for later. A single stack holds five tokens. Hide the collection reply when only one token fits.

Use `Effect.focus` to run the inventory operation on the player's bag. The setter replaces that field and keeps the coin balance. Translate the accepted count into a delivery signal. A partial pickup fails the guard before the player receives either the updated bag or the signal.

Import `Gamelib.Presentation.Markers.Seek`, `Gamelib.Simulation.StackBag.Pickup`, `Gamelib.Verification.DialogueReward`.

```lean
namespace SystemsExamples.QuestParcel
open Gamelib Gamelib.Dialogue Gamelib.Animation

abbrev Bag := List (Unit × Nat)
structure Player where
  bag : Bag
  coins : Nat
  deriving DecidableEq, Hashable

inductive ReplyId where | collect | leave deriving DecidableEq
inductive Signal where | delivered (count : Nat) | left deriving DecidableEq
inductive Cue where | flash | chime deriving DecidableEq

def parcel : Effect Bag Nat := fun items => do
  let bag : StackBag Unit := ⟨1,fun _ => 5⟩
  let (updated,part) ← (bag.applyPickup items () 2).toOption
  guard (part.leftover == 0)
  return ⟨updated,[part.accepted]⟩

def collect : Effect Player Signal :=
  Effect.focus Player.bag (fun p b => { p with bag := b }) Signal.delivered parcel

inductive PageId where | desk | paid | exit deriving DecidableEq, Hashable

def visit (held : Nat) : Script PageId Player ReplyId Unit String Bool Signal where
  start := .desk
  initial := ⟨[((),held)],7⟩
  page
    | .desk => .menu () "desk"
        [⟨.collect,"collect",.paid,[collect]⟩,⟨.leave,"leave",.exit,[.emit .left]⟩]
    | .paid => .ending () "thanks" true
    | .exit => .ending () "later" false

def checkVisit (held : Nat) (answer : ReplyId) :=
  (visit held).inspectReward [.collect,.leave] (· == .delivered 2)
    (fun paid _ => paid) [.choose answer]

#guard checkVisit 3 .collect == .passed ((.paid,⟨[((),5)],7⟩),1)
#guard checkVisit 4 .collect == .rejected 0 ((.desk,⟨[((),4)],7⟩),0) (.choose .collect)
#guard checkVisit 4 .leave == .passed ((.exit,⟨[((),4)],7⟩),0)

def preview (held : Nat) (answer : ReplyId) : Option (Timeline Nat Cue) := do
  let out ← (visit held).system.replay [.choose answer]
  unless out.signals.contains (.delivered 2) do return []
  let pose : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩]⟩
  let clip ← pose.prepare 4
  let cues ← (clip.markers [⟨1,Cue.flash⟩,⟨1,.chime⟩]).toOption
  let layer : Layer Unit := { clip, slot := ⟨10,14,by decide⟩, mode := .override }
  return layer.eventSlice cues 10 14 0 2

#guard preview 3 .collect == some [⟨11,.flash⟩,⟨11,.chime⟩]
#guard preview 4 .collect == none
#guard preview 4 .leave == some []
end SystemsExamples.QuestParcel
```

With three tokens, the player receives two and keeps seven coins. Both cues play at tick 11 in declaration order. With four tokens, a recorded attempt to collect fails at input zero. Leaving still works and produces an empty timeline. An overfull starting bag also blocks collection. The player can still leave even when the collection check fails. In this example `none` also covers a clip or marker preparation failure.

Use `Effect.focus_batch` to write back a whole batch at once. The getter must read back the last write. Writing the current value must leave the player unchanged, and two writes must have the same effect as the last write alone.

See {ref "economy-partial-pickup"}[partial pickups], {ref "text-audit-grant"}[dialogue reward checks] and {ref "assets-seek-emission"}[marker slices].

### Prove the parcel rule for every starting quantity
%%%
tag := "systems-quest-parcel-proof"
%%%

The six checks above sample two starting quantities. To cover every natural number, split the proof at four tokens. Four and five fit the bag but leave too little room for the parcel. Above five, the starting inventory itself exceeds capacity.

Use `checkedParcel` to make the failure case reduce without evaluating the stack count for an unknown quantity. The equality `parcel_eq` justifies that substitution. For the animation, rewrite the slice as a portion of the full timeline before computing the cues.

Continue in the same file.

```lean
namespace SystemsExamples.QuestParcel
open Gamelib Gamelib.Dialogue Gamelib.Animation

private theorem parcel_full (held : Nat) (full : 3 < held) : parcel [((),held)] = none := by
  by_cases valid : held ≤ 5
  · have h : held = 4 ∨ held = 5 := by omega
    rcases h with rfl | rfl <;> rfl
  let b : StackBag Unit := ⟨1,fun _ => 5⟩
  have fails : ¬ ∃ used, b.occupancy [((),held)] = .ok used := by
    rintro ⟨n,h⟩
    obtain ⟨_,h₁,h₂⟩ := (b.occupancy_ok_iff _ _).mp h
    have pos : 0 < held := by omega
    rw [StackBag.pack_cons] at h₁
    simp [Exchange.amount,show StackBag.pack ([] : Bag) = [] by rfl,b,pos] at h₁
    have le : StackBag.stacks 5 held ≤ 1 := by rw [h₁]; exact h₂
    exact valid ((StackBag.stacks_le_iff (by decide : 0 < 5) held 1).mp le)
  cases h : b.occupancy [((),held)] with
  | ok n => exact (fails ⟨n,h⟩).elim
  | error f =>
    have err := (b.applyPickup_error_iff [((),held)] () 2 f).mpr h
    unfold parcel
    dsimp only
    rw [err]
    rfl

private def checkedParcel : Effect Bag Nat
  | [(_, _+4)] => none
  | items => parcel items

private theorem parcel_eq : parcel = checkedParcel := by
  funext items
  unfold checkedParcel
  split
  · apply parcel_full
    omega
  · rfl

private theorem openingCues :
    preview 0 .collect = some [⟨11,.flash⟩,⟨11,.chime⟩] := by
  simp only [preview,Layer.eventSlice_eq]
  cbv

theorem collect_all (held : Nat) :
    (checkVisit held .collect =
      if held ≤ 3 then .passed ((.paid,⟨[((),held+2)],7⟩),1)
      else .rejected 0 ((.desk,⟨[((),held)],7⟩),0) (.choose .collect)) ∧
    (preview held .collect =
      if held ≤ 3 then some [⟨11,.flash⟩,⟨11,.chime⟩] else none) := by
  match held with
  | 0 | 1 | 2 | 3 => exact ⟨rfl,openingCues⟩
  | n+4 =>
    simp only [ite_eq_right (show ¬ n+4 ≤ 3 by omega)]
    unfold checkVisit preview visit collect
    rw [parcel_eq]
    exact ⟨rfl,rfl⟩

theorem leave_all (held : Nat) :
    checkVisit held .leave = .passed ((.exit,⟨[((),held)],7⟩),0) ∧
    preview held .leave = some [] := by
  match held with
  | 0 | 1 | 2 | 3 => exact ⟨rfl,rfl⟩
  | n+4 =>
    unfold checkVisit preview visit collect
    rw [parcel_eq]
    exact ⟨rfl,rfl⟩
end SystemsExamples.QuestParcel
```

## Retry a reward when inventory is full
%%%
tag := "systems-retry-a-reward-when-inventory-is-full"
%%%

Use `Claims` when the player can earn a reward before collecting it.
The source system accepts ordinary actions as `.inl action` and grant
requests as `.inr key`. Model a grant as one transition that returns
`none` if the entire reward cannot fit.

The inventory below starts full. Reaching the goal unlocks a parcel.
The first request fails, the player clears space and the retry succeeds.

Import `Gamelib.Simulation.Claims`, `Gamelib.Simulation.Milestone`.

```lean
namespace SystemsExamples.RetryARewardWhenInventoryIsFull
open Gamelib

structure Player where
  finished : Bool := false
  full : Bool := true

inductive Move where
  | finish | clear

def inventory : Gamelib.System Player (Move ⊕ Unit) String where
  initial := {}
  step s
    | .inl .finish => some ⟨{s with finished := true},[]⟩
    | .inl .clear => some ⟨{s with full := false},[]⟩
    | .inr () => if s.full then none else some ⟨{s with full := true},["parcel"]⟩

def goals : Milestone Player Unit := ⟨[()],fun p _ => p.finished⟩
def rewards : Claims (Player × List Unit) Move Unit (Milestone.Event String Unit) :=
  ⟨goals.system inventory,fun s k => s.2.contains k⟩

private def checkResult1 : Bool :=
  match (rewards.system []).replay
      [.inl .finish,.inr (),.inl .clear,.inr (),.inr ()] with
    | none => false
    | some c => c.signals == [.source (.first ()),.denied () .blocked,
        .source (.source "parcel"),.granted (),.denied () .paid] &&
        c.signals.filterMap Claims.Event.receipt == [()]
#guard checkResult1
end SystemsExamples.RetryARewardWhenInventoryIsFull
```

The wrapper checks prior payment first (`.paid`), then eligibility
(`.locked`), then the source grant (`.blocked` on rejection).
A denial leaves the state intact and emits one event. A rejected ordinary
action still rejects the trace. A successful grant emits the source events
in order followed by a receipt. Only a successful grant consumes the key.

Here eligibility reads the earned list so losing access leaves the parcel
available. To require current access too, check `goals.active s.1 k` in the
eligibility function. Use a distinct key for each repeatable reward.
Save the source state and receipt list together and resume with `runFrom`.

`System.run_receipts` lifts a single-step receipt check to any accepted
continuation. `Claims.replay_receipts` proves that the final payment list
contains the deduplicated starting keys followed by all new receipts with
no repeats. `Claims.source_reachable` preserves source reachability.
These guarantees cover the modeled transitions. The caller must keep
ordinary actions from bypassing the grant check and handle persistence.

## Save and resume relationship history
%%%
tag := "systems-save-and-resume-relationship-history"
%%%

Use `Standing.Index.system` for long replays. Its hash table stores only the
keys a scene touches. Each row holds the current level and all consumed
cause IDs. This includes causes whose effects cancelled before any report
appeared.

Import `Gamelib.Simulation.StandingIndex`.

```lean
namespace SystemsExamples.SaveAndResumeRelationshipHistory
open Gamelib

def rules (_ : Nat) : Standing Nat where
  low := 0
  initial := 2
  high := 5
  weight := fun id => if id == 7 then -1 else 1

def game := Standing.Index.system rules
def checkpoint := game.initial.advance [(3,6),(3,7)]

#guard checkpoint.read 3 == ⟨2,[6,7]⟩
#guard checkpoint.save.length == 1
private def checkResult1 : Bool :=
  match Standing.Index.load? rules checkpoint.save with
    | none => false
    | some restored =>
      let next := restored.advance [(3,6),(4,6)]
      next.read 3 == ⟨2,[6,7]⟩ && next.read 4 == ⟨3,[6]⟩
#guard checkResult1

#guard (Standing.Index.load? rules [(3,⟨2,[6,6]⟩)]).isNone

#guard (Standing.Index.loadIndexed? rules [(3,⟨2,List.range 9⟩),(4,⟨3,[6]⟩)]).isSome
#guard (Standing.Index.loadIndexed? rules [(3,⟨2,List.range 9 ++ [6]⟩),(4,⟨3,[6]⟩)]).isNone

example (rows : List (Nat × Standing.Entry Nat)) :
    Standing.Index.loadIndexed? rules rows = Standing.Index.load? rules rows :=
  Standing.Index.loadIndexed?_eq rules rows

def checkSecond (key : Nat) (level : Int) : Option (Standing.Index.LoadIssue Nat Nat) :=
  let rows : List (Nat × Standing.Entry Nat) := [(3,⟨2,[6,7]⟩),(key,⟨level,[6,7,6,7]⟩)]
  match Standing.Index.loadChecked rules rows with
  | .error issue => some issue
  | .ok _ => none

#guard checkSecond 3 8 == some (.duplicateKey 1 3)
#guard checkSecond 4 8 == some (.invalidLevel 1 4 8 0 5)
#guard checkSecond 4 3 == some (.duplicateCause 1 4 2 6)

example (rows : List (Nat × Standing.Entry Nat)) :
    (Standing.Index.loadChecked rules rows).toOption = Standing.Index.load? rules rows :=
  Standing.Index.loadChecked_toOption rules rows
end SystemsExamples.SaveAndResumeRelationshipHistory
```

`save` returns rows in hash table order. Store them in any order and preserve
the cause list within each row. {name Gamelib.Standing.Index.load?}`load?`
rejects duplicate keys, repeated causes within a row and levels outside
the key's bounds. A missing key starts at its initial level. These checks
cannot detect a deleted row or prove that the supplied history produced
the stored level.

The compiled `load?` uses a hash table to detect duplicate keys and keeps
that table as the restored index on success. It scans each row's history
for repeated causes. Only the row keys require a `Hashable` instance.

For long histories with hashable cause IDs, use
{name Gamelib.Standing.Index.loadIndexed?}`Standing.Index.loadIndexed?`.
For each row with more than eight causes it calls
{name Gamelib.nodupIndexed}`nodupIndexed` with a fresh hash set.
Shorter histories use the list check.
Keys 3 and 4 can both record cause 6. Recording it twice under key 3
invalidates the save. {name Gamelib.Standing.Index.loadIndexed?_eq}`loadIndexed?_eq`
proves that both loaders return the same result for any list of rows.

Use {name Gamelib.Standing.Index.loadChecked}`Standing.Index.loadChecked`
with hashable cause IDs to locate the first bad row. Within each row the loader checks the key
for duplicates, the level against its bounds and the history for repeated
causes, in that order. It returns the first failure as a
{name Gamelib.Standing.Index.LoadIssue}`LoadIssue`.

Row and cause positions start at zero. Once you fix the key and level in
row 1, the error points to the second occurrence of cause 6 at position 2.
Cause 7 repeats later, at position 3. {name Gamelib.Standing.Index.loadChecked_toOption}`loadChecked_toOption`
proves that discarding the error gives the same result as `load?`.
{name Gamelib.Standing.Index.loadChecked_evidence}`loadChecked_evidence`
proves that all earlier rows pass validation. For a repeated cause,
the history before the reported position contains that cause exactly once.

`Index.run_eq` proves that the indexed replay agrees with `Standing.system`
on every key and the ordered reports. Under the same rules, `Index.resume_eq`
extends that guarantee to any continuation after a save and reload.
Looking up a key in the restored index requires no replay of earlier scenes.

## Compare saved rows with a trusted checkpoint
%%%
tag := "systems-compare-saved-rows-with-a-trusted-checkpoint"
%%%

Use {name Gamelib.TableAudit.diagnose}`TableAudit.diagnose` to compare saved rows with an expected
hash table. Pass the original rows directly. Converting them to a hash table
first can hide duplicate keys.

Here two causes cancel for key 0. Its level stays at one, but the row must
still record both causes. Rebuild the expected table from a trusted scene
log without collecting the change reports.

Import `Gamelib.Simulation.StandingIndex.Save`, `Gamelib.Verification.TableAudit`.

```lean
namespace SystemsExamples.CompareSavedRowsWithATrustedCheckpoint
open Gamelib

def rules (_ : Nat) : Standing Nat where
  low := 0
  initial := 1
  high := 2
  weight := fun id => if id == 1 then -1 else 1

def checkpoint := (Standing.Index.empty rules).rebuild [[(0,0),(0,1)],[(3,2)]]
def checkRows := TableAudit.diagnose checkpoint.table

#guard checkRows [(3,⟨2,[2]⟩)] == some (.missing 0 ⟨1,[0,1]⟩)
#guard checkRows [(3,⟨2,[2]⟩),(0,⟨1,[]⟩)] ==
  some (.changed 1 0 ⟨1,[0,1]⟩ ⟨1,[]⟩)
#guard checkRows checkpoint.save.reverse == none

def ascending (a b : Nat) : Bool := a ≤ b
def expected := checkpoint.saveSorted ascending

#guard expected == [(0,⟨1,[0,1]⟩),(3,⟨2,[2]⟩)]
#guard TableAudit.diagnoseOrdered expected [] == some (.missing 0 ⟨1,[0,1]⟩)
#guard TableAudit.diagnoseOrdered (checkpoint.saveSorted (fun a b => b ≤ a)) [] ==
  some (.missing 3 ⟨2,[2]⟩)
#guard TableAudit.diagnoseOrdered expected expected.reverse == none

example : (Standing.Index.load? rules expected).map Standing.Index.read = some checkpoint.read :=
  checkpoint.load_saveSorted ascending

example (rows : List (Nat × Standing.Entry Nat)) (ok : checkRows rows = none) :
    (Standing.Index.load? rules rows).map Standing.Index.read = some checkpoint.read :=
  checkpoint.load_perm ((TableAudit.diagnose_iff _ _).mp ok)
end SystemsExamples.CompareSavedRowsWithATrustedCheckpoint
```

The first unexpected key, duplicate key or changed value stops the scan.
The index starts at zero. Repeating a key with a different value counts as
a duplicate. If all supplied rows match, the audit reports one missing key
in hash table traversal order. An empty result means the rows are a
permutation of the expected table (`diagnose_iff`). Values must match
exactly, including the order of each cause list.

For a repeatable choice among missing keys, sort the trusted rows with
{name Gamelib.Standing.Index.saveSorted}`Standing.Index.saveSorted` and pass them
first to {name Gamelib.TableAudit.diagnoseOrdered}`TableAudit.diagnoseOrdered`.
Choose a total, transitive, antisymmetric order so distinct keys cannot tie.
An empty save omits both keys. Ascending order reports 0 first and descending
order reports 3. A complete save passes in either order.

Sorting moves whole rows and preserves the cause history within each row.
{name Gamelib.Standing.Index.saveSorted_perm}`saveSorted_perm` proves that sorting
keeps all rows. After reload, {name Gamelib.Standing.Index.load_saveSorted}`load_saveSorted`
preserves every lookup. For any sequence of later scenes,
{name Gamelib.Standing.Index.resume_sorted_eq}`resume_sorted_eq` also preserves
the final standings and the order of change reports.

An absent key and a stored starting entry give the same reading. Their saved
rows differ. With the key order above,
{name Gamelib.Standing.Index.saveSorted_eq_iff}`saveSorted_eq_iff` compares the
stored entries, including which keys are present.
{name Gamelib.Standing.Index.saveSorted_load_perm}`saveSorted_load_perm` proves
that loading the rows in any order and sorting again reproduces the same list.

`diagnose_evidence` proves that the reported fault exists and that all
preceding rows match distinct expected keys. `Index.rebuild_eq` proves
that rebuilding produces the same state as replay. Both checks depend on
the supplied starting state, rules and scene log. They cannot establish
that the log itself is complete.

## Diagnose circular prerequisites
%%%
tag := "systems-diagnose-circular-prerequisites"
%%%

Import `Gamelib.Logic.Unlock`.

```lean
namespace SystemsExamples.DiagnoseCircularPrerequisites
open Gamelib

def gates : List (Unlock String) :=
  [⟨["badge"], "quest"⟩, ⟨["quest"], "badge"⟩]

#guard Unlock.blocked gates [] == [("quest", ["badge"]), ("badge", ["quest"])]
example : ¬ Unlock.Obtainable gates [] "quest" :=
  Unlock.unreachable gates [] [] (by simp) (by decide) (by decide)

#guard (Unlock.blocked gates ["badge"]).isEmpty
end SystemsExamples.DiagnoseCircularPrerequisites
```

Facts persist. Each producer requires all its prerequisites, and multiple producers for one fact offer alternatives. For consumable keys, model the inventory with a `System` instead. In the proof above, the empty set contains the starting facts and remains closed under every producer.

## Check deadlines and eventual progress
%%%
tag := "systems-check-deadlines-and-eventual-progress"
%%%

Use `Response.obligations now log` to inspect each trigger observed through tick `now`. The delay interval includes both endpoints. A response may discharge multiple triggers. Include a request identifier in the matching predicate when requests need separate acknowledgements. A missed deadline assumes a complete log through that tick.

Import `Gamelib.Verification.Temporal`.

```lean
namespace SystemsExamples.CheckDeadlinesAndEventualProgress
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
end SystemsExamples.CheckDeadlinesAndEventualProgress
```

`canFinish` requires a path to a goal from each reachable state. For `mustFinish`, every listed non-goal needs at least one successor, and every successor must stay in the list and decrease the rank. The proof stops at the first goal. Both helpers use `decide` on concrete inputs. A failed rank check may reflect the choice of rank.

# Interface and contrast
%%%
tag := "systems-interface-and-contrast"
%%%

## Check assets and controls
%%%
tag := "systems-check-assets-and-controls"
%%%

- Use `Assembly.appearance` after checking `Assembly.issues`. It follows a mounting path and compares the material and color on the same part.
- Define persistent music and effects in `Presentation.active` and one-shot animations in `cues`. The contract expects stops in old list order, starts in new list order, then one-shot events. Shared tracks continue. It checks asset and channel bindings on both sides. Use `Presentation.missingCues` to check required channels across declared transitions, including edges outside a test run. Use `System.breach` to locate the first missing stop or cue.
- Supply a widget ID, control, point and action to `Panel.diagnose`. A disabled overlay can block another widget. `diagnose_sound` connects a passing probe to the real input binding. Use `Panel.accessible` to search for a state where a required target fails.
- Use `Panel.unnamed` for blank labels and `Panel.focusAudit` for keyboard or controller routes. The audit respects first-match priority before excluding edges through hidden or disabled widgets. These checks cover the supplied probes, labels and focus graph. They leave screen reader behavior and rendered contrast for separate tests.

## Decode linear RGB bytes
%%%
tag := "systems-linear-rgb-bytes"
%%%

Use `RGB.relativeLuminance` when the asset format specifies how to decode each byte to linear light in the sRGB primaries. For bytes already linear in intensity, divide by 255. For encoded sRGB bytes, use {ref "systems-check-opaque-srgb-colors"}[the sRGB decoder].

Import `Gamelib.Presentation.RGB`.

```lean
namespace SystemsExamples.LinearRGBBytes
open Gamelib

def linear (v : UInt8) : Rat := (v.toNat : Rat) / 255
def green : RGB := ⟨0,255,0⟩

#guard green.relativeLuminance linear == some (7152/10000)
#guard (RGB.mk 85 85 85).relativeLuminance linear == some (1/3)
#guard green.relativeLuminance (fun v => (v.toNat : Rat) / 100) == none
end SystemsExamples.LinearRGBBytes
```

The last decoder maps 255 above one. A single channel outside the closed unit interval rejects the color before weighting. `RGB.relativeLuminance_bounds` proves that every successful result lies between zero and one, inclusive.

## Check opaque sRGB colors
%%%
tag := "systems-check-opaque-srgb-colors"
%%%

Use `SRGB.contrast` for two opaque 8-bit sRGB colors. At a minimum ratio of 9/2, changing all three channels by one can change the result.

Import `Gamelib.Interaction.SRGB`.

```lean
namespace SystemsExamples.CheckOpaqueSrgbColors
open Gamelib

def white : RGB := ⟨255,255,255⟩
def gray (v : UInt8) : RGB := ⟨v,v,v⟩

#guard SRGB.contrast (gray 118) white (9/2) == .pass
#guard SRGB.contrast (gray 119) white (9/2) == .fail
#guard SRGB.contrast (gray 118) white (9/2) 2 == .uncertain
#guard SRGB.iterationsFor (9/2) (1/1000) == some 17
#guard SRGB.uncertaintyBound (9/2) 16 ≥ 1/1000
#guard SRGB.uncertaintyBound (9/2) 17 < 1/1000
def blue : RGB := ⟨55,114,210⟩
#guard SRGB.rampContrast (gray 0) blue white (9/2) 17 == .uncertain
#guard SRGB.rampContrast (gray 0) blue white (9/2) 26 == .fail
end SystemsExamples.CheckOpaqueSrgbColors
```

The last argument controls precision and defaults to 24 bisections. The [sRGB conversion in the W3C contrast definition](https://www.w3.org/WAI/WCAG22/Understanding/contrast-minimum.html) raises a normalized value to the power 12/5. `SRGB.channel` bounds that result by comparing fifth powers against a twelfth power. `channel_spec` proves both bounds, and `luminance_width` bounds the width of the weighted interval by `1 / 2^iterations`.

`SRGB.contrast_spec` proves that a pass or failure holds for every pair of rational luminances inside the computed intervals. Increase the iteration count if the result is `.uncertain`. An exact boundary may remain unresolved. A threshold below one returns `.invalid`. For a translucent backplate, use the linear-light model below.

Use {name Gamelib.SRGB.iterationsFor}`iterationsFor` to choose a precision before checking a palette. It returns the least number of bisections that makes {name Gamelib.SRGB.uncertaintyBound}`uncertaintyBound` strictly smaller than the requested margin. A minimum below one or a nonpositive margin returns `none`. The margin uses contrast ratio units.

For a minimum of `9/2`, an uncertain result after 17 bisections puts the exact ratio less than `1/1000` from the minimum. Many pairs resolve sooner. The same bound covers translucent ink and the lowest contrast over a linear-light background transition. The margin never changes the pass threshold. In the blue-to-white transition above, black text gets an uncertain verdict at 17 bisections and fails at 26.

The optional mathlib project in `proofs/` checks the real contrast ratios. Import `GamelibProofs.SRGB` there. In the `Gamelib.SRGB` namespace, `contrast_real` proves that gray 118 on white reaches `9/2` and gray 119 falls below it when applied to the two definite verdicts above. `inkContrast_real` covers linear-light blending and `rampContrast_real` covers the full closed background interval. A failing transition can include a luminance that no rendered frame samples.

### Decode a single channel
%%%
tag := "systems-srgb-channel"
%%%

Codes zero through ten and pure white have exact values at every precision. Each bisection halves the interval for other codes. The full `Gamelib.Interaction.SRGB` module also exports these channel definitions.

Import `Gamelib.Interaction.SRGB.Channel`.

```lean
namespace SystemsExamples.ChannelBounds
open Gamelib.SRGB

#guard channel 0 0 == ⟨0,0⟩
#guard channel 255 0 == ⟨1,1⟩
#guard (channel 10).low == (channel 10).high
#guard (channel 11 6).high - (channel 11 6).low == 1/64

example (v : UInt8) :
    (channel v 6).low ≤ (channel v 24).low ∧ (channel v 24).high ≤ (channel v 6).high :=
  channel_refines v (by decide)
end SystemsExamples.ChannelBounds
```

## Check translucent sRGB colors
%%%
tag := "systems-translucent-srgb"
%%%

A half-opacity white icon on black reaches a contrast ratio of 11. Reversing the colors gives only 21/11. Both pixels have the same blended luminance, but the background changes.

Import `Gamelib.Interaction.SRGB`.

```lean
namespace SystemsExamples.TranslucentIcon
open Gamelib

def gray (v : UInt8) : RGB := ⟨v,v,v⟩
#guard SRGB.inkContrast (gray 255) (gray 0) (1/2) 11 == .pass
#guard SRGB.inkContrast (gray 0) (gray 255) (1/2) 2 == .fail
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) 3 2 == .uncertain
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) 3 == .pass
#guard SRGB.inkContrast (gray 255) (gray 0) (3/2) 2 == .invalid

-- The same pair straddles the threshold at 11 bisections.
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) (67/20) 11 == .uncertain
#guard SRGB.inkContrast (gray 118) (gray 255) (9/10) (67/20) 12 == .pass

example (ink scene : RGB) (opacity ratio : Rat)
    (ok : SRGB.inkContrast ink scene opacity ratio 6 = .pass) :
    SRGB.inkContrast ink scene opacity ratio 24 = .pass := by
  rw [SRGB.inkContrast_stable ink scene opacity ratio (show 6 ≤ 24 by decide)
    (by simp [ok]),ok]
end SystemsExamples.TranslucentIcon
```

Pass the foreground, opaque background, opacity and minimum ratio in that order. Use this check when the renderer blends in linear light. The same background luminance enters both the blend and the ratio. The minimum is inclusive. Opacity must lie between zero and one inclusive and the minimum must be at least one.

Increase the final argument to narrow the luminance intervals. The default is 24 bisections. A threshold on an interval boundary can remain uncertain. {name Gamelib.SRGB.inkContrast_spec}`inkContrast_spec` proves definite results for every rational luminance pair in the intervals. At opacity one, {name Gamelib.SRGB.inkContrast_opaque}`inkContrast_opaque` gives the same verdict as `SRGB.contrast` at the same precision.

With fixed colors, opacity and threshold, increasing precision preserves every verdict except that `uncertain` can become definite. The computed channel and luminance intervals can only shrink. See {name Gamelib.SRGB.contrast_stable}`contrast_stable`, {name Gamelib.SRGB.inkContrast_stable}`inkContrast_stable` and {name Gamelib.SRGB.rampContrast_stable}`rampContrast_stable`.

For requests of 12 or more bisections, compiled checks try six first. An uncertain result triggers another comparison at the requested precision. The decoder stores intervals at six and 24 bisections for each byte on demand. For example, a request for 25 bisections starts from the 24-step interval and performs one more bisection. Lean proves that resuming and starting from scratch give the same bounds.

## Check a background transition behind a label
%%%
tag := "systems-check-a-background-transition-behind-a-label"
%%%

A gray label clears a contrast ratio of 4 on both black and white. During a linear-light crossfade between those backgrounds, the scene reaches the label’s luminance. The ratio drops to 1.

Import `Gamelib.Interaction.SRGB`.

```lean
namespace SystemsExamples.CheckABackgroundTransitionBehindALabel
open Gamelib

def gray (v : UInt8) : RGB := ⟨v,v,v⟩
#guard SRGB.contrast (gray 118) (gray 0) 4 == .pass
#guard SRGB.contrast (gray 118) (gray 255) 4 == .pass
#guard SRGB.rampContrast (gray 118) (gray 0) (gray 255) 4 == .fail

-- White text stays readable when the background stops at gray 118.
#guard SRGB.rampContrast (gray 255) (gray 0) (gray 118) (9/2) == .pass
#guard SRGB.rampContrast (gray 255) (gray 0) (gray 119) (9/2) == .fail
end SystemsExamples.CheckABackgroundTransitionBehindALabel
```

Use `rampContrast` for constant opaque text over a background that covers the closed luminance interval between two opaque colors. The order of the endpoints does not matter. For a hard cut, check the two colors separately. Interpolating encoded sRGB bytes can follow a different luminance path.

`rampContrast_spec` connects each definite verdict to `Contrast.passes` for every rational choice of luminances inside the three decoding bounds. A failure means some background in the interval misses the threshold. It does not identify a rendered frame. Increase the optional bisection count for an uncertain verdict.

## Locate unreadable ticks over layered backgrounds
%%%
tag := "systems-locate-unreadable-ticks-over-layered-backgrounds"
%%%

An opaque label has luminance `1/5` and requires a contrast ratio of 4. The background rises from black to white over 80 ticks. At ticks 1 and 76 the ratio equals 4, so both ticks pass. An opaque black panel restores contrast at ticks 4 and 5.

Import `Gamelib.Interaction.LightLayer`.

```lean
namespace SystemsExamples.LocateUnreadableTicksOverLayeredBackgrounds
open Gamelib

def view : Window := ⟨0,81,by decide⟩
def ramp : LightLayer := {slot := view, shade := 1, fade := {rise := 80}}
def panel : LightLayer := {slot := ⟨4,6,by decide⟩, shade := 0}
def gaps := LightLayer.lowContrast [ramp,panel] 0 (1/5) 4 view
#guard gaps.map (fun w => (w.start,w.stop)) == [(2,4),(6,76)]
#guard Window.totalTicks gaps == 72
#guard Window.continuous gaps 70
#guard !Window.continuous gaps 71

-- A one-tick change skips the intermediate luminances.
#guard (LightLayer.lowContrast [{ramp with fade := {rise := 1}}] 0 (1/5) 4 view).isEmpty
end SystemsExamples.LocateUnreadableTicksOverLayeredBackgrounds
```

Supply {ref "audio-count-pulses-after-alpha-blending"}[layers in drawing order], the scene luminance, the ink luminance, the minimum ratio and the observation window. Use linear-light values at one point behind constant opaque text. A scene or ink luminance outside `[0,1]` or a minimum below 1 flags the entire window.

`lowContrast_iff` characterizes the flagged ticks. Each run includes its start and excludes its stop. For valid inputs, `lowContrastTicks_eq` proves the total matches a tick-by-tick count. `lowContrastContinuous_iff` checks for an uninterrupted stretch of at least the requested length. The search skips intervals whose brightness bounds settle the result and can visit every tick in the worst case.

## Fade a label and its background together
%%%
tag := "systems-fade-a-label-and-its-background-together"
%%%

A white label fades in over 10 ticks. The sky behind it fades from black to white over 20 ticks. The label reaches the required ratio of 2 at tick 2 and falls below it at tick 9 as the sky brightens.

Import `Gamelib.Interaction.LightLayer`.

```lean
namespace SystemsExamples.FadeALabelAndItsBackgroundTogether
open Gamelib

def view : Window := ⟨0,21,by decide⟩
def sky : LightLayer := {slot := view, shade := 1, fade := {rise := 20}}
def label : LightLayer := {slot := view, shade := 1, fade := {rise := 10}}
def gaps := label.fadingGaps [sky] 0 2 view

#guard label.ratioAt [sky] 0 2 == 11/5
#guard gaps.map (fun w => (w.start,w.stop)) == [(0,2),(9,21)]
#guard (label.readableRuns [sky] 0 2 view).map (fun w => (w.start,w.stop)) == [(2,9)]
#guard Window.totalTicks gaps == 14
#guard Window.continuous gaps 12
#guard !Window.continuous gaps 13
end SystemsExamples.FadeALabelAndItsBackgroundTogether
```

Pass the foreground separately. `ratioAt` compares the composite with the label against the same scene without it. The foreground opacity equals its fade gain times its configured opacity. Outside its slot the ratio is 1. Choose the observation window to cover the ticks when the label must be readable.

`fadingGaps_spec` proves that the runs are separate and cover exactly the failing ticks. Invalid scene luminance or a target below 1 flags the whole window. `readableRuns` returns the complementary intervals and gives an empty list for invalid inputs. Use these intervals to {ref "text-keep-captions-readable-through-background-effects"}[budget caption reading time]. For valid inputs, `fadingGapTicks_eq` and `fadingGapContinuous_iff` justify the total and uninterrupted duration checks. The search uses `SRGB.compareBounds` on linear luminance intervals. It {ref "audio-sample-a-timeline-by-subdividing-windows"}[subdivides uncertain windows] until it can decide the result.

## Repair a shared UI palette
%%%
tag := "systems-repair-a-shared-ui-palette"
%%%

A menu uses the same text color on idle and focused buttons. The existing gray fails on both white backgrounds. Recoloring the text once fixes both states. Changing both backgrounds would take two edits.

Import `Gamelib.Interaction.Palette`.

```lean
namespace SystemsExamples.RepairASharedUiPalette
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
private def checkResult1 : Bool :=
  match menu.repair with
    | some xs => menu.changed xs == [text] && menu.resolve xs text == black &&
        (menu.issues (menu.resolve xs)).isEmpty
    | none => false
#guard checkResult1

def cost (role : Role) := if role == text then 5 else 1

private def checkResult2 : Bool :=
  match menu.repairWith cost with
    | some xs => menu.changed xs == [idle,focused] && menu.changeCost cost xs == 2 &&
        menu.resolve xs text == gray && (menu.issues (menu.resolve xs)).isEmpty
    | none => false
#guard checkResult2

def charcoal : RGB := ⟨48,48,48⟩
def theme := {menu with choices := fun role =>
  if role == text then [gray,black,charcoal] else [white]}

def price (role : Role) (c : RGB) : Nat :=
  if c == theme.original role then 0 else if c == charcoal then 1 else 4

private def checkResult3 : Bool :=
  (theme.choose price).any fun (xs,total) =>
    total == 1 && theme.resolve xs text == charcoal
#guard checkResult3
end SystemsExamples.RepairASharedUiPalette
```

Import `Gamelib.Interaction.Palette.Basic` to audit a fixed palette without loading the search algorithms. Each requirement gives two roles and an inclusive minimum contrast ratio. Reuse a role to share one color across widgets or states. Include the original color in its choices to allow keeping it, or supply only that color to lock it. Roles absent from all pairs keep their original colors.

`Palette.issues` reports each failed, unresolved or invalid comparison in declaration order. `repair` selects only definite passes at the configured precision. A result of `none` excludes every assignment with definite passes among the supplied choices. Increasing `iterations` can resolve uncertain comparisons. Empty candidate lists for referenced roles and invalid thresholds also prevent a solution.

`repair_spec` proves that the chosen assignment minimizes the number of changed roles. Equal-cost assignments can differ in hue. `repair_contrast` proves that the resolved colors satisfy each declared comparison throughout their computed luminance bounds. The search can grow exponentially with the number of roles.

### Budget for shared colors
%%%
tag := "systems-budget-for-shared-colors"
%%%

Changing the shared text costs five units in this example. Each background costs one. `repairWith cost` keeps the gray text and changes both backgrounds to black for two units. `changeCost` charges each changed role once even when several comparisons use it. A zero cost permits a free change. To forbid changes, give that role a single choice.

`repairWith_spec` proves minimum cost among assignments that pass every comparison. `repairWith_budget_iff` proves that a valid assignment fits the budget exactly when the returned solution fits it. `repairWith_contrast` gives the same luminance guarantee as `repair_contrast`. The cost depends on the role and applies to any replacement color. Ties can yield different numbers of edits.

See the example in {ref "systems-repair-a-shared-ui-palette"}[Repair a shared UI palette].

### Price individual colors
%%%
tag := "systems-price-individual-colors"
%%%

Use `Palette.choose` when some replacements cost more than others. In the example, the backgrounds stay white. Both black and charcoal pass the contrast checks. Charcoal costs one unit and black costs four. The function charges for each referenced role once, including unchanged colors. Set the original color's price to zero to keep it for free.

`choose_spec` proves that every selected pair passes and that the total is minimal among the declared choices. A result of `none` rules out all assignments with definite passes at the chosen precision.

See the example in {ref "systems-repair-a-shared-ui-palette"}[Repair a shared UI palette].

### Check a palette budget at low precision
%%%
tag := "systems-palette-budget-precision"
%%%

Gray text costs one unit and black costs four. The white background is free. With two iterations, the contrast check leaves gray unresolved. A budget of four buys a definite pass. A budget of one leaves a candidate to check again.

Import `Gamelib.Interaction.Palette`.

```lean
namespace SystemsExamples.PaletteBudget
open Gamelib

def black : RGB := ⟨0,0,0⟩
def white : RGB := ⟨255,255,255⟩

def plan (v : UInt8) (n : Nat) : Palette Nat where
  pairs := [(0,1,9/2)]
  original := fun i => if i == 0 then ⟨v,v,v⟩ else white
  choices := fun i => if i == 0 then [⟨v,v,v⟩,black] else [white]
  iterations := n

def price (i : Nat) (c : RGB) : Nat :=
  if i == 1 then 0 else if c == black then 4 else 1

#guard ((plan 118 2).choosePlausible price).map Prod.snd == some 1
#guard ((plan 118 2).choose price).map Prod.snd == some 4
#guard (plan 118 2).checkBudget price 4 == .within [(0,black),(1,white)] 4
#guard (plan 118 2).checkBudget price 1 == .uncertain [(0,⟨118,118,118⟩),(1,white)] 1
#guard (plan 118 24).checkBudget price 1 == .within [(0,⟨118,118,118⟩),(1,white)] 1
#guard (plan 119 2).checkBudget price 1 == .uncertain [(0,⟨119,119,119⟩),(1,white)] 1
#guard (plan 119 24).checkBudget price 1 == .impossible

end SystemsExamples.PaletteBudget
```

`checkBudget` includes the limit and prefers the cheapest definite pass. If none fits, `.uncertain` returns the cheapest affordable selection with no failed or invalid comparisons. At 24 iterations gray 118 passes and gray 119 fails. An unresolved selection can also stay unresolved.

`choose_bounds` proves that when both searches succeed, any definite minimum found after increasing only the iteration count lies between the prices from `choosePlausible` and `choose`, inclusive. The selected colors can change. `Palette.totalPrice` sums every listed choice, including unchanged colors.

`checkBudget_impossible` rules out an affordable definite pass at every higher precision with the same inputs. Invalid thresholds and missing choices also yield `.impossible`. Use `diagnose` to check those inputs before raising the budget.

### Isolate conflicting palette requirements
%%%
tag := "systems-isolate-conflicting-palette-requirements"
%%%

Three roles must contrast with one another, but only black and white are available. Each pair works alone. All three pairs together require a third color. A separate caption requirement plays no part in the conflict.

Import `Gamelib.Interaction.Palette`.

```lean
namespace SystemsExamples.IsolateConflictingPaletteRequirements
open Gamelib

def triangle : Palette String where
  pairs := [("caption","sky",3),("text","fill",3),
            ("fill","outline",3),("outline","text",3)]
  original := fun _ => ⟨0,0,0⟩
  choices := fun _ => [⟨0,0,0⟩,⟨255,255,255⟩]

#guard triangle.diagnose == .conflict
  [("text","fill",3),("fill","outline",3),("outline","text",3)]
end SystemsExamples.IsolateConflictingPaletteRequirements
```

`Palette.diagnose` checks for an invalid ratio first, then an empty candidate list for a referenced role. It returns the first such pair or role in declaration order. Otherwise it reports one of three outcomes.

- `.ready xs` gives a minimum-edit selection with definite passes.
- `.uncertain xs` gives a provisional assignment. No selection has definite passes for every pair. Inspect `p.issues (p.resolve xs)` and increase `iterations` before using it.
- `.conflict core` gives a subsequence that remains impossible even if every uncertain comparison is allowed. Removing any one requirement from the core admits an assignment under that same assumption. Other independent conflicts may remain in the full palette.

`Palette.diagnose_spec` proves these assignment and conflict properties. Input order can affect which conflict appears. The core is minimal under deletion and may be longer than another conflict.

## Check HUD contrast over a changing scene
%%%
tag := "systems-check-hud-contrast-over-a-changing-scene"
%%%

A caption can disappear during a fade even if it passes at both ends. For opaque text, the worst background in a closed luminance interval is the point closest to the text luminance. `Contrast.passes_iff` proves that checking this point covers every rational luminance in the interval.

Import `Gamelib.Interaction.Contrast`.

```lean
namespace SystemsExamples.CheckHudContrastOverAChangingScene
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
end SystemsExamples.CheckHudContrastOverAChangingScene
```

The four inputs are foreground luminance, darkest scene, brightest scene and minimum ratio. White text over a black backplate at opacity `49/60` reaches exactly `9/2` against the brightest scene. `firstOpacity` tries the supplied choices in order and skips invalid values. Supply ascending choices for the smallest passing value on that list.

`Contrast.ratio` and `RGB.relativeLuminance` use the [W3C contrast and luminance formulas](https://www.w3.org/WAI/WCAG22/Understanding/contrast-minimum.html). See {ref "systems-linear-rgb-bytes"}[Decode linear RGB bytes] for a custom decoder. The ratio comparison uses exact fractions without rounding. Choose a threshold for each control.

`Panel.contrastIssues` reports missing styles, invalid ranges and low ratios for all visible widgets, including disabled ones. A low-ratio issue carries the widget ID, worst background, actual ratio and threshold. Use `Panel.readable` with `System.violation` to find actions that expose a failing state.

`Contrast.overlay_passes` covers a uniform panel composited in linear light over the declared scene range. Check the range against rendered frames, especially with post-processing, translucent text or a different blending space.

## Check text opacity during a fade
%%%
tag := "systems-check-text-opacity-during-a-fade"
%%%

A white caption fades over a black panel. At panel opacity `9/10`, a scene ranging from black to white produces background luminances from `0` to `1/10`. The caption can fade to `7/12` opacity and still meet a contrast ratio of `9/2` throughout the scene.

Import `Gamelib.Interaction.Contrast.Basic`.

```lean
namespace SystemsExamples.CheckTextOpacityDuringAFade
open Gamelib

def scene : Contrast := ⟨1,0,1,9/2⟩
def caption := scene.overlay 0 (9/10)

#guard (caption.bind Contrast.minimumInkOpacity) == some (7/12)
#guard caption.any (fun c => c.fadePasses 1 (7/12))
#guard caption.any (fun c => !c.inkPasses (7/12 - 1/1000))
#guard scene.minimumInkOpacity == none
end SystemsExamples.CheckTextOpacityDuringAFade
```

`minimumInkOpacity` computes the exact lowest passing foreground opacity. It returns `none` for invalid inputs or when even opaque text fails. `firstOpacity` instead selects a panel opacity from a supplied list. Keep the two opacity values separate.

`inkPasses_iff` covers every rational background luminance in the declared range. `fadePasses_iff` covers every rational foreground opacity between the endpoints in either direction. Both endpoints must lie in `[0,1]`. These checks assume uniform linear-light blending. For an animation that overshoots its keyframes, supply the actual opacity extrema.

## Find the first unreadable tick on a panel
%%%
tag := "systems-find-the-first-unreadable-tick-on-a-panel"
%%%

A caption appears at tick 100 and disappears at tick 140. Its opacity rises and falls over 12 ticks on each side. The reading requirement can exclude the faint ends of the animation. Extending the requirement by one tick exposes a failure during the fade out.

Import `Gamelib.Interaction.TextFade`, `Gamelib.Verification.Search`.

```lean
namespace SystemsExamples.FindTheFirstUnreadableTickOnAPanel
open Gamelib

def caption : TextFade where
  contrast := ⟨1,0,1/10,9/2⟩
  display := Window.mk 100 140
  required := Window.mk 107 134
  fade := ⟨12,12⟩

#guard (caption.readableWindow.map fun w => (w.start,w.stop)) == some (107,134)
#guard caption.firstMiss == none

def hud : Panel String Bool Unit Unit where
  viewport := ⟨0,0,800,600⟩
  widgets := [{id := "caption",frame := ⟨100,480,600,80⟩,handle := fun _ _ => none}]

def style (extended : Bool) (_ : String) : Option TextFade :=
  some (if extended then {caption with required := Window.mk 107 135} else caption)

#guard hud.fadeIssues style true == [.low "caption" 134 (1/2) (7/12)]
def game : System Bool Bool Unit := ⟨false,fun _ a => some ⟨a,[]⟩⟩
#guard (game.violation [false,true] 1 [hud.readableFades style]).map (·.actions) == some [true]
end SystemsExamples.FindTheFirstUnreadableTickOnAPanel
```

Both windows exclude their stop tick. At tick 134 the caption has opacity `1/2` and needs `7/12`. `TextFade.readableWindow` uses the linear ramps of `Fade.gain` to compute the exact interval without iterating over the display duration. Overlapping ramps use the lower opacity. `readableWindow_iff` and `firstMiss_iff` relate the results to checks at each tick.

`Panel.fadeIssues` reports one issue per failing visible widget in declaration order, including disabled widgets. Missing styles and invalid contrast inputs take priority. For a valid style, `.outside` identifies a required tick outside the display, `.unattainable` means even opaque text fails, and `.low` gives the actual and minimum opacity. `Panel.readableFades_iff` covers every required tick for the widgets visible in the supplied context. The context fixes the schedule and background range for the whole check.

# Feedback and playback
%%%
tag := "systems-feedback-and-playback"
%%%

## Check response delays and repeated flashes
%%%
tag := "systems-check-response-delays-and-repeated-flashes"
%%%

A pickup at tick 10 needs one flash within two ticks. The HUD also allows at most one flash in any three consecutive frames.

Import `Gamelib.Presentation.Feedback.Rules`, `Gamelib.Time.Schedule.Quota`.

```lean
namespace SystemsExamples.PickupFlash
open Gamelib

def rule : CueRule Nat String String :=
  ⟨⟨10, 7⟩, "hud", ["flash"], ⟨0, 2, by decide⟩, ⟨1, 1, by decide⟩⟩
def flash (tick : Nat) : Timed Nat (Cue Nat String String) :=
  ⟨tick, ⟨7, "hud", "flash"⟩⟩

#guard rule.satisfied [flash 12]
#guard !rule.satisfied [flash 13]
#guard !rule.satisfied [flash 10, flash 12]
#guard rule.satisfied [flash 12, flash 13]

def cap : Quota := ⟨3, ⟨0, 1, by decide⟩, by decide⟩
def frames := [false, false, true, true, false]
#guard cap.violations id frames == [1, 2]
#guard cap.blocks id frames == []
#guard cap.blocks id [false, false, false, true, true, false] == [3]
#guard cap.violations id [true, false, false, true] == []
#guard cap.violations id [true, true] == []
end SystemsExamples.PickupFlash
```

{name Gamelib.CueRule.satisfied}`CueRule.satisfied` counts the flash at tick 12 and ignores the late flash at tick 13. The five samples in `frames` cover ticks 10 through 14. The allowed count is the closed interval from zero to one, so either count passes.

Both checks report zero-based start positions. {name Gamelib.Quota.violations}`Quota.violations` checks every complete three-frame window. The windows starting at positions 1 and 2 each contain both flashes. {name Gamelib.Quota.blocks}`Quota.blocks` checks disjoint blocks starting at positions 0, 3 and so on. The first block has one flash, and the last two frames form an incomplete block that the check skips. With six frames, a second complete block can fail at position 3.

## Find the first missing feedback channel
%%%
tag := "systems-find-missing-feedback-channel"
%%%

Opening a chest should flash the HUD, play a chime and emit sparks. The design lists all three cues. The playback log starts a persistent sound instead of playing the chime once.

Import `Gamelib.Presentation.Lifecycle`, `Gamelib.Verification.Branch.Issues`.

```lean
namespace SystemsExamples.ChestFeedback
open Gamelib

def design : Presentation Bool String String String where
  catalog := ⟨[("flash", ["hud"]), ("chime", ["sound"]), ("sparks", ["fx"])]⟩
  active := fun _ => []
  cues := fun _ action _ =>
    if action == "open" then [⟨"hud","flash"⟩, ⟨"sound","chime"⟩, ⟨"fx","sparks"⟩] else []

def required (e : Edge Bool String) :=
  if e.action == "open" then ["hud", "sound", "fx"] else []

def game : Gamelib.System Bool String (Playback String String) where
  initial := false
  step s a :=
    if a == "unlock" then some ⟨true, []⟩
    else if s && a == "open" then
      some ⟨true, [.once ⟨"hud","flash"⟩, .start ⟨"sound","chime"⟩, .once ⟨"fx","sparks"⟩]⟩
    else none

def inputs := ["unlock", "open"]
#guard game.findStepIssues (design.plannedGaps required) inputs 2 == .unreachable
#guard game.findStepIssues (design.playbackGaps required) inputs 1 == .cutoff
#guard game.findStepIssues (design.playbackGaps required) inputs 2 == .found ["unlock", "open"]
#guard game.inspectLast [] (design.playbackGaps required) inputs == some ["sound"]
#guard game.inspectLast [] (design.playbackGaps required) ["open"] == none

def logInputs := ["unlock", "open", "open", "close", "open"]
#guard game.stepReports (design.playbackGaps required) logInputs ==
  [.issues 1 "open" ["sound"], .issues 2 "open" ["sound"], .rejected 3 "close"]
#guard (game.stepReports (design.playbackGaps required) logInputs).map
    (Gamelib.System.StepReport.map String.length) ==
  [.issues 1 "open" [5], .issues 2 "open" [5], .rejected 3 "close"]
#guard game.stepReports (design.plannedGaps required) logInputs ==
  [.rejected 3 "close"]

example {path : List String} (listed : ∀ a ∈ path, a ∈ inputs)
    {out : Change Bool (Playback String String)} (run : game.replay path = some out) :
    game.stepReports (design.plannedGaps required) path = [] := by
  apply game.findStepIssues_reports (design.plannedGaps required) (limit := 2) _ listed run
  rw [show game.findStepIssues (design.plannedGaps required) inputs 2 =
    .unreachable by native_decide]
  trivial
end SystemsExamples.ChestFeedback
```

{name Gamelib.System.findStepIssues}`System.findStepIssues` finds a shortest accepted trace ending in a nonempty report. The limit includes the final action. An unreachable result rules out failures using the supplied inputs. A cutoff covers only the given depth. An invalid certificate gives no guarantee.

Use {name Gamelib.System.stepReports}`System.stepReports` to check a recorded session. Both opens lack the chime. The game rejects closing the chest at index three, so the final open never runs. Indices start at zero and include clean steps. The report keeps earlier failures and preserves the order and duplicates in each step’s list.

{name Gamelib.System.findStepIssues_reports}`System.findStepIssues_reports` proves that an accepted replay within the search bound has an empty report when it uses only the searched inputs. The design check above covers all lengths. It still reports the rejected close on the recorded session. {name Gamelib.System.stepReports_rejected_iff}`System.stepReports_rejected_iff` relates rejection to replay failure independently of the search.

{name Gamelib.Presentation.plannedGaps}`Presentation.plannedGaps` checks the design for the executed transition. {name Gamelib.Presentation.playbackGaps}`Presentation.playbackGaps` counts only one-shot commands from that step. A channel needs at least one asset with a unique catalog entry that supports the channel. The report lists each missing channel once, in request order. These checks do not enforce exact cue counts or timing.

For a transition table, pass {name Gamelib.Transitions.system}`Transitions.system` to the search and supply all table actions. Use {name Gamelib.Presentation.missingCues}`Presentation.missingCues` to inspect every declared row, including unreachable rows and rows hidden by earlier matches.

## Locate the first incorrect playback command
%%%
tag := "systems-playback-command-difference"
%%%

A pickup should flash the HUD and play a chime. The game plays the error tone instead. Both sounds have valid catalog entries for the sound channel, so checking channel coverage alone passes.

Import `Gamelib.Presentation.Lifecycle`, `Gamelib.Verification.Branch.Issues`.

```lean
namespace SystemsExamples.PickupTone
open Gamelib

def design : Presentation Unit Unit String String where
  catalog := ⟨[("flash", ["hud"]), ("chime", ["sound"]), ("error", ["sound"])]⟩
  active := fun _ => []
  cues := fun _ _ _ => [⟨"hud","flash"⟩, ⟨"sound","chime"⟩]

def output : Change Unit (Playback String String) :=
  ⟨(), [.once ⟨"hud","flash"⟩, .once ⟨"sound","error"⟩]⟩
def game : Gamelib.System Unit Unit (Playback String String) :=
  ⟨(), fun _ _ => some output⟩

#guard design.playbackGaps (fun _ => ["hud","sound"]) () () output == []
#guard game.findStepIssues design.issues [()] 1 == .found [()]
#guard game.inspectLast [] design.issues [()] ==
  some [.command ⟨1, some (.once ⟨"sound","chime"⟩), some (.once ⟨"sound","error"⟩)⟩]
#guard design.issues () () ⟨(), design.expected () () ()⟩ == []
end SystemsExamples.PickupTone
```

The command index starts at zero within the final step. A missing actual value means the game stopped emitting commands early. A missing expected value marks an extra command. {name Gamelib.Presentation.command_spec}`Presentation.command_spec` proves that all earlier commands on that step agree.

{name Gamelib.Presentation.issues}`Presentation.issues` also checks duplicate persistent tracks and invalid catalog bindings, even if the game follows the design exactly. {name Gamelib.Presentation.issues_eq_nil_iff}`Presentation.issues_eq_nil_iff` proves that the report is empty exactly when the presentation contract passes. To check channel coverage without requiring the same asset or order, use the {ref "systems-find-missing-feedback-channel"}[channel checks].

## Reuse one catalog across transitions
%%%
tag := "systems-prepare-presentation"
%%%

A menu uses the same catalog for every button. Build the index once before searching for a missing sound. Two rows claim asset 9, so selecting the second button fails the binding check.

Import `Gamelib.Presentation.Lifecycle`, `Gamelib.Verification.Branch.Issues`.

```lean
namespace SystemsExamples.MenuCatalog
open Gamelib

def menu : Presentation Unit Nat String Nat where
  catalog := ⟨[(8, ["sound"]), (9, ["sound"]), (9, ["hud"])]⟩
  active := fun _ => []
  cues := fun _ button _ => [⟨"sound", button⟩]

def checks := menu.prepare
def game : Gamelib.System Unit Nat (Playback String Nat) :=
  ⟨(), fun _ button => some ⟨(), [.once ⟨"sound", button⟩]⟩⟩

#guard checks.ready () 8 ()
#guard !checks.ready () 9 ()
#guard game.findStepIssues checks.issues [8,9] 1 == .found [9]
#guard game.inspectLast [] checks.issues [9] ==
  some [.binding .cue ⟨"sound", 9⟩ .ambiguous]

example : checks.issues = menu.issues := by
  rw [checks, Presentation.prepare_eq]
  rfl
end SystemsExamples.MenuCatalog
```

{name Gamelib.Presentation.prepare}`Presentation.prepare` groups catalog rows by asset ID. Reuse the result for readiness, channel checks, contracts and issue reports. Rebuild it after changing the catalog, active tracks or cue rules. Direct checks scan the catalog and require only equality on IDs.

{name Gamelib.Presentation.prepare_eq}`Presentation.prepare_eq` proves that the prepared and direct checks agree when the ID order is transitive and its equality agrees with Lean equality. The index keeps all rows for each ID. It does not cache the result of a transition.

## Check a complete feedback recording
%%%
tag := "systems-check-a-complete-feedback-recording"
%%%

Import `Gamelib.Presentation.Feedback.Plan`.

```lean
namespace SystemsExamples.CheckACompleteFeedbackRecording
open Gamelib

def bell : CueRule Nat Unit Nat :=
  ⟨⟨100,7⟩,(),[1],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩
def plan : CuePlan Nat Unit Nat := ⟨⟨[(1,[()])]⟩,[bell]⟩
def sounds : Timeline Nat (Cue Nat Unit Nat) := [⟨101,7,(),1⟩,⟨106,7,(),1⟩]
#guard bell.satisfied sounds
#guard plan.issues 106 sounds == [.unexpected 1]
end SystemsExamples.CheckACompleteFeedbackRecording
```

The first bell meets the count. The second falls outside the allowed window. A closed plan requires each output to match at least one rule and every declared variant to resolve in the catalog. Multiple rules may count the same output. Use distinct trigger IDs to separate occurrences. Record through the last inclusive deadline, including for rules that forbid a cue. Error indices start at zero and refer to the original lists.

`CuePlan.issues_iff` connects the detailed report to `accepts`. For accepted recordings, `CuePlan.bound` proves that every emitted asset resolves on its channel.

## Find a shortest feedback recording
%%%
tag := "systems-find-a-shortest-feedback-recording"
%%%

A reward should play once during ticks 10 through 12 and once during ticks 11 through 13. Both rules refer to the same reward. A single bell at tick 11 or 12 satisfies both. If tick 10 already contains a bell, the second bell must wait until tick 13 to avoid exceeding the first rule's cap.

Import `Gamelib.Presentation.CueCompletion.Timing`.

```lean
namespace SystemsExamples.FindAShortestFeedbackRecording
open Gamelib

def bell (tick : Nat) : CueRule String String String :=
  ⟨⟨tick,"reward"⟩,"audio",["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩
def reward : CuePlan String String String :=
  ⟨⟨[("bell",["audio"])]⟩,[bell 10,bell 11]⟩
def sound (t : Nat) : Timed Nat (Cue String String String) :=
  ⟨t,"reward","audio","bell"⟩

#guard reward.lastDeadline == 13
#guard (bell 10).sharesAfter (bell 11) 12
#guard !(bell 10).sharesAfter (bell 11) 13
#guard reward.completionLowerBound 12 [] == 1
#guard reward.completionLowerBound 12 [sound 11] == 0
#guard reward.synthesize? == some [sound 11]
#guard reward.completion? 12 13 [] == some [sound 12]
#guard reward.completion? 11 13 [sound 10] == some [sound 13]
#guard reward.completion? 12 13 [sound 11] == some []
#guard reward.completion? 13 13 [] == none
#guard reward.latestCompletion 10 13 [] == .latest 12 [sound 12]
#guard reward.latestCompletion 11 13 [sound 10] == .latest 13 [sound 13]
#guard reward.latestCompletion 14 13 [sound 11] == .complete
#guard reward.latestCompletion 13 13 [] == .impossible
end SystemsExamples.FindAShortestFeedbackRecording
```

`latestCompletion start through fixed` finds the last tick when the first new output can play. With no bell recorded, the first window forces playback by tick 12. With a bell at tick 10, the remaining window allows tick 13. A complete recording stays complete after the deadline. An unfinished one returns `.impossible` if no additions can satisfy the rules from `start` onward.

`latestCompletion_spec` proves that the additions start at the reported tick and use the fewest outputs among completions starting then. Waiting can increase the count if two rules lose their shared variant.

The search considers the horizon, each deadline and the tick before each window opens. For N rules this gives at most 2N + 1 candidates. Shifting a new output to the end of its interval preserves every rule count. The search uses {ref "controls-measure-the-largest-usable-button"}[`Threshold.greatestAmong?`] to test a logarithmic number of candidates. Each test still has to solve the count constraints.

`synthesize?` returns a shortest recording accepted at the last inclusive deadline. `synthesize_spec` proves that `none` rules out an accepted recording at any horizon. `synthesize_shortest` compares the output count with every accepted recording. The plan uses {ref "systems-check-a-complete-feedback-recording"}[shared counts]. For recordings with exclusive ownership, use {ref "systems-assign-each-cue-to-one-trigger"}[cue assignment].

`completion? start through fixed` preserves all fixed entries and returns only the additions, in time order. Both endpoints are inclusive. Pass the first unobserved tick as `start` to preserve a live recording. The horizon must cover every deadline, even when no additional outputs are needed. `some []` means the fixed entries suffice. `none` means no additions can make the plan accept them. `completion_shortest` proves the returned additions have minimum length.

### Limit the number of new sounds
%%%
tag := "systems-limit-the-number-of-new-sounds"
%%%

A reward needs a coin sound and a rank sound by tick 3. A combined jingle counts for both. A voice line starts at tick 1 and rules out the jingle until the deadline. With one playback left, the jingle must start at tick 0. With two, both short sounds can wait until tick 3.

Import `Gamelib.Presentation.CueCompletion.Curve`.

```lean
namespace SystemsExamples.LimitTheNumberOfNewSounds
open Gamelib

def need (ids : List String) : CueRule String String String :=
  ⟨⟨0,"reward"⟩,"audio",ids,⟨0,3,by decide⟩,⟨1,1,by decide⟩⟩
def quiet : CueRule String String String :=
  ⟨⟨0,"reward"⟩,"audio",["jingle"],⟨1,3,by decide⟩,⟨0,0,by decide⟩⟩
def reward : CuePlan String String String :=
  ⟨⟨[("coin",["audio"]),("rank",["audio"]),("jingle",["audio"])]⟩,
    [need ["coin","jingle"],need ["rank","jingle"],quiet]⟩
def jingle : Timed Nat (Cue String String String) := ⟨0,"reward","audio","jingle"⟩

#guard reward.unmetCount [] == 2
#guard reward.completionLowerBound 0 [] == 1
#guard reward.completionLowerBound 1 [] == 1
#guard reward.completionWithin? 0 3 1 [] == some [jingle]
#guard reward.completionWithin? 1 3 1 [] == none
#guard reward.completionWithin? 1 3 0 [jingle] == some []
#guard reward.latestCompletionWithin 0 3 1 [] == .latest 0 [jingle]
#guard !(reward.canCompleteWithin 1 3 1 [])
#guard reward.canCompleteWithin 1 3 2 []
#guard reward.latestCompletionWithin 1 3 0 [jingle] == .complete
private def checkResult1 : Bool :=
  match reward.completionCurve 0 3 [] with
    | [(0,.impossible),(1,.latest 0 [x]),(2,.latest 3 xs)] =>
      x == jingle && xs.length == 2 && reward.accepts 3 xs
    | _ => false
#guard checkResult1
end SystemsExamples.LimitTheNumberOfNewSounds
```

`unmetCount` sums the missing outputs across rules. Here it returns two because the coin and rank rules each need one sound. A single jingle satisfies both at tick 0. The lower bound stays at one at tick 1 because the two rules still share a variant. The separate silence rule forbids that variant, so the search needs two sounds.

`completionWithin? start through budget fixed` returns the same shortest additions as `completion?` if they fit, and `none` otherwise. An accepted recording needs zero additions, so it yields `some []` even at budget zero.

`canCompleteWithin start through budget fixed` counts each new output once, even when several rules accept it. Fixed entries cost nothing. The budget covers the whole extension. It does not limit simultaneous voices.

`latestCompletionWithin_spec` proves that the first addition plays as late as the budget permits and that the schedule uses the fewest additions at that tick. `completionCurve` includes budget zero and each increase that changes the result. `completionCurve_spec` proves the entries are in increasing budget order and include every change up to the sum of unmet minimum counts. At or above that sum, the budget no longer changes feasibility, the shortest additions or the latest schedule. The proofs are `canCompleteWithin_saturated`, `completionWithin?_saturated` and `latestCompletionWithin_saturated`.

### Choose sounds under a simultaneous voice limit
%%%
tag := "systems-choose-sounds-under-a-simultaneous-voice-limit"
%%%

A pickup needs a chime and a spoken line by tick 2. Both clips last two ticks. A single voice can play the chime at tick 0 and start the line at tick 2. Starting the line at tick 1 would interrupt the chime.

Import `Gamelib.Presentation.CuePool.Choice`.

```lean
namespace SystemsExamples.ChooseSoundsUnderASimultaneousVoiceLimit
open Gamelib

def requiredSound (id : String) : CueRule String String String :=
  ⟨⟨0,"pickup"⟩,"audio",[id],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩
def pickup : CuePlan String String String :=
  ⟨⟨[("chime",["audio"]),("line",["audio"])]⟩,
    [requiredSound "chime",requiredSound "line"]⟩
def play (t : Nat) (id : String) : Timed Nat (Cue String String String) :=
  ⟨t,"pickup","audio",id⟩
def voices : CuePool String String String := ⟨{limit := 1},fun _ => 2⟩
def chime := play 0 "chime"
def early := play 1 "line"
def late := play 2 "line"

#guard pickup.allowed 2 [chime]
#guard !pickup.accepts 2 [chime]
#guard !pickup.allowed 2 [chime,chime]
#guard pickup.accepts 2 [chime,early]
#guard voices.firstOverload? [chime,early] == some 1
#guard voices.loadAt [chime,late] 3 == 1
#guard voices.fits [chime,late]
#guard pickup.chooseCues? 2 [voices] [] [chime,early,late] == some [chime,late]
#guard pickup.chooseCues? 2 [voices] [chime] [early] == none
#guard pickup.chooseCues? 2 [voices] [chime] [early,late] == some [late]
end SystemsExamples.ChooseSoundsUnderASimultaneousVoiceLimit
```

`pickup.allowed 2 [chime]` checks whether the fixed recording already breaks a rule that adding cues cannot repair. The horizon must cover all deadlines, every declared variant must resolve, each fixed cue must match a rule and no count may exceed its maximum. A single chime passes even though the line is missing. A second chime exceeds the maximum. `allowed_of_accepts` proves that every subsequence of an accepted recording passes this check. Passing alone does not guarantee a completion.

`CuePool` uses {ref "audio-limit-overlapping-sounds-and-effects"}[capacity reservations]. A cue occupies its pool from its start up to the exclusive end, even after the last cue deadline. Give unrelated cues duration zero. Each occurrence costs one unit by default. Set `capacity.cost` for weighted demand. Use several pools to check a shared voice limit and individual bus limits together.

`firstOverload_spec` identifies the first tick over the limit. To inspect the overlapping cues, pass `()` and `voices.bookings trace` to `voices.capacity.overloadWindows`.

`chooseCues? through pools fixed options` keeps the fixed recording and returns only additions, in candidate order. Each candidate can be used once. Supply repeated entries for repeated plays. `chooseCues_spec` proves that no shorter subsequence satisfies the plan and all pools. A result of `none` rules out the supplied choices only. The search can still take exponential time.

The search discards offers that serve no unmet minimum. A cue that also serves a fulfilled rule stays eligible if another rule still needs it. The search stops a branch when the fixed recording fails `allowed`, a pool overloads, or even taking all remaining offers would leave a rule short.

### Identify conflicting pool limits
%%%
tag := "systems-identify-conflicting-pool-limits"
%%%

A reward needs one sound. The chime uses two effects voices and the announcement uses two dialogue voices. Each bus has only one voice available. Both choices fit the master bus, so the conflict involves only effects and dialogue.

Import `Gamelib.Presentation.CuePool.Diagnosis`.

```lean
namespace SystemsExamples.IdentifyConflictingPoolLimits
open Gamelib

inductive Bus where
  | master | effects | dialogue
  deriving DecidableEq, Repr

def bus : Bus → CuePool String String String
  | .master => ⟨{limit := 2, cost := fun _ => 2},fun _ => 2⟩
  | .effects => ⟨{limit := 1, cost := fun _ => 2},fun c => if c.asset == "chime" then 2 else 0⟩
  | .dialogue => ⟨{limit := 1, cost := fun _ => 2},fun c => if c.asset == "line" then 2 else 0⟩

def reward : CuePlan String String String :=
  ⟨⟨[("chime",["audio"]),("line",["audio"])]⟩,
    [⟨⟨0,"reward"⟩,"audio",["chime","line"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩]⟩
def chime : Timed Nat (Cue String String String) := ⟨0,"reward","audio","chime"⟩
def line : Timed Nat (Cue String String String) := ⟨2,"reward","audio","line"⟩
def limits : List Bus := [.master,.effects,.dialogue]
def offers := [chime,line]

#guard !reward.canChooseCuesWithPools 2 bus limits [] offers
#guard reward.canChooseCuesWithPools 2 bus [.master,.effects] [] offers
#guard reward.diagnosePools 2 bus limits [] [] == .unavailable
#guard reward.diagnosePools 2 bus [.master,.effects] [] offers == .chosen [line]
#guard reward.diagnosePools 2 bus limits [] offers == .conflict [.effects,.dialogue]
#guard reward.poolWitness? 2 bus [.effects,.dialogue] [] offers .dialogue == some ([line],2)
end SystemsExamples.IdentifyConflictingPoolLimits
```

Use `canChooseCuesWithPools` for a yes-or-no answer. Here the effects and dialogue limits together exclude both offers. Dropping the dialogue limit lets the line play. With no labels the cue rules still apply.

`diagnosePools` keeps the fixed recording, offers and cue rules unchanged. It returns a shortest choice on success. The result `.unavailable` means even removing all pool limits leaves no valid choice among the offers. A conflict lists one group of labels that prevents every choice. `diagnosePools_spec` proves that every proper sublist of that group allows a choice. Label order can affect which group appears.

Pass the reported group to `poolWitness?`. A label outside the group returns `none`. Dropping the dialogue limit lets the announcement play. Restoring that limit first overloads dialogue at tick 2. `poolWitness_spec` guarantees a shortest choice under the remaining group and the earliest overload for that choice. Limits outside the group may still block playback.

### Size one pool while keeping the other limits
%%%
tag := "systems-size-one-pool-while-keeping-the-other-limits"
%%%

A reward needs a coin sound and a rank sound. Each takes one voice for two ticks. A layered jingle meets both requirements at once but takes three voices. The individual sounds can share a single voice if the rank sound starts when the coin sound ends.

Import `Gamelib.Presentation.CuePool.Sizing`.

```lean
namespace SystemsExamples.SizeOnePoolWhileKeepingTheOtherLimits
open Gamelib

def need (asset : String) : CueRule String String String :=
  ⟨⟨0,"reward"⟩,"audio",[asset,"jingle"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩
def reward : CuePlan String String String :=
  ⟨⟨[("coin",["audio"]),("rank",["audio"]),("jingle",["audio"])]⟩,
    [need "coin",need "rank"]⟩
def sound (t : Nat) (asset : String) : Timed Nat (Cue String String String) :=
  ⟨t,"reward","audio",asset⟩
def coin := sound 0 "coin"
def rank := sound 2 "rank"
def jingle := sound 0 "jingle"
def offers := [jingle,coin,rank]
def voices : CuePool String String String :=
  ⟨⟨3,fun c => if c.asset == "jingle" then 3 else 1⟩,fun _ => 2⟩

#guard voices.peak [coin,rank] == 1
#guard reward.minimumPool? 2 voices [] [] offers == some (1,[coin,rank])
#guard reward.poolIncrease? 2 voices [] [] offers == some (0,[jingle])

-- Another resource holds one slot for three ticks after each start.
def slot : CuePool String String String := ⟨{limit := 1},fun _ => 3⟩
#guard reward.poolIncrease? 2 (voices.withLimit 1) [slot] [] offers == some (2,[jingle])
#guard reward.minimumPool? 2 voices [slot] [] [coin,rank] == none

-- Start with one voice and one slot. Both limits can now change.
def single := voices.withLimit 1
def increases := reward.poolFrontier 2 single slot [] [] offers
#guard increases == [(0,1),(2,0)]
#guard reward.poolChoice? 2 single slot [] [] offers (0,1) == some [coin,rank]
#guard reward.poolChoice? 2 single slot [] [] offers (2,0) == some [jingle]
#guard reward.poolChoice? 2 single slot [] [] offers (1,0) == none

def affordable (extraVoices extraSlots : Nat) :=
  increases.any fun p => p.1 ≤ extraVoices && p.2 ≤ extraSlots
#guard !affordable 1 0
#guard affordable 1 1
end SystemsExamples.SizeOnePoolWhileKeepingTheOtherLimits
```

`minimumPool? through target others fixed offers` returns the smallest total capacity the target needs. `poolIncrease?` returns the smallest increase above its configured limit. Both minimize the number of additions after minimizing their respective costs. With three voices available, playing the jingle once needs no increase. Reducing the pool to one voice requires two plays.

Each result includes only new cues. Fixed cues still contribute to peak demand. Put the pools whose limits must hold in `others`. The extra slot in the example stays busy through tick 2, so only the jingle works. Without that offer, no voice limit can resolve the slot conflict.

`minimumPool_spec` and `poolIncrease_spec` compare the returned choice with every valid subsequence of the offers. A result of `none` rules out all such choices even with unlimited target capacity. The search uses the peak of the fixed recording as a lower bound and the peak with every offer included as an upper bound. `CuePool.peak_le_iff` relates the peak to the load at every tick.

### Compare two pool upgrades
%%%
tag := "systems-compare-two-pool-upgrades"
%%%

With one voice and one slot in the {ref "systems-size-one-pool-while-keeping-the-other-limits"}[reward example], adding a slot lets the two sounds play in sequence. Adding two voices lets the jingle play instead.

:::table +header
*
  * Extra voices
  * Extra slots
  * Playback
*
  * 0
  * 1
  * Coin at tick 0, rank at tick 2
*
  * 2
  * 0
  * Jingle at tick 0
:::

`poolFrontier through left right others fixed offers` returns the minimal pairs of increases above the two configured limits. To compare total capacities, set both limits to zero with `withLimit 0`. The pools in `others` keep their limits. An empty list means no increase to the two selected pools suffices. A single row `(0,0)` means the current limits suffice.

`poolFrontier_spec` proves that every row is attainable and neither increase can shrink without raising the other. `poolFrontier_covers` proves that every feasible schedule can afford at least one row. For repeated budget checks, keep the rows and use `affordable` as above. `poolChoice_iff` proves that this test agrees with running the search again.

`poolChoice?` returns a shortest choice under the two supplied increases. For a pair from the frontier, `poolChoice_spec` proves that the choice needs exactly those increases. If the budget exceeds a frontier row, pass the full budget to find the shortest choice the extra capacity allows.

### Price pool upgrades
%%%
tag := "systems-price-pool-upgrades"
%%%

A reward can play two sounds in sequence or one layered jingle. The sequence needs one voice and the jingle needs three. If a block of three voices costs seven credits, both choices cost seven. The jingle wins because it needs only one play. With blocks of two, the jingle costs fourteen and the sequence wins.

Import `Gamelib.Presentation.CuePricing`, `Gamelib.Logic.Bands.Diff`.

```lean
namespace SystemsExamples.PricePoolUpgrades
open Gamelib

def rule (asset : String) : CueRule Unit Unit String :=
  ⟨⟨0,()⟩,(),[asset,"jingle"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩
def reward : CuePlan Unit Unit String :=
  ⟨⟨[("coin",[()]),("rank",[()]),("jingle",[()])]⟩,[rule "coin",rule "rank"]⟩
def play (t : Nat) (asset : String) : Timed Nat (Cue Unit Unit String) :=
  ⟨t,(),(),asset⟩
def coin := play 0 "coin"
def rank := play 1 "rank"
def jingle := play 2 "jingle"
def offers := [coin,rank,jingle]
def voices : CuePool Unit Unit String :=
  ⟨⟨0,fun c => if c.asset == "jingle" then 3 else 1⟩,fun _ => 1⟩
def slots : CuePool Unit Unit String := ⟨{limit := 1},fun _ => 3⟩

#guard reward.cheapestUpgrades? 2 [(voices,.blocks 3 7)] [] [] offers == some (7,[jingle])
#guard reward.cheapestUpgrades? 2 [(voices,.blocks 2 7)] [] [] offers == some (7,[coin,rank])

-- Add a setup fee for increasing the slot limit.
def rates := [(voices,Charge.blocks 2 7),(slots,Charge.fixed 4)]
#guard CuePool.upgradeCost rates [coin,rank] == 11
#guard reward.cheapestUpgrades? 2 rates [] [] offers == some (11,[coin,rank])
#guard reward.chooseCuesWhere? 2 (.priced rates [] 10) [] offers == none
#guard reward.chooseCuesWhere? 2 (.priced rates [] 14) [] offers == some [jingle]
#guard reward.cheapestUpgrades? 2 rates [slots] [] offers == some (14,[jingle])

#guard reward.cheapestUpgradesWithin? 2 rates [] 1 [] offers == some (14,[jingle])
#guard !reward.canChooseCuesWithin 2 (.priced rates [] 13) 1 [] offers
#guard reward.upgradeCurve 2 rates [] [] offers == [(11,[coin,rank]),(14,[jingle])]
def menu := reward.upgradeIndex 2 rates [] [] offers
#guard menu.lookup 10 == none
#guard menu.lookup 13 == some (11,[coin,rank])
#guard menu.lookup 14 == some (14,[jingle])

-- Compare schedules when the voice block grows from two voices to three.
def plays (fee : Charge) :=
  (reward.upgradeBands 2 [(voices,fee)] [] [] offers).map
    (Band.mapOutput (fun result => result.map Prod.snd))
#guard (Band.diff (plays (.blocks 2 7)) (plays (.blocks 3 7))).map
    (fun row => (row.first,row.stop)) == [(7,some 14)]

-- Render the verified choices as a Markdown table.
def budgetRow (b : Band (Option (Nat × Timeline Nat (Cue Unit Unit String)))) : String :=
  let span := match b.stop with
    | none => s!"{b.first} or more"
    | some stop => if stop == b.first + 1 then toString b.first else s!"{b.first}–{stop-1}"
  match b.output with
  | none => s!"| {span} | No feasible schedule | |"
  | some (price,xs) =>
    let plays := xs.map fun x => s!"{x.event.asset} at tick {x.atTime}"
    let text := if plays.isEmpty then "No additions" else String.intercalate ", " plays
    s!"| {span} | {price} | {text} |"

def budgetTable := String.intercalate "\n"
  (["| Available credits | Actual cost | New plays |","|---|---|---|"] ++
    (reward.upgradeBands 2 rates [] [] offers).map budgetRow)

#eval IO.println budgetTable
end SystemsExamples.PricePoolUpgrades
```

`cheapestUpgrades? through rates hard fixed offers` charges each row for the increase above the configured limit. Use {ref "assets-charge-for-blocks-and-tiers"}[`Charge`] for unit prices, setup fees, blocks or tiers. Repeated rows add their charges. Fixed cues contribute to peak demand, including any increase they already require. Pools in `hard` must stay within their limits.

`cheapestUpgrades_spec` proves that the returned cost is minimal and that no equally affordable choice uses fewer additions. A result of `none` means the offers cannot satisfy the rules and hard limits at any price. The search checks all eligible offers because a larger upgrade can tie a smaller one on price.

Use `chooseCuesWhere?` with `CueConstraint.priced` to minimize plays within a known budget. In the example, fourteen credits allow one play while the cheapest choice needs two. `canChooseCuesWhere` checks feasibility without minimizing plays.

A custom `CueConstraint` supplies a Boolean test and a proof that removing any occurrences preserves a passing result. This lets the search stop after a failure. Put minimum playback counts in the cue rules because removing an occurrence can break a minimum.

### Compare budgets and playback counts
%%%
tag := "systems-compare-budgets-and-playback-counts"
%%%

The {ref "systems-price-pool-upgrades"}[reward example] prints this Markdown table. Raising the budget from eleven to thirteen credits changes nothing. Fourteen credits buy a single play.

:::table +header
*
  * Available credits
  * Actual cost
  * New plays
*
  * 0–10
  * No feasible schedule
  * None
*
  * 11–13
  * 11
  * coin at tick 0, rank at tick 1
*
  * 14 or more
  * 14
  * jingle at tick 2
:::

`upgradeBands` returns one row per budget range. Each row includes its first budget and excludes its stop. A missing stop leaves the range open. An output of `none` means no schedule fits. A result of `some (price,[])` means the fixed recording needs no additions.

`upgradeBands_partitioned` proves that every natural-number budget matches exactly one row. `upgradeBands_resolve` proves that each row returns the same price and schedule as `upgradeIndex`. The example uses simple asset names. Escape Markdown metacharacters and line breaks in external labels before inserting them into table cells.

Use {ref "verification-compare-two-versions-of-a-range-table"}[`Band.diff`] to compare two price lists. The example isolates the voice fee and projects each output to its schedule. Increasing the block size changes playback only for budgets 7 through 13. At 14 credits and above the jingle costs less but playback stays the same.

To build a table from your own thresholds, pass a key function and a list in nondecreasing key order to `Band.fromThresholds`. The last choice at each repeated threshold wins. The table includes a row with no choice before the first positive threshold if no choice starts at zero. An empty list yields one unbounded row with no choice.

Use `cheapestUpgradesWithin? through rates hard cap fixed offers` when the number of new plays has an upper bound. Fixed entries contribute to the price and stay outside the count. `canChooseCuesWithin` checks whether a choice meets both a count cap and a recording constraint.

`upgradeCurve` finds the cheapest schedule, then asks for the cheapest way to use at least one fewer play. It stops when no shorter schedule exists. `upgradeCurve_spec` proves that prices strictly increase, counts strictly decrease and every feasible choice has a row costing no more and using no more plays.

Build `upgradeIndex` once when comparing several budgets for the same inputs. `lookup` returns the actual charge and the new plays. `upgradeIndex_spec` proves that the result uses the fewest affordable plays and breaks ties by lower cost. A result of `none` means the budget cannot cover any valid choice.

### Estimate the number of missing outputs
%%%
tag := "systems-estimate-the-number-of-missing-outputs"
%%%

`r.sharesAfter s start` checks whether a single output at or after `start` can count for both rules. Their cause, channel, permitted assets and absolute time windows must allow a common choice. The test includes both endpoints. In the reward example, tick 12 is the last shared tick. This check ignores count limits and catalog bindings.

`completionLowerBound start fixed` adds the unmet minimums for a group of rules that cannot share any future output. It considers rules in reverse declaration order and skips any rule whose minimum is already met or that can share an output with a retained rule. `completionLowerBound_le` proves that every valid extension needs at least that many outputs.

The estimate can be low. A broad rule accepting either a bell or a tap can overlap two separate requirements, one for each sound. If the broad rule comes last, the estimate can be one even though the plan needs two sounds. Use `completion?` to get the exact minimum or detect an impossible plan.

See the example in {ref "systems-find-a-shortest-feedback-recording"}[Find a shortest feedback recording].

### Catch a conflict that every pair misses
%%%
tag := "systems-catch-a-conflict-that-every-pair-misses"
%%%

The two required sounds each fit the shared limit on their own. Together they require two outputs, while the cap allows only one.

Import `Gamelib.Presentation.CueConflict`.

```lean
namespace SystemsExamples.CatchAConflictThatEveryPairMisses
open Gamelib

def rule (variants : List String) (count : Interval Nat) : CueRule Unit Unit String :=
  ⟨⟨0,()⟩,(),variants,⟨0,2,by decide⟩,count⟩
def bell := rule ["bell"] ⟨1,1,by decide⟩
def tap := rule ["tap"] ⟨1,1,by decide⟩
def cap := rule ["bell","tap"] ⟨0,1,by decide⟩
def plan (rules : List (CueRule Unit Unit String)) : CuePlan Unit Unit String :=
  ⟨⟨[("bell",[()]),("tap",[()])]⟩,rules⟩

#guard (plan [bell,tap]).synthesize?.isSome
#guard (plan [bell,cap]).synthesize?.isSome
#guard (plan [tap,cap]).synthesize?.isSome
def sounds := plan [bell,tap,cap]
#guard !sounds.canComplete 0 2 []
#guard sounds.diagnoseCompletion 0 2 [] == .conflict [0,1,2]

def fixed : Timeline Nat (Cue Unit Unit String) := [⟨0,(),(),"bell"⟩]
#guard sounds.diagnoseCompletion 1 2 fixed == .conflict [1,2]
#guard sounds.completionWitness? 1 2 fixed [1,2] 1 == some []
#guard sounds.completionWitness? 1 2 fixed [1,2] 2 == some [⟨1,(),(),"tap"⟩]
#guard sounds.diagnoseCompletion 1 1 fixed ==
  .issues [.unfinished 0 2,.unfinished 1 2,.unfinished 2 2]
end SystemsExamples.CatchAConflictThatEveryPairMisses
```

With the bell already recorded, the tap and the cap alone explain the failure. Dropping the tap requirement needs no additions. Dropping the cap allows a tap at tick 1. Both checks preserve the original bell.

Use `canComplete` to test feasibility without minimizing the additions. `diagnoseCompletion start through fixed` returns one of three results.

- `.issues errors` lists invalid bindings, empty required variant sets, unfinished windows, future or unexpected fixed outputs, and violations of zero caps. These issues prevent any extension from succeeding.
- `.completed additions` returns a shortest completion in time order.
- `.conflict indices` gives zero-based rule positions from the original list. Every proper sublist admits a completion. Other conflicts can exist, and another group may contain fewer rules.

Pass the same plan, times, fixed recording and conflict indices to `completionWitness?`. The result contains only the additions. The check for a smaller group uses `selectRules` and `relevant` to ignore fixed outputs that none of its rules count. This keeps unrelated outputs from becoming unexpected when a rule is removed. `relevant_count` proves that every retained rule still counts the same fixed outputs. `completionWitness_spec` proves that the original fixed recording plus the additions violates the removed rule and satisfies the counts of every other rule in the group.

The search tries the first allowed tick, each rule opening and the tick after each inclusive deadline. Between those boundaries all rules classify a given output identically. When several candidates count for exactly the same rules, the search keeps the first one. Search cost can grow exponentially with the number of required outputs and the available choices. Isolating a conflict can run an additional feasibility check per rule. Declaration order can affect which shortest recording or conflict appears.

## Check feedback while a game runs
%%%
tag := "systems-check-feedback-while-a-game-runs"
%%%

A pickup at tick 1 needs an icon immediately and a bell by tick 3. At tick 1 the bell can still arrive. A second bell at that tick already exceeds the cap.

Import `Gamelib.Verification.Cues`.

```lean
namespace SystemsExamples.CheckFeedbackWhileAGameRuns
open Gamelib

abbrev Output := Timed Nat (Cue Nat String String)
def icon : Output := ⟨1,7,"ui","icon"⟩
def bell : Output := ⟨3,7,"audio","bell"⟩

def plan : CuePlan Nat String String :=
  ⟨⟨[("icon",["ui"]),("bell",["audio"])]⟩,
   [⟨⟨1,7⟩,"ui",["icon"],⟨0,0,by decide⟩,⟨1,1,by decide⟩⟩,
    ⟨⟨1,7⟩,"audio",["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩]⟩

def read : Nat → CueRecording Nat String String
  | 0 => ⟨0,[],false⟩
  | 1 => ⟨1,[icon],false⟩
  | 2 => ⟨3,[icon,bell],true⟩
  | _ => ⟨3,[icon],true⟩

def game : System Nat Bool Output where
  initial := 0
  step s audible :=
    match s with
    | 0 => some ⟨1,[icon]⟩
    | 1 => if audible then some ⟨2,[bell]⟩ else some ⟨3,[]⟩
    | _ => none

def checks : ReplayAudit Nat Bool Output (RecordingIssue String) :=
  plan.replayAudit read (fun output => [output])

#guard plan.liveIssues 1 [icon] == []
#guard checks.findIssue game [true,false] 2 == .found [true,false]
#guard checks.inspect game [true,false] == .failed 1 1 false 3 [] (.cues [.count 1 0])
#guard checks.inspect game [true,true] == .passed 2
end SystemsExamples.CheckFeedbackWhileAGameRuns
```

Set `through` to the last fully observed tick. Include all outputs for that tick before advancing the clock. New outputs must fall strictly after the previous tick and at or before the current tick. Include tick-zero outputs in the opening recording. The trace must append the projected signals in emission order. Project unrelated signals to an empty list. A closed recording must stay unchanged.

`liveIssues` checks the catalog, output bindings, unexpected events and count caps immediately. A missing required output fails at the inclusive deadline. Closing early reports unfinished windows. Once all deadlines pass, `liveIssues_closed` proves that the live and closed reports agree.

The plan describes a fixed set of trigger occurrences. Include the recording in the game state or derive it from the state. `CuePlan.recording_trace` proves that a valid audit preserves the opening trace followed by the emitted cues. `closed_accepts` proves the plan accepts that combined trace whenever a successful replay ends closed. It does not require the game to close a recording eventually.

## Generate feedback rules from actual triggers
%%%
tag := "systems-generate-feedback-rules-from-actual-triggers"
%%%

Two button presses have overlapping response windows. Each needs its own sound. Use the occurrence ID as the cause of each output and the trigger kind to choose the response rules.

Import `Gamelib.Verification.Cues`.

```lean
namespace SystemsExamples.GenerateFeedbackRulesFromActualTriggers
open Gamelib

abbrev Trigger := Timed Nat (Nat × String)
abbrev Output := Timed Nat (Cue Nat String String)
abbrev Signal := Trigger ⊕ Output

def program : CueProgram String String String where
  catalog := ⟨[("click",["audio"])]⟩
  responses kind :=
    if kind == "press" then [⟨"audio",["click"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩]
    else []

def presses : List Trigger := [⟨1,10,"press"⟩,⟨2,11,"press"⟩]
def clicks (both : Bool) : List Output :=
  [⟨2,10,"audio","click"⟩] ++ if both then [⟨2,11,"audio","click"⟩] else []

def read : Option Bool → CueSession Nat String String String
  | none => ⟨[],⟨0,[],false⟩⟩
  | some both => ⟨presses,⟨4,clicks both,true⟩⟩

def game : System (Option Bool) Bool Signal where
  initial := none
  step s both :=
    if s.isSome then none
    else some ⟨some both,presses.map Sum.inl ++ (clicks both).map Sum.inr⟩

def checks : ReplayAudit (Option Bool) Bool Signal (CueSessionIssue Nat String) :=
  program.replayAudit read (fun e => e.getLeft?.toList) (fun e => e.getRight?.toList)

#guard checks.findIssue game [true,false] 1 == .found [false]
#guard checks.diagnose game [false] == some (.feedback (.cues [.count 1 0]))
#guard checks.inspect game [true] == .passed (some true)
end SystemsExamples.GenerateFeedbackRulesFromActualTriggers
```

Each trigger carries a tick, an occurrence ID and a kind. A kind may generate several responses, such as an icon, a sound and a particle effect. Rule indices follow trigger order, then response order within that kind. The same output can satisfy overlapping rules for one occurrence. Distinct occurrence IDs keep separate presses independent.

`CueProgram.replayAudit` checks both projections of the signal stream against the stored histories. A new trigger must fall after the previous completed tick and no later than the current tick. Duplicate IDs fail even for silent triggers. Use independent gameplay events to generate triggers. Deriving them from the outputs under test could hide a missing response.

`CueProgram.session_trace` proves that both histories extend the opening records with the emitted events. `CueProgram.closed_accepts` proves that a valid audit gives distinct occurrence IDs and a complete response for the generated plan on every replay that ends closed. Keep replay searches bounded when the model retains an unbounded trigger history.

## Check feedback in a repeating game
%%%
tag := "systems-check-feedback-in-a-repeating-game"
%%%

Use `CueProgram.findTickIssue` when each accepted input advances one tick. The game below alternates between pressing a button and playing its sound. Each press requires one click by the following tick. The player can suppress the click with `false`.

Import `Gamelib.Verification.CueWindow.Search`.

```lean
namespace SystemsExamples.CheckFeedbackInARepeatingGame
open Gamelib

def clicks : CueProgram Unit Unit String where
  catalog := ⟨[("click",[()])]⟩
  responses _ := [⟨(),["click"],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩]

def loopGame : System Bool Bool Unit :=
  ⟨false,fun s _ => some ⟨!s,[]⟩⟩

def events (pending play : Bool) (_ : Change Bool Unit) : CueTick Nat Unit Unit String :=
  if !pending then {triggers := [(0,())]}
  else if play then {outputs := [⟨0,(),"click"⟩]}
  else {}

def closed (_ : Bool) := false
#guard clicks.findTickIssue loopGame events closed [true] 2 == .unreachable
#guard clicks.findTickIssue loopGame events closed [true,false] 2 == .found [true,false]
#guard clicks.diagnoseTicks loopGame events closed [true,false] ==
  some (.response 0 [.count 0 0])
end SystemsExamples.CheckFeedbackInARepeatingGame
```

`events` reads the state, action and transition result. Return all trigger IDs, kinds and outputs for the tick. The monitor starts with no pending requests. A new trigger can receive an output on the same tick. A rejected input ends the branch without advancing time. For games with an explicit clock, model idle ticks as accepted inputs.

A request remains active through its last inclusive deadline, even if its minimum count has already been met. This catches extra outputs. Reuse an ID only on a later tick after its window expires. A response to an inactive ID gives `.orphan` with the output index in this tick. Rule and event indices inside `.response` refer to the individual trigger's rules and outputs. Set `closed` on terminal states to report unfinished windows. An open prefix may still owe responses.

`CueProgram.watch` pairs the game state with pending windows and emits the first problem per tick. `CueTick.retired_accepts` proves that each window discarded after a successful tick satisfies its complete plan. `watch_bound` bounds the number of retained windows by the maximum triggers per tick times the longest response delay. Each window stores its own outputs. Finite search also depends on the game state, ID range and possible output lists. Use {ref "systems-generate-feedback-rules-from-actual-triggers"}[full recordings] when IDs must stay unique for the entire session.

## Advance several feedback ticks per input
%%%
tag := "systems-advance-several-feedback-ticks-per-input"
%%%

A press starts a one-tick deadline. A pause advances no time. A long animation can miss the deadline before its sound plays.

Import `Gamelib.Verification.CueWindow.Search`.

```lean
namespace SystemsExamples.AdvanceSeveralFeedbackTicksPerInput
open Gamelib

abbrev Tick := CueTick Nat Unit Unit String
def press : Tick := {triggers := [(0,())]}
def sound : Tick := {outputs := [⟨0,(),"click"⟩]}
def quiet : Tick := {}

def clicks : CueProgram Unit Unit String where
  catalog := ⟨[("click",[()])]⟩
  responses _ := [⟨(),["click"],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩]

inductive Input where
  | pause | play | late
  deriving DecidableEq

def game : System Bool Input Unit :=
  ⟨false,fun s a => some ⟨if a == .pause then s else !s,[]⟩⟩

def frames (pending : Bool) (a : Input) (_ : Change Bool Unit) : List Tick :=
  if a == .pause then []
  else if !pending then [press]
  else if a == .late then [quiet,sound] else [sound]

def watched := clicks.watchBatches game frames (fun _ => false)
#guard ReplayAudit.firstSignal.findIssue watched [.pause,.play] 2 == .unreachable
#guard ReplayAudit.firstSignal.diagnose watched [.play,.pause,.play] == none
#guard ReplayAudit.firstSignal.diagnose watched [.play,.pause,.late] ==
  some (.tick 0 (.response 0 [.count 0 0]))

def pair : Tick := {triggers := [(0,()),(1,())]}
#guard clicks.firstIssues [] [pair,quiet,sound] ==
  [.tick 1 (.response 0 [.count 0 0]),.tick 1 (.response 1 [.count 0 0])]
#guard clicks.firstIssues [] [pair] true == [.unfinished 0,.unfinished 1]

example {s : Bool} {ws : List (CueWindow Nat Unit Unit String)}
    (seen : watched.Reachable (s,some ws)) : ws.length ≤ 1 := by
  apply clicks.watchBatches_bound game frames (fun _ => false) 1 1 _ _ seen
  · intro state a out _ tick m
    cases state <;> cases a <;> simp [frames] at m <;> grind [press,quiet,sound]
  · simp [clicks]
end SystemsExamples.AdvanceSeveralFeedbackTicksPerInput
```

Use `[]` for a pause and `[quiet]` for one tick without triggers or outputs. The monitor emits only the first problem and then stops accepting inputs. `ReplayAudit.firstSignal.inspect` gives the input index. The index in `.tick` counts from zero inside that input. Search limits and shortest paths count inputs, regardless of batch size.

Each tick in this game introduces at most one trigger. Its deadline is one tick later, so the monitor retains at most one window after a successful input. In general, `watchBatches_bound` bounds the retained count by the maximum triggers per tick times the maximum delay. Pauses preserve pending windows, and a long batch can open and retire many windows before it ends.

For direct checks, import `Gamelib.Verification.CueWindow.Batch` and pass pending windows and a list of ticks to `CueProgram.runTicks`. Closing a batch with outstanding windows returns `.unfinished id`, even if the batch is empty. To split a recording, leave earlier batches open and pass the number of ticks already processed as the next offset. `runTicks_append` proves that this preserves the result and the original failure index. `runTicks_failure` identifies the successful prefix and the exact failing tick.

Use `CueProgram.firstIssues` to inspect every diagnostic at the first failing tick. The two presses above both miss their deadline on tick 1. `firstIssues_append` proves that splitting the input preserves the full list in order when you carry over the windows and offset. The later sound is never checked. If all ticks pass but the batch closes with pending requests, the result lists every unfinished ID in window order. `firstIssues_head` proves that the first entry agrees with `runTicks`.

For one tick, import `Gamelib.Verification.CueWindow.Tick`. `CueTick.issues` reports duplicate IDs first, once for each occurrence with a later copy. Orphan outputs follow in output order, then failed responses in window order. An output for a duplicated ID has no unique owner, so the check skips response rules for that ID. Other IDs still receive their checks. `issues_head` proves agreement with `CueTick.check`.

## Find the earliest failure in game time
%%%
tag := "systems-find-the-earliest-failure-in-game-time"
%%%

A long animation misses a click on its fifth tick. Two shorter actions miss it after two ticks. Searching by input count finds the long animation. Searching by elapsed ticks finds the earlier error.

Import `Gamelib.Verification.CueWindow.Stall`, `Gamelib.Verification.CueWindow.Timing`, `Gamelib.Verification.ReplayAudit.Basic`.

```lean
namespace SystemsExamples.FindTheEarliestFailureInGameTime
open Gamelib

abbrev Tick := CueTick Nat Unit Unit String
def press : Tick := {triggers := [(0,())]}
def quiet : Tick := {}
def clicks : CueProgram Unit Unit String where
  catalog := ⟨[("click",[()])]⟩
  responses _ := [⟨(),["click"],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩]

inductive Input where
  | long | start | finish | pause
  deriving DecidableEq

def game : System Bool Input Unit where
  initial := false
  step s a := match s,a with
    | _,.pause => some ⟨s,[]⟩
    | false,.long | false,.start => some ⟨true,[]⟩
    | true,.finish => some ⟨false,[]⟩
    | _,_ => none

def frames (_ : Bool) (a : Input) (_ : Change Bool Unit) : List Tick :=
  match a with
  | .long => [quiet,quiet,quiet,press,quiet]
  | .start => [press]
  | .finish => [quiet,quiet,quiet,quiet,quiet]
  | .pause => []

def keys : List Input := [.long,.start,.finish,.pause]
def running (_ : Bool) := false
#guard clicks.findStall game frames running keys 2 == .found [.start] [.pause]
#guard clicks.findStall game frames running [.pause] 2 == .unreachable
#guard clicks.longestStall game frames running [.start,.pause,.finish] 1 == .unbounded [.start] [.pause]
#guard clicks.longestStall game frames running [.start,.finish] 2 == .longest [] []
#guard clicks.findStallOver game frames running keys 3 4 == .cutoff
#guard clicks.findStallOver game frames running keys 3 5 ==
  .found [.start,.pause,.pause,.pause,.pause]

def watched := clicks.watchBatches game frames running
#guard ReplayAudit.firstSignal.findIssue watched keys 2 == .found [.long]
#guard clicks.earliestIssue game frames running keys 10 == .found 2 [.start,.finish]
#guard clicks.earliestIssueWithin game frames running keys 0 10 == .unreachable
#guard clicks.earliestIssueWithin game frames running keys 1 10 == .found 5 [.long]
#guard clicks.earliestIssueWithin game frames running keys 2 10 == .found 2 [.start,.finish]
#guard clicks.failureTime game frames running [.start,.pause,.finish] ==
  some (2,.tick 0 (.response 0 [.count 0 0]))

def recording := [Input.start,.pause,.finish,.pause]
#guard clicks.failureTime game frames running recording == none
#guard clicks.firstFailureTime game frames running recording ==
  some ⟨3,2,.tick 0 (.response 0 [.count 0 0])⟩

private def checkResult1 : Bool :=
  match clicks.issueTradeoffs game frames running keys 10 with
    | .complete plans =>
      plans.length == 2 &&
      Tradeoff.bestWithin plans 1 == some ⟨5,1,[.long]⟩ &&
      Tradeoff.bestWithin plans 2 == some ⟨2,2,[.start,.finish]⟩
    | _ => false
#guard checkResult1

def unfinished : CueBatchIssue Nat String → Bool
  | .unfinished _ => true
  | _ => false

#guard clicks.earliestIssue game frames id keys 10 unfinished == .found 1 [.start]
#guard clicks.earliestIssue game frames id keys 10 (fun e => !unfinished e) ==
  .found 5 [.long]

def paired (s : Bool) (a : Input) (out : Change Bool Unit) : List Tick :=
  if a == .start then [{triggers := [(0,()),(1,())]}] else frames s a out

def missingSecond : CueBatchIssue Nat String → Bool
  | .tick _ (.response 1 _) => true
  | _ => false

#guard clicks.earliestIssue game paired running keys 10 missingSecond == .unreachable
#guard clicks.earliestIssue game paired running keys 10 missingSecond (simultaneous := true) ==
  .found 2 [.start,.finish]
#guard clicks.failureTime game paired running [.start,.finish] missingSecond
  (simultaneous := true) == some (2,.tick 0 (.response 1 [.count 0 0]))
end SystemsExamples.FindTheEarliestFailureInGameTime
```

A deadline measured in game ticks cannot expire while the clock is stopped. `findStall` finds a {ref "planning-find-a-repeatable-input-sequence"}[repeatable input loop] that keeps at least one response window open without advancing a tick. The example needs one press before a pause can hold a window open. Pausing from the initial state alone is harmless. A pending window may already contain a response and still need observation until its deadline.

`findStall_sound` minimizes the combined number of setup and loop inputs. `stall_step_iff` proves that each loop input leaves the windows unchanged and the recording open. A witness shows that the player can delay observation indefinitely. Other inputs may still advance the clock.

Use `longestStall` to measure the maximum number of consecutive tickless inputs with windows pending. It uses the {ref "planning-find-a-repeatable-input-sequence"}[longest run check]. Only the setup can advance the clock. The example finds a repeatable pause at depth one even though the failure after Finish lies beyond that depth. Removing Pause makes the maximum zero. `longestStall_sound` covers all reachable setups for the supplied inputs when the result is finite. The limit bounds state discovery depth. A cutoff gives no maximum.

For a fixed {ref "planning-check-a-limit-on-consecutive-inputs"}[cap on consecutive inputs], use `findStallOver`. The example permits three consecutive pauses while waiting for feedback. Start opens the response window, so the earliest violation takes five inputs. `findStallOver_sound` proves that a cutoff at four inputs rules out violations through length four.

`failureTime` returns the elapsed ticks and diagnostic when the first failure occurs on the final input. It returns `none` for a clean path, a prior rejection or unused trailing inputs. A failure at local tick zero costs one tick. An unfinished recording costs the full closing batch, which can take zero ticks.

For a recording that continues past a failure, import `Gamelib.Verification.CueWindow.Timing.Replay` and use `firstFailureTime`. It stops at the first failure. In the example, Start, Pause and Finish consume three inputs. Pause advances no ticks, so the failure occurs after two ticks. The diagnostic names tick zero within Finish. The final Pause goes unread.

`TimedCueIssue.inputs` counts inputs through the failure. `firstFailureTime_take` proves that passing `recording.take hit.inputs` to `failureTime` reproduces the elapsed ticks and diagnostic. A rejected input stops the scan. A filter that misses the first failure also returns `none`, even if a later input would match. Set `simultaneous` to consider other diagnostics at that same tick or closing boundary.

`earliestIssue` uses {ref "planning-find-the-cheapest-action-sequence"}[cost search]. The limit counts state expansions. A cutoff gives a lower bound in ticks. `earliestIssue_sound` proves minimal elapsed time among failing paths using the listed actions. It makes no promise about the number of inputs among equally fast paths.

Use `earliestIssueWithin` when a player has a fixed number of inputs left. The first number caps accepted inputs, including pauses and the input that fails. The second caps search expansions. The search tracks inputs spent alongside the game state and pending cues. With one input left, only the long animation can fail. With two, the shorter route wins. `earliestIssueWithin_sound` restricts the minimum, the cutoff bound and the unreachable result to paths within that input budget. An invalid certificate gives no guarantee.

To compare several input budgets, run `issueTradeoffs` once. Each {ref "planning-compare-time-and-energy-across-deadlines"}[frontier] entry stores elapsed ticks in `price`, input count in `usage` and a replay in `path`. Pass the path to `failureTime` to recover its diagnostic. A pause can change which failures are reachable even when it costs zero ticks.

For a complete result, `issueTradeoffs_sound` proves that every entry reproduces a failure and every failing path has an entry at least as fast and as short. `Tradeoff.bestWithin` picks the earliest failure within a budget and breaks time ties in favor of fewer inputs. The proofs are `issueTradeoffs_bestWithin` and `issueTradeoffs_shortest`. Multiple paths with identical costs share one representative, even if they produce different diagnostics.

The limit counts expanded non-goal labels. A complete empty list rules out failures for the supplied inputs. A cutoff or invalid certificate gives no frontier.

All three searches and `failureTime` take an optional predicate `accept`. It defaults to accepting every diagnostic. Pass it before comparing costs to keep a specific first failure even when another diagnostic is cheaper or ties it. In the checks for unfinished responses, `id` closes the recording when the state becomes true. The start input leaves a pending response at closure. Excluding unfinished recordings leaves the missed click during the long animation.

By default, only the first diagnostic reaches `accept`. Set `simultaneous := true` to test all diagnostics at the first failing tick or all unfinished IDs at closure. In the paired example both clicks fail together. The default search sees only ID 0. The second search finds ID 1. Pass the same options to `failureTime` to retrieve the first matching diagnostic in report order.

The timed searches and `failureTime` count elapsed ticks while scanning the batch. They stop at the first failure. If the first diagnostic fails the predicate and simultaneous matching is enabled, the scan uses the active windows at that tick to collect the other diagnostics. It never replays the successful prefix to select a match.

Neither mode searches later ticks after a failure. The minimum, coverage and unreachable guarantees apply to paths that match the selected mode. `failureTime_selected` proves that the reported diagnostic passes the predicate and the elapsed time agrees with the unfiltered result.

## Assign each cue to one trigger
%%%
tag := "systems-assign-each-cue-to-one-trigger"
%%%

Two presses of the same button use the same cause label and have overlapping response windows. A click at tick 103 fits both windows. `CuePlan.assign` assigns it to exactly one rule, so one press still lacks a click. Adding a click at tick 101 lets the first rule take the earlier click and the second take the later one.

Import `Gamelib.Presentation.Attribution.Labeled`.

```lean
namespace SystemsExamples.AssignEachCueToOneTrigger
open Gamelib

def click (tick : Nat) : CueRule Unit Unit Nat :=
  ⟨⟨tick,()⟩,(),[1],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩

def presses : CuePlan Unit Unit Nat :=
  ⟨⟨[(1,[()])]⟩,[click 100,click 102]⟩
def shared : Timeline Nat (Cue Unit Unit Nat) := [⟨103,(),(),1⟩]

#guard presses.accepts 107 shared
private def checkResult1 : Bool :=
  match presses.assign 107 shared with
    | .ok (.shortage [0,1]) => true
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match presses.assign 107 (shared ++ [⟨101,(),(),1⟩]) with
    | .ok (.assigned [1,0]) => true
    | _ => false
#guard checkResult2
end SystemsExamples.AssignEachCueToOneTrigger
```

Both windows include tick 103. With one sound the independent counts pass, but two presses need two separate sounds. With both recordings, only the first press can own tick 101. The assignment gives tick 103 to the second press. The output follows the original recording order, including when timestamps coincide.

:::table +header
*
  * Result
  * Meaning
*
  * `.ok (.assigned owners)`
  * Each recording position has one rule index. All assigned counts fall inside their ranges.
*
  * `.ok (.shortage rules)`
  * Too few eligible recordings exist to meet the combined minimum of these rules.
*
  * `.ok (.overload rules)`
  * More recordings depend on these rules alone than their combined maximum allows.
*
  * `.error issues`
  * Inspect the recording, observation deadlines, asset bindings and forbidden cues.
*
  * `.ok .invalidInput` or `.ok .invalidCertificate`
  * No verdict. The generic solver rejected the indices or could not verify its result.
:::

A zero maximum forbids every matching cue, even when another rule could own it. Positive maxima apply to assigned cues. Use `CuePlan.accepts` separately for limits that must count every matching output.

`CuePlan.assign_sound` proves that the owner list covers the recording in order, each assigned rule accepts its cue and each count meets its bounds. `assign_impossible` excludes every assignment for a reported shortage or overload. The owner list contains rule indices. Use {ref "systems-recover-missing-cause-ids"}[cause recovery] if the recording omits some labels.

## Check a matchmaker's role assignment
%%%
tag := "systems-check-match-result"
%%%

Use {name}`Gamelib.Matching.checkResult` to check a result from another service against your original roster. Each player needs one role. The party needs exactly one tank (role 0) and one healer (role 1). The first player can fill either role. The second can only tank. List the assigned roles in player order.

Import `Gamelib.Verification.Matching.Solve`.

```lean
namespace SystemsExamples.CheckMatchResult
open Gamelib

def one : Interval Nat := ⟨1,1,by decide⟩
def party : Matching := ⟨[[0,1],[0]],[one,one]⟩
def solo : Matching := ⟨[[0,1]],[one,one]⟩

#guard party.checkResult (.assigned [1,0])
#guard !party.checkResult (.assigned [0,1])
#guard !solo.checkResult (.shortage [0])
#guard solo.checkResult (.shortage [0,1])
#guard !solo.checkResult .invalidCertificate

example (owners : List Nat) : solo.accepts owners = false :=
  solo.checkResult_impossible (bins := [0,1]) (.inl (by decide)) owners

end SystemsExamples.CheckMatchResult
```

After the second player leaves, the remaining player can cover either role alone. Both roles together require two players. Use {name}`Gamelib.Matching.checkResult_impossible` to rule out all assignments from a verified shortage or overload.

To find an assignment yourself, call {name}`Gamelib.Matching.solve` with each player's eligible role indices and each role's inclusive count limits. A zero maximum excludes a role. When all role indices are valid, a player with no eligible roles makes `.overload []` a valid certificate.

{name}`Gamelib.Matching.solve_spec` gives no guarantee for `.invalidCertificate`. By {name}`Gamelib.Matching.checkResult_solve`, the checker accepts every other result from the solver. It accepts `.invalidInput` exactly when a role index falls outside the list of limits.

## Recover missing cause IDs
%%%
tag := "systems-recover-missing-cause-ids"
%%%

Two alerts each require one bell within two ticks. Both alerts can explain either bell at ticks 11 and 12. Recording the first bell's cause leaves one possible assignment. Two bells at tick 10 cannot cover the second alert.

Import `Gamelib.Presentation.Attribution.Basic`.

```lean
namespace SystemsExamples.RecoverMissingCauseIds
open Gamelib

def alert (id tick : Nat) : CueRule Nat Unit String :=
  ⟨⟨tick,id⟩,(),["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩

def alerts : CuePlan Nat Unit String :=
  ⟨⟨[("bell",[()])]⟩,[alert 7 10,alert 8 11]⟩

def bell (tick : Nat) (cause : Option Nat := none) : Timed Nat (Cue (Option Nat) Unit String) :=
  ⟨tick,cause,(),"bell"⟩

#guard alerts.causeChoices 11 (bell 11) == [(7,0),(8,1)]
#guard !decide (alerts.Explains 12 [bell 11,bell 12] [(7,0),(8,1)])
#guard decide (alerts.Explains 13 [bell 11,bell 12] [(7,0),(8,1)])
#guard !decide (alerts.Explains 13 [bell 11,bell 12] [(7,0),(7,0)])

private def checkResult1 : Bool :=
  match alerts.classifyCauses 13 [bell 11,bell 12] with
    | .multiple a b => a.map Prod.fst != b.map Prod.fst
    | _ => false
#guard checkResult1

#guard alerts.classifyCauses 13 [bell 11 (some 8),bell 12] == .unique [(8,1),(7,0)]
#guard alerts.classifyCauses 13 [bell 10,bell 10] == .impossible
#guard alerts.explain? 13 [bell 10,bell 13] == some [(7,0),(8,1)]

def recorded : Timeline Nat (Cue Nat Unit String) :=
  [⟨11,8,(),"bell"⟩,⟨12,7,(),"bell"⟩]

#guard recorded.map CuePlan.knownCause == [bell 11 (some 8),bell 12 (some 7)]
#guard (alerts.explainWith? 13 (recorded.map CuePlan.knownCause) []).isSome

def three := {alerts with rules := [alert 7 10,alert 8 10,alert 9 12]}
def observed := [bell 11,bell 11,bell 12]

#guard three.causeSupport 14 observed == some [[7,8],[7,8],[9]]
#guard three.fillCauses 14 observed == some [bell 11,bell 11,bell 12 (some 9)]
#guard three.fillCauses 14 [bell 11 (some 8),bell 11,bell 12] ==
  some [bell 11 (some 8),bell 11 (some 7),bell 12 (some 9)]
end SystemsExamples.RecoverMissingCauseIds
```

Use `none` for an unknown cause and `some id` for a recorded one. Each solution lists pairs of cause ID and zero-based rule index in output order. `.unique` means all solutions agree on the cause of every output. Rules for the same cause can still exchange outputs. `.multiple` returns two witnesses with different cause sequences.

To check a proposed assignment, pass one pair per output to `Explains`. Each pair gives the cause ID and the zero-based rule index. At tick 11 both rules can own the bell. The second window closes at tick 13, so the recording cannot establish the final counts at tick 12. Assigning both bells to rule 0 violates both counts.

For a fully labeled recording, use `trace.map CuePlan.knownCause` to keep every ID. `CuePlan.explainWith_known_iff` proves that inference succeeds exactly when `synchronize` finds an assignment under the same deadline and offsets. The two checks may choose different rule indices.

`assignmentIssues_iff` separates plan checks from checks on each output. An output must arrive by the deadline, use a registered asset on an allowed channel and match at least one rule. A matching rule with a zero cap vetoes the output. `synchronize_iff` also requires valid offsets and a single assignment satisfying all counts and timing constraints.

In the three-alert example, all three rules can explain the bell at tick 12 in isolation. Only alerts 7 and 8 can explain the two earlier bells. Each must play exactly once, leaving alert 9 for the last bell.

Use `causeSupport` to list the IDs that occur at each position in at least one complete assignment. Choices across rows can conflict. For example, choosing 7 for both earlier bells would exceed its count limit. Use `fillCauses` to fill only the IDs shared by every assignment. A missing result means no assignment works. A missing ID inside a returned trace means that several causes remain possible.

The support check first finds a feasible assignment of outputs to rules. For each distinct candidate at each output, it restricts that output to rules for the candidate and checks feasibility again. The matching solver checks its assignment or its certificate of a shortage or overload. If the certificate fails validation, it falls back to exhaustive search. The result keeps the first occurrence of each supported ID in rule order.

`causeSupport_spec` proves the per-position lists are complete. `fillCauses_spec` proves the agreement condition and preserves output order, timestamps, channels and assets. `fillCauses_known` proves that a successful fill leaves every labeled output unchanged.

`classifyCauses` checks a closed recording. Each output needs exactly one owner. A zero cap forbids a matching output for that cause even when another rule allows it. An unfinished window, invalid binding or impossible count gives `.impossible`. Check `plan.assignmentIssues through []` for plan errors before interpreting this result. Use `causeChoices` to inspect a single output before enforcing the counts across the recording.

`classifyCauses_spec` proves the classification against `CuePlan.Explains`. For one witness, use `explain?`. It returns `none` exactly when there is no complete assignment, as proved by `explain_spec`. Classification uses the same matching solver, then excludes the first witness's cause at one output at a time until it finds a different sequence or exhausts the positions. The solver may choose different witnesses from earlier versions. Only the order of outputs within a witness is fixed. Its conclusions apply to the supplied rules and observations. They do not establish which event actually triggered playback.

## Use channel timing to recover cause IDs
%%%
tag := "systems-use-channel-timing-to-recover-cause-ids"
%%%

Two menu confirmations each produce a flash and a click. The recording identifies both flashes but omits the click IDs. Either click fits either confirmation's four-tick window. Requiring each click to start at the flash or one tick later identifies both clicks.

Import `Gamelib.Presentation.Attribution.Basic`.

```lean
namespace SystemsExamples.UseChannelTimingToRecoverCauseIds
open Gamelib

def response (id : Nat) (channel : String) : CueRule Nat String String :=
  ⟨⟨10,id⟩,channel,[channel],⟨0,4,by decide⟩,⟨1,1,by decide⟩⟩

def menu : CuePlan Nat String String :=
  ⟨⟨[("flash",["flash"]),("click",["click"])]⟩,
    [response 7 "flash",response 7 "click",response 8 "flash",response 8 "click"]⟩

def observed : Timeline Nat (Cue (Option Nat) String String) :=
  [⟨10,some 7,"flash","flash"⟩,⟨11,none,"click","click"⟩,
   ⟨12,some 8,"flash","flash"⟩,⟨13,none,"click","click"⟩]

def lag : List CuePlan.Offset := [⟨0,1,⟨0,1,by decide⟩⟩,⟨2,3,⟨0,1,by decide⟩⟩]

def swapped := [(7,0),(8,3),(8,2),(7,1)]
#guard decide (menu.Explains 14 observed swapped)
#guard !decide (menu.ExplainsWith 14 observed lag swapped)
#guard decide (menu.ExplainsWith 14 observed lag [(7,0),(7,1),(8,2),(8,3)])

#guard menu.causeSupport 14 observed == some [[7],[7,8],[8],[7,8]]
#guard menu.causeSupportWith 14 observed lag == some [[7],[7],[8],[8]]
#guard menu.classifyCausesWith 14 observed lag == .unique [(7,0),(7,1),(8,2),(8,3)]
#guard (menu.fillCausesWith 14 observed lag).any fun filled =>
  filled.map (·.event.cause) == [some 7,some 7,some 8,some 8]
end SystemsExamples.UseChannelTimingToRecoverCauseIds
```

Each offset uses zero-based source and target rule indices. Its inclusive interval bounds the target tick minus the source tick. Negative values allow a lead. The check covers every pair of outputs assigned to those rules, regardless of recording order. Use {ref "systems-synchronize-each-trigger-occurrence-separately"}[group or channel offsets] to generate constraints.

`explainWith?` finds one assignment. `classifyCausesWith` checks whether the cause sequence is unique. `causeSupportWith` lists all feasible causes per output, and `fillCausesWith` labels only the positions where they agree. These checks preserve recorded IDs. An out-of-range rule index or an offset from a rule to itself makes the constraints invalid. Use `Offset.valid` to check the indices separately.

The swapped clicks meet both count limits. The click for confirmation 8 precedes its flash by one tick, and the click for confirmation 7 follows its flash by three ticks. Use `decide` on `ExplainsWith` to check the proposed assignment against the offsets. `explainsWith_nil` proves that an empty offset list recovers the original conditions. If the initial assignment violates a timing constraint, the search may explore exponentially many alternatives.

## Diagnose missing or excess outputs
%%%
tag := "systems-diagnose-missing-or-excess-outputs"
%%%

Two early alerts each need one bell. A later alert allows up to two. The first recording has three bells but only one arrives during the early window. In the second recording the total fits the combined capacity, yet the early window has one bell too many.

Import `Gamelib.Presentation.Attribution.Diagnosis`.

```lean
namespace SystemsExamples.DiagnoseMissingOrExcessOutputs
open Gamelib

def alert (id tick : Nat) : CueRule Nat Unit String :=
  ⟨⟨tick,id⟩,(),["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩

def alerts : CuePlan Nat Unit String :=
  ⟨⟨[("bell",[()])]⟩,[alert 7 10,alert 8 11]⟩

def bell (tick : Nat) (cause : Option Nat := none) : Timed Nat (Cue (Option Nat) Unit String) :=
  ⟨tick,cause,(),"bell"⟩

def waves := {alerts with rules :=
  [alert 7 10,alert 8 10,{alert 9 20 with count := ⟨0,2,by decide⟩}]}

private def checkResult1 : Bool :=
  match waves.diagnoseCauses 22 [bell 10,bell 20,bell 21] with
    | .error (.shortage rules outputs minimum) =>
      rules.mergeSort == [0,1] && outputs == [0] && minimum == 2
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match waves.diagnoseCauses 22 [bell 10,bell 11,bell 12,bell 21] with
    | .error (.overload rules outputs maximum) =>
      rules.mergeSort == [0,1] && outputs == [0,1,2] && maximum == 2
    | _ => false
#guard checkResult2
end SystemsExamples.DiagnoseMissingOrExcessOutputs
```

`diagnoseCauses` returns one complete assignment on success. On failure, `.issues` lists plan errors followed by one problem per invalid output in recording order. A future timestamp takes precedence over a binding error. An output with no eligible owner gives `.unexpected`, including a known cause excluded by a zero cap.

If every output has a candidate, `.shortage` lists the rules, all outputs eligible for at least one of them and the combined minimum. `.overload` lists the rules, all outputs confined to them and the combined maximum. Both lists use zero-based indices into the original data. Several rule groups may explain a failure. The solver reports one group and makes no minimality guarantee. `.unassignable` means the search found no assignment and the solver supplied no verified count conflict.

`diagnoseCauses_eq` proves agreement with `explain?`. `diagnoseCauses_error` rules out every complete assignment on failure and verifies the reported positions and count inequality for shortages and overloads.

## Find the least timing change with missing IDs
%%%
tag := "systems-find-the-least-timing-change-with-missing-ids"
%%%

Two bells sound at ticks 11 and 12. The design calls for the second alert's sound to follow the first by three ticks. Assigning the earlier bell to alert 7 gives a gap of one tick. The lower endpoint must move down by two ticks. Increasing the upper endpoint alone cannot help.

Import `Gamelib.Presentation.Attribution.Slack`.

```lean
namespace SystemsExamples.FindTheLeastTimingChangeWithMissingIds
open Gamelib

def alert (id tick : Nat) : CueRule Nat Unit String :=
  ⟨⟨tick,id⟩,(),["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩

def alerts : CuePlan Nat Unit String :=
  ⟨⟨[("bell",[()])]⟩,[alert 7 10,alert 8 11]⟩

def bell (tick : Nat) (cause : Option Nat := none) : Timed Nat (Cue (Option Nat) Unit String) :=
  ⟨tick,cause,(),"bell"⟩

def desired : CuePlan.Offset := ⟨0,1,⟨3,3,by decide⟩⟩
def heard := [bell 11,bell 12]

#guard alerts.minimumCauseSlack 13 heard [desired] == some (2,[(7,0),(8,1)])
#guard alerts.minimumCauseSlackWithin 13 heard [{offset := desired, early := 1, late := 8}] == none
#guard alerts.minimumCauseSlackWithin 13 heard [{offset := desired, early := 2}] ==
  some (2,[(7,0),(8,1)])
#guard alerts.minimumCauseSlack 13 [bell 11 (some 8),bell 12] [desired] ==
  some (4,[(8,1),(7,0)])

def targets : List CuePlan.Offset :=
  [desired,⟨0,1,⟨-1,0,by decide⟩⟩,⟨0,1,⟨0,2,by decide⟩⟩]

private def checkResult1 : Bool :=
  (alerts.minimumCauseSlack 13 heard targets).any fun (n,xs) =>
    let changes := CuePlan.causeAdjustments heard targets xs
    n == 2 && changes.map (fun b => (b.early,b.late)) == [(2,0),(0,1),(0,0)] &&
      alerts.explainWith? 13 heard (changes.map CuePlan.OffsetBudget.full) == some xs
#guard checkResult1
end SystemsExamples.FindTheLeastTimingChangeWithMissingIds
```

The result pairs the smallest allowance with one assignment in recording order. If the first sound already has ID 8, the signed gap is −1 and the minimum change rises to four ticks. Both searches preserve recorded IDs, absolute delay windows, assets, channels and counts.

`minimumCauseSlack` expands both endpoints of every offset by the same allowance. It returns `none` for invalid offset indices or a recording that fails even without offsets. `minimumCauseSlackWithin` caps each endpoint separately. An omitted cap fixes that endpoint. If the full budgets still fail, the result is `none`.

Use `CuePlan.causeAdjustments` with the returned assignment to change only the endpoints that need it. In `targets`, the first interval changes from `[3, 3]` to `[1, 3]`, the second from `[−1, 0]` to `[−1, 1]`, and the third stays `[0, 2]`. The list keeps duplicates and follows the input order. Apply `OffsetBudget.full` to each entry to obtain the revised offsets. For a budgeted search, pass `bs.map OffsetBudget.offset` as the original offsets.

`explain_extensions_iff` proves that each change is necessary and sufficient for the selected assignment when combined with the other required changes. A different assignment can require different endpoints. `minimumCauseSlackWithin_required` verifies the individual caps, and `minimumCauseSlack_tight` proves that at least one endpoint needs the full allowance when the symmetric minimum is positive.

Both functions use binary search. `minimumCauseSlack_spec` and `minimumCauseSlackWithin_spec` prove that the returned assignment works and no smaller allowance works for any assignment. The objective is the largest endpoint change. Several assignments can tie. To check which IDs are forced at the optimum, pass the offsets expanded with `Offset.widen` or `OffsetBudget.apply` to {ref "systems-use-channel-timing-to-recover-cause-ids"}[causeSupportWith].

## Price timing changes when cause IDs are missing
%%%
tag := "systems-price-timing-changes-when-cause-ids-are-missing"
%%%

Two bells were due together. They sounded one tick apart, with no recorded cause IDs. Either order needs one tick of adjustment. Allowing an earlier target costs four units per tick and allowing a later target costs one.

Import `Gamelib.Presentation.Attribution.Cost`.

```lean
namespace SystemsExamples.PriceTimingChangesWhenCauseIdsAreMissing
open Gamelib

def alert (id tick : Nat) : CueRule Nat Unit String :=
  ⟨⟨tick,id⟩,(),["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩

def alerts : CuePlan Nat Unit String :=
  ⟨⟨[("bell",[()])]⟩,[alert 7 10,alert 8 11]⟩

def bell (tick : Nat) (cause : Option Nat := none) : Timed Nat (Cue (Option Nat) Unit String) :=
  ⟨tick,cause,(),"bell"⟩

def heard := [bell 11,bell 12]

def simultaneous : CuePlan.Offset := ⟨0,1,⟨0,0,by decide⟩⟩
def prices (_ : CuePlan.Offset) : CuePlan.SlackPrice :=
  { early := .linear 4, late := .linear 1 }

private def checkResult1 : Bool :=
  (alerts.repairCausesAtMinimum? prices 13 heard [simultaneous]).any
    fun (n,xs,r) => n == 1 && xs == [(7,0),(8,1)] && r.total == 1 &&
      alerts.explainWith? 13 heard r.repaired == some xs
#guard checkResult1

private def checkResult2 : Bool :=
  (alerts.repairCausesWithin? prices 13 heard [{offset := simultaneous,early := 1}]).any
    fun (xs,r) => xs == [(8,1),(7,0)] && r.total == 4
#guard checkResult2
end SystemsExamples.PriceTimingChangesWhenCauseIdsAreMissing
```

`repairCausesAtMinimum?` minimizes the largest endpoint change, then the total price among all assignments at that minimum. The first result allows the target to start one tick late. `repairCausesWithin?` minimizes the total price under explicit endpoint caps. In the second check, the late cap defaults to zero, so the target must start one tick early.

Each result includes one assignment and a `SlackRepair`. Inspect `changes` for the early and late adjustments and their separate costs. Pass `repaired` to `explainWith?` to check the revised plan. A chosen assignment is one possible explanation. Use {ref "systems-use-channel-timing-to-recover-cause-ids"}[causeSupportWith] to check whether other causes also fit those revised offsets.

`repairCausesWithin_spec` and `repairCausesAtMinimum_spec` prove feasibility and optimality under their respective criteria. For a custom objective, `cheapestExplanation?` takes a cost on rule indices in recording order and a proof that appending more indices cannot lower the cost. The search uses prefix costs to prune alternatives. Many overlapping candidates can still require exponential search.

## Isolate incompatible timing constraints with missing IDs
%%%
tag := "systems-isolate-incompatible-timing-constraints-with-missing-ids"
%%%

Two bells sound one tick apart. The first offset requires alert 8 to follow alert 7 by one tick. The last requires the reverse. Either ordering fits the recording on its own. The middle offset allows both orders.

Import `Gamelib.Presentation.Attribution.Diagnosis`.

```lean
namespace SystemsExamples.IsolateIncompatibleTimingConstraintsWithMissingIds
open Gamelib

def alert (id tick : Nat) : CueRule Nat Unit String :=
  ⟨⟨tick,id⟩,(),["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩

def alerts : CuePlan Nat Unit String :=
  ⟨⟨[("bell",[()])]⟩,[alert 7 10,alert 8 11]⟩

def bell (tick : Nat) (cause : Option Nat := none) : Timed Nat (Cue (Option Nat) Unit String) :=
  ⟨tick,cause,(),"bell"⟩

def uncertain := [bell 11,bell 12]
def limits : List CuePlan.Offset :=
  [⟨0,1,⟨1,1,by decide⟩⟩,⟨0,1,⟨-2,2,by decide⟩⟩,⟨0,1,⟨-1,-1,by decide⟩⟩]

private def checkResult1 : Bool :=
  match alerts.diagnoseCausesWith 13 uncertain limits with
    | .error (.conflict core) =>
      core == [0,2] &&
      alerts.causeWitness? 13 uncertain limits core 0 == some [(8,1),(7,0)] &&
      alerts.causeWitness? 13 uncertain limits core 2 == some [(7,0),(8,1)]
    | _ => false
#guard checkResult1
end SystemsExamples.IsolateIncompatibleTimingConstraintsWithMissingIds
```

`diagnoseCausesWith` returns an assignment or identifies the first invalid offset index, a {ref "systems-diagnose-missing-or-excess-outputs"}[recording failure] independent of timing offsets, or a conflict among the offsets. The indices in `.conflict` refer to the original offset list. Duplicate entries have separate indices.

`diagnoseCausesWith_error` proves that the reported group has no assignment and every proper subset has one. Other groups may also conflict or contain fewer offsets. `causeWitness?` removes one member and keeps the other offsets in that group. It preserves the original labels, output windows and counts. The witness can violate constraints outside the group. `causeWitness_spec` guarantees a witness for each member of a reported conflict.

## Trace feedback errors to replay signals
%%%
tag := "systems-trace-feedback-errors-to-replay-signals"
%%%

Two confirmations at tick 5 each emit a confirmation signal followed by a log entry. The audio system should play one click per confirmation. Both clicks claim the second confirmation. The first rule reports a missing click for signal 0. The second reports two clicks for signal 2.

Import `Gamelib.Simulation.Recording`, `Gamelib.Verification.Cues.Recording`.

```lean
namespace SystemsExamples.TraceFeedbackErrorsToReplaySignals
open Gamelib

def menu : Gamelib.System Unit Unit String :=
  ⟨(),fun _ _ => some ⟨(),["confirm","log"]⟩⟩

def clicks : CueProgram Unit String String where
  catalog := ⟨[("click",["audio"])]⟩
  responses _ := [⟨"audio",["click"],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩]

def selectPress (s : String) := if s == "confirm" then some () else none

#guard (menu.recording.resume [⟨5,()⟩,⟨5,()⟩]).toOption.any fun r =>
  let signals := r.latest.signals
  let plan := clicks.planSignals selectPress signals
  let played := [⟨5,2,"audio","click"⟩,⟨6,2,"audio","click"⟩]
  CueProgram.occurrences selectPress signals == [⟨5,0,()⟩,⟨5,2,()⟩] &&
  plan.locate played (plan.issues 6 played) ==
    [(.count 0 0,some 0),(.count 1 2,some 2)]
end SystemsExamples.TraceFeedbackErrorsToReplaySignals
```

`CueProgram.occurrences` assigns zero-based positions before applying the selector. Return `none` to skip a signal. Pass `some` as the selector to keep every signal. Use the same positions as the cause IDs in the output trace. For missing IDs, {ref "systems-recover-missing-cause-ids"}[check which causes fit the recording].

For chunks, pass the number of preceding raw signals as `start`, including skipped signals. `occurrences_ordered` proves that IDs strictly increase. `mem_occurrences` identifies the original timestamp and selected event. `planSignals_append` proves that concatenating the rules from adjacent chunks gives the rules for the full stream.

`CuePlan.locate` pairs each issue with its expected trigger ID for rule errors or the reported cause ID for output errors. An unexpected output can claim an unknown ID. A rule or output index outside the supplied lists gives `none`. Use the same plan and trace that produced the issues.

## Check a large feedback recording by occurrence ID
%%%
tag := "systems-check-a-large-feedback-recording-by-occurrence-id"
%%%

Two confirmations at tick 10 each need a click by tick 12. Both recorded clicks belong to occurrence 3. The live check reports the duplicate immediately. At the deadline, rule 0 also reports the missing click for occurrence 8.

Import `Gamelib.Presentation.CueIndex`.

```lean
namespace SystemsExamples.CheckALargeFeedbackRecordingByOccurrenceId
open Gamelib

def click (id : Nat) : CueRule Nat String String :=
  ⟨⟨10,id⟩,"audio",["click"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩

def plan : CuePlan Nat String String :=
  ⟨⟨[("click",["audio"])]⟩,[click 8,click 3]⟩

def sounds : Timeline Nat (Cue Nat String String) :=
  [⟨10,3,"audio","click"⟩,⟨10,3,"audio","click"⟩]

#guard plan.indexedIssues 10 sounds (live := true) == [.count 1 2]
#guard plan.indexedIssues 12 sounds == [.count 0 0,.count 1 2]

def prepared := plan.prepare
#guard prepared.issues 10 sounds (live := true) == [.count 1 2]
#guard prepared.issues 12 [⟨10,3,"audio","click"⟩,⟨12,8,"audio","click"⟩] == []

def assets := plan.catalog.prepare
#guard assets.issue "click" "ui" == some .wrongChannel
end SystemsExamples.CheckALargeFeedbackRecordingByOccurrenceId
```

`indexedIssues` groups rules and outputs by occurrence ID before checking delay, channel, asset and count. Use it when each ID has few rules and outputs. If all events share one ID, each rule still scans the whole recording. The ID type needs a lawful total order.

For a large catalog or repeated recordings, use `plan.prepare` once and call `prepared.issues` on each trace. This also requires a lawful total order on asset IDs. The prepared plan stores the rules by occurrence and catalog rows by asset ID. Each call groups the new outputs. Prepare a new plan after changing rules or assets.

Use `Catalog.prepare` alone for repeated asset checks. A missing ID gives `.missing`. Multiple rows give `.ambiguous` even if only one supports the requested channel. Declare all supported channels in one row. `Catalog.prepare_eq` and `CuePlan.prepare_issues_eq` prove agreement with the original checks.

`CuePlan.indexedIssues_eq` proves that the full list matches `issues` for closed recordings and `liveIssues` for ongoing ones. Rule and event indices refer to the original lists. An output still counts toward every matching rule. Use {ref "systems-synchronize-each-trigger-occurrence-separately"}[exclusive assignment] when each output must satisfy just one rule.

## Synchronize each trigger occurrence separately
%%%
tag := "systems-synchronize-each-trigger-occurrence-separately"
%%%

Two players press confirm at tick 100. Each press needs a highlight, a click and a flash within five ticks. The three responses to each press must start within one tick of each other. Grouping by trigger time would combine both presses. Use the occurrence ID to keep them separate.

Import `Gamelib.Presentation.Attribution.Diagnosis`, `Gamelib.Presentation.Attribution.Slack`, `Gamelib.Verification.Cues.Recording`.

```lean
namespace SystemsExamples.SynchronizeEachTriggerOccurrenceSeparately
open Gamelib

def confirm : CueProgram Unit String String where
  catalog := ⟨[("highlight",["ui"]),("click",["audio"]),("flash",["vfx"])]⟩
  responses _ :=
    [⟨"ui",["highlight"],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩,
     ⟨"audio",["click"],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩,
     ⟨"vfx",["flash"],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩]

def presses : CuePlan Nat String String := confirm.plan [⟨100,7,()⟩,⟨100,8,()⟩]
def perPress := presses.groupOffsets (fun r => some r.trigger.event)
def recording : Timeline Nat (Cue Nat String String) :=
  [⟨100,7,"ui","highlight"⟩,⟨100,7,"audio","click"⟩,⟨101,7,"vfx","flash"⟩,
   ⟨104,8,"ui","highlight"⟩,⟨105,8,"audio","click"⟩,⟨105,8,"vfx","flash"⟩]

#guard presses.synchronize 105 recording (perPress 1) == .assigned [0,1,2,3,4,5]
#guard presses.synchronize 105 recording (perPress 0) == .impossible
#guard presses.minimumSlack 105 recording (perPress 0) == some 1

def timing : String → String → Option (Interval Int)
  | "ui", "audio" => some ⟨-1,1,by decide⟩
  | "ui", "vfx" => some ⟨1,2,by decide⟩
  | _, _ => none

def order := presses.triggerOffsets timing
#guard presses.synchronize 105 recording order == .assigned [0,1,2,3,4,5]
def earlyFlash := recording.set 2 ⟨100,7,"vfx","flash"⟩
#guard presses.synchronize 105 earlyFlash (perPress 1) == .assigned [0,1,2,3,4,5]
#guard presses.synchronize 105 earlyFlash order == .impossible

def inspectFlash := match presses.explainSync 105 earlyFlash order with
  | .conflict core => core.filterMap (presses.conflictWitness? earlyFlash order core)
  | _ => []

#guard inspectFlash.map (fun w =>
  (w.source.trigger.event,w.source.channel,w.target.channel,
   w.adjustment.offset.lag.first,w.adjustment.offset.lag.last,
   w.adjustment.early,w.adjustment.late)) == [(7,"ui","vfx",1,2,1,0)]
#guard inspectFlash.all fun w =>
  (presses.matching earlyFlash).acceptsPairs (CuePlan.offsetCheck earlyFlash w.repaired) w.owners
end SystemsExamples.SynchronizeEachTriggerOccurrenceSeparately
```

`groupOffsets` generates offsets between distinct rules with the same `some` key. Return `none` to exclude a rule from timing comparisons while keeping its count, delay and asset checks. For example, use `fun r => if r.channel == "vfx" then none else some r.trigger.event` to synchronize only the highlight and click.

Use a unique ID per press. Reusing an ID merges its groups. `groupOffsets_valid` proves the generated indices are in range and distinct. `groupOffsets_allows_iff` proves the time bound applies exactly to pairs selected by the key. Starting with zero ticks lets `minimumSlack` find the smallest common tolerance across groups.

Use `triggerOffsets` when channel order matters. The interval measures the target start minus the source start. The click may lead or follow the highlight by one tick. The flash must follow it by one or two ticks. Moving the first flash to tick 100 meets the one-tick group limit but breaks the order rule. To enforce both, pass `perPress 1 ++ order` to `synchronize`.

`triggerOffsets_allows_iff` proves that the bounds apply only between distinct rules with the same occurrence ID, in either recording order. Returning intervals in both directions enforces both constraints. Returning `none` skips that direction. For a condition that also depends on asset variants or trigger times, `offsetsBy` takes two complete rules. It considers every ordered pair of distinct rules, so include the occurrence ID check in your function if needed.

Pass the conflict indices from `explainSync` to `conflictWitness?` with the same plan, recording and offsets. The example identifies press 7 and the UI-to-flash bound of one to two ticks. For the returned owners, lowering the minimum by one tick admits the observed flash. The upper bound needs no change.

Each call solves the assignment once with the selected offset removed from the conflict. `conflictWitness_spec` proves that every reported index yields an assignment that satisfies the remaining conflict constraints and fails the original conflict.

`w.repaired` puts the adjusted offset first and preserves the other offsets in the conflict. `conflictWitness_repaired` proves that the returned owners satisfy this list. `conflictWitness_adjustment_iff` proves that reducing either allowance below the reported value fails for those owners, even if the other allowance grows. Offsets outside the conflict may still fail. Use {ref "systems-synchronize-ui-sound-and-effects"}[the full slack search] to account for all offsets and alternative assignments.

## Synchronize UI, sound and effects
%%%
tag := "systems-synchronize-ui-sound-and-effects"
%%%

A confirmation triggers a checkmark, a chime and a burst. All three must start within ten ticks. The chime may lead or follow the checkmark by two ticks. The burst must start with the checkmark or up to three ticks later.

Import `Gamelib.Presentation.Attribution`.

```lean
namespace SystemsExamples.SynchronizeUiSoundAndEffects
open Gamelib

def response (channel : String) : CueRule Unit String String :=
  ⟨⟨100,()⟩,channel,[channel],⟨0,10,by decide⟩,⟨1,1,by decide⟩⟩

def confirmation : CuePlan Unit String String :=
  ⟨⟨[("ui",["ui"]),("audio",["audio"]),("vfx",["vfx"])]⟩,
    [response "ui",response "audio",response "vfx"]⟩

def chimeOffset : CuePlan.Offset := ⟨0,1,⟨-2,2,by decide⟩⟩
def burstOffset : CuePlan.Offset := ⟨0,2,⟨0,3,by decide⟩⟩
def offsets := [chimeOffset,burstOffset]

def recording (chime : Nat) : Timeline Nat (Cue Unit String String) :=
  [⟨chime,(),"audio","audio"⟩,⟨104,(),"ui","ui"⟩,⟨107,(),"vfx","vfx"⟩]

#guard confirmation.accepts 110 (recording 101)
#guard confirmation.synchronize 110 (recording 101) offsets == .impossible
#guard confirmation.explainSync 110 (recording 101) offsets == .conflict [0]
#guard confirmation.minimumSlack 110 (recording 101) offsets == some 1
#guard confirmation.assignAtMinimumSlack 110 (recording 101) offsets == some (1,[1,0,2])
#guard confirmation.explainSync 110 ((recording 102).drop 1) offsets == .shortage [1]
#guard confirmation.synchronize 110 (recording 102) offsets == .assigned [1,0,2]

def together := CuePlan.Offset.group [0,1,2]
#guard confirmation.synchronize 110 (recording 102) (offsets ++ together 4) == .impossible
#guard confirmation.synchronize 110 (recording 102) (offsets ++ together 5) == .assigned [1,0,2]
#guard confirmation.minimumSlack 110 (recording 102) (together 0) == some 5

def budgets : List CuePlan.OffsetBudget :=
  [{offset := chimeOffset, early := 1, late := 1},
   {offset := burstOffset, late := 2}]

#guard confirmation.minimumSlackWithin 110 (recording 101) budgets == some 1
#guard confirmation.assignAtMinimumSlackWithin 110 (recording 101) budgets == some (1,[1,0,2])
#guard confirmation.minimumSlackWithin 110 (recording 100) budgets == none

def adjustments : Option (List CuePlan.OffsetBudget) := do
  let (_,owners) ← confirmation.assignAtMinimumSlackWithin 110 (recording 101) budgets
  return budgets.map fun b => b.offset.required (recording 101) owners

#guard adjustments.map (fun bs => bs.map fun b => (b.early,b.late)) == some [(1,0),(0,0)]
#guard adjustments.any fun bs =>
  confirmation.synchronize 110 (recording 101) (bs.map CuePlan.OffsetBudget.full) ==
    .assigned [1,0,2]
end SystemsExamples.SynchronizeUiSoundAndEffects
```

Each offset names two distinct zero-based rule indices. The inclusive interval bounds the target time minus the source time. Tick 101 passes the chime's own window but precedes the checkmark by three ticks. Moving it to 102 meets the lower bound.

The chime at tick 102 and burst at tick 107 both meet their offsets from the checkmark at tick 104. They still start five ticks apart. Use `Offset.group [0,1,2] 4` to require every pair of distinct rules to start within four ticks. Append the group to the original offsets to keep the burst from preceding the checkmark.

`Offset.group` ignores duplicate indices. Fewer than two distinct indices produce no constraints, so a lone index receives no bounds check. `group_allows_iff` proves the inclusive time bound in either recording order. To measure the smallest possible spread across distinct rules, pass the zero-width group alone to `minimumSlack`. By `Offset.widen_group_zero`, widening the group by five gives exactly the constraints of `together 5`. Including other offsets in the slack search widens those too.

The check applies to every pair of occurrences assigned to the two rules. If either has no assigned occurrences, the offset adds no restriction. Set a positive minimum count to require a response. For repeated triggers that need separate timing, give each occurrence its own rule.

`synchronize` reports recording issues first, then the first invalid offset index. It tries the ordinary capacity assignment and searches alternatives when needed. The search can take exponential time. `synchronize_sound` proves that assigned owners satisfy the matching and timing checks. `synchronize_spec` rules out every assignment for `.impossible`.

Use `explainSync` to investigate an impossible assignment. In the example, `.conflict [0]` identifies the first timing constraint. Removing the chime from the recording instead gives `.shortage [1]`, which points to the audio rule.

:::table +header
*
  * Result
  * Meaning
*
  * `.shortage rules` or `.overload rules`
  * These rule counts already fail without timing constraints.
*
  * `.unassignable`
  * No assignment meets the base checks. The solver did not supply a shortage or overload certificate.
*
  * `.conflict indices`
  * The offsets at these zero-based positions conflict even with all other offsets removed.
:::

`explainSync` preserves successful assignments, recording issues and invalid offset reports. For a timing conflict, `explainSync_spec` proves that every proper sublist of the reported offsets admits an assignment with the original counts. Other conflicts can remain outside that list. Isolating a conflict can take one additional search per offset.

Use `minimumSlack` to measure how far a recording falls outside the timing specification. It returns the least number of ticks to subtract from every lower offset bound and add to every upper bound. In this example one tick widens the chime interval from `[−2, 2]` to `[−3, 3]` and the burst interval from `[0, 3]` to `[−1, 4]`. This permits the burst to precede the checkmark. Review the widened intervals before adopting them.

`some 0` means the original offsets work. `none` means recording or offset validation failed, or no assignment meets the original counts and individual response windows. `minimumSlack_spec` proves that an assignment exists exactly at or above the returned allowance. The search uses `Threshold.findWith?` to test a logarithmic number of allowances. Each test can require a new assignment search.

Use `assignAtMinimumSlack` to keep the assignment that established the minimum. In `some (1,[1,0,2])`, the first number is the allowance in ticks. The list gives the rule index for each cue in recording order. Rule 1 owns the chime, rule 0 owns the checkmark and rule 2 owns the burst. `assignAtMinimumSlack_spec` proves that running `synchronize` with the widened offsets would return these same owners.

Use `minimumSlackWithin` to protect the order of the effects. Each `OffsetBudget` sets separate limits on how much earlier or later the target may start. Omitted limits default to zero. Here the burst can start up to two ticks later than originally allowed, and its earliest start stays at the checkmark.

At allowance 1, `OffsetBudget.apply` gives the chime `[−3, 3]` and the burst `[0, 4]`. A chime at tick 100 would require two extra ticks of lead, exceeding its budget. `minimumSlackWithin_spec` characterizes every feasible allowance. `minimumSlackWithin_le` proves that no permitted adjustment has a smaller maximum endpoint change. Several endpoints may change even if moving just one would suffice. Use `assignAtMinimumSlackWithin` to keep the owners under these limits. Its specification uses `OffsetBudget.apply` at the returned allowance.

To change only the endpoints this assignment needs, call `Offset.required` with the recording and its owners in the same order. The example moves the chime's lower bound from −2 to −3. Its upper bound stays at 2 and the burst keeps both bounds. Apply `OffsetBudget.full` to these calculated changes to obtain the revised offsets.

When a rule owns several cues, the earliest target and latest source determine the lower bound. The latest target and earliest source determine the upper bound. If either rule has no cues, both changes are zero. Use valid offsets and one owner per cue. The calculation assumes the assignment has already passed the count and response checks.

`accepts_extensions_iff` proves that each change is necessary and that all changes together suffice for these owners. `assignAtMinimumSlackWithin_required` proves that the changes also respect the supplied budgets and the minimum common allowance. A different assignment could require fewer changes or a smaller sum of changes.

For other pair constraints use `Matching.solvePairs`. Its predicate takes two `(owner, itemIndex)` pairs in input order. `none` means no owner list passes `acceptsPairs`, which also requires valid bin indices.

## Price early and late responses separately
%%%
tag := "systems-price-early-and-late-responses-separately"
%%%

Two rules accept the same sound. The second rule should start one tick after the first. The recording contains two sounds separated by two ticks. Assigning them in recording order needs one extra tick of delay. Swapping owners needs three ticks of early allowance.

Import `Gamelib.Presentation.Attribution.Cost`.

```lean
namespace SystemsExamples.PriceEarlyAndLateResponsesSeparately
open Gamelib

def sound : CueRule Unit String String :=
  ⟨⟨100,()⟩,"audio",["ping"],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩
def plan : CuePlan Unit String String := ⟨⟨[("ping",["audio"])]⟩,[sound,sound]⟩
def trace : Timeline Nat (Cue Unit String String) :=
  [100,102].map fun t => ⟨t,(),"audio","ping"⟩
def lag : CuePlan.Offset := ⟨0,1,⟨1,1,by decide⟩⟩
def price (_ : CuePlan.Offset) : CuePlan.SlackPrice := { late := .linear 5 }

#guard plan.minimumTotalSlack 105 trace [lag] == some (1,[0,1])
#guard plan.minimumSlackCost price 105 trace [lag] == some (3,[1,0])
#guard plan.minimumSlackCostWithin price 105 trace [⟨lag,2,1⟩] == some (5,[0,1])
#guard plan.minimumSlackCostWithin price 105 trace [⟨lag,2,0⟩] == none

private def checkResult1 : Bool :=
  (plan.repairAtMinimumSlack? price 105 trace [lag]).any fun (ticks,r) =>
    ticks == 1 && r.total == 5 && r.owners == [0,1]
#guard checkResult1
private def checkResult2 : Bool :=
  (plan.repairAtMinimumSlackWithin? price 105 trace [⟨lag,3,0⟩]).any fun (ticks,r) =>
    ticks == 3 && r.total == 3 && r.owners == [1,0]
#guard checkResult2

def proposal := plan.repairSlackWithin? price 105 trace [⟨lag,2,1⟩]
#guard proposal.any fun r =>
  r.total == 5 && r.owners == [0,1] &&
  (r.changes.map fun row =>
    (row.change.early,row.change.late,row.earlyCost,row.lateCost)) == [(0,1,0,5)] &&
  (plan.matching trace).acceptsPairs (CuePlan.offsetCheck trace r.repaired) r.owners
end SystemsExamples.PriceEarlyAndLateResponsesSeparately
```

Each early tick costs one point by default. Charging five points per late tick makes the three-tick change cheaper. Capping early changes at two ticks forces the five-point solution. A zero late allowance then leaves no solution.

Use `repairAtMinimumSlack?` to minimize the largest endpoint change first. In this example the one-tick repair wins even though it costs five points. With a zero late allowance, `repairAtMinimumSlackWithin?` selects the three-tick early change. Both return the smallest feasible maximum in ticks and the cheapest repair at that maximum. They preserve the original count and response windows. If several assignments tie on both measures, the search returns one of them.

The price function receives the offset, including its source and target rule indices. Each direction accepts a `Charge`, including {ref "assets-charge-for-blocks-and-tiers"}[block and tier prices]. Prices apply once per offset entry. A zero price makes a change free. Use a zero allowance to forbid it.

`minimumSlackCostWithin_le` proves that no feasible changes within the limits cost less, even with different owners. The returned number measures cost.

Use `repairSlack?` or `repairSlackWithin?` to get the changes in ticks alongside their prices. The example keeps the lower bound at one tick and raises the upper bound to two ticks at a cost of five points. Each row retains the original offset in `row.change.offset`. Unchanged and duplicate entries keep their input positions.

`r.repaired` contains the adjusted offsets. The last check tests the selected owners directly. Running `synchronize` again may find a different assignment. `repairSlackWithin_spec` proves that the selected owners satisfy the adjusted offsets, that the changes stay within their limits and that the row costs sum to the minimum. The recorded timestamps stay fixed.

## Minimize the sum of timing changes
%%%
tag := "systems-minimize-the-sum-of-timing-changes"
%%%

Three identical sounds play at ticks 100, 101 and 102. Each rule must own one sound. The offsets form a cycle, so at least one bound has to change.

Import `Gamelib.Presentation.Attribution.Cost`, `Gamelib.Presentation.Attribution.Slack`.

```lean
namespace SystemsExamples.MinimizeTheSumOfTimingChanges
open Gamelib

def sound : CueRule Unit String String :=
  ⟨⟨100,()⟩,"audio",["ping"],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩

def plan : CuePlan Unit String String :=
  ⟨⟨[("ping",["audio"])]⟩,[sound,sound,sound]⟩

def trace : Timeline Nat (Cue Unit String String) :=
  [100,101,102].map fun t => ⟨t,(),"audio","ping"⟩

def cycle : List CuePlan.Offset :=
  [⟨0,1,⟨1,2,by decide⟩⟩,⟨1,2,⟨1,2,by decide⟩⟩,⟨2,0,⟨1,2,by decide⟩⟩]

#guard plan.minimumTotalSlack 105 trace cycle == some (3,[0,1,2])
#guard plan.minimumSlack 105 trace cycle == some 2

def limits : List CuePlan.OffsetBudget := cycle.map fun o => ⟨o,2,2⟩
#guard (plan.minimumTotalSlackWithin 105 trace limits).map Prod.fst == some 4
end SystemsExamples.MinimizeTheSumOfTimingChanges
```

With owners `[0,1,2]`, the last offset needs a lower bound of −2 instead of 1. Moving that endpoint by three ticks minimizes the sum. Capping each change at two ticks rules out this assignment. Owners `[0,2,1]` need two changes of two ticks each.

Both total-cost searches return the sum and one owner per recorded cue. `CuePlan.totalSlack` adds the early and late changes from `Offset.required` once per offset entry, including duplicates. Multiple occurrences of a cue affect the required bounds without multiplying the cost. Use {ref "systems-price-early-and-late-responses-separately"}[`repairAtMinimumSlack?`] with unit prices to minimize the sum among assignments with the smallest maximum change.

`minimumTotalSlackWithin_le` proves that every feasible adjustment within budget costs at least the returned total, even if it uses different owners. A result of `none` indicates invalid input or no feasible assignment. Unrestricted changes still preserve count limits and individual response windows.

The two total-cost searches use the timing changes already forced by the assigned cues as a lower bound. `CuePlan.totalSlack_mono` proves that assigning more cues cannot reduce this sum. Once the bound reaches the best complete cost, the search skips the remaining choices for that prefix. For example, if the first two cues already require one tick of slack and a complete assignment costs one tick, changing the owners of later cues cannot improve it.

For a custom cost, use `Matching.minimizePairs link cost`. It returns `some (owners,cost)` for the first least-cost assignment in candidate order. The search filters incompatible choices and prunes branches with impossible counts. It may still visit exponentially many assignments. Use `solvePairs` when any feasible assignment will do.

If you have a lower bound on the cost of completing a prefix, pass it to `Matching.minimizePairsWith`. The proof must cover every suffix. Both functions receive owners in recording order. Here each item assigned to bin 1 costs one point.

Import `Gamelib.Verification.Matching.Pairs`, `Gamelib.Verification.Matching.Minimum`.

```lean
namespace SystemsExamples.MinimizeTheSumOfTimingChanges2
open Gamelib

def bins : Matching :=
  ⟨[[1,0],[1,0],[1,0]],[⟨0,2,by decide⟩,⟨0,3,by decide⟩]⟩

def cost (xs : List Nat) := xs.count 1

#guard bins.solveCounts?.any fun owners => bins.accepts owners
#guard bins.minimizePairsWith (fun _ _ => true) cost cost (by
  intro pre rest
  simp [cost,List.count_append]) == some ([1,0,0],1)
end SystemsExamples.MinimizeTheSumOfTimingChanges2
```

Use `solveCounts?` to find any allocation that meets the counts. Here bin 0 holds at most two of the three items, so at least one must use bin 1. The minimum-cost result uses bin 1 exactly once.

## Check a playback log
%%%
tag := "systems-check-a-playback-log"
%%%

Use `Playback.transition before after cues` to generate stops, starts and one-shot commands from two lists of persistent tracks. `Playback.run_transition` proves that duplicate-free lists produce the requested final tracks even if the initial tracks appear in a different order.

Use `Playback.run` to find the first repeated start or inactive stop. Event positions start at 1 and count one-shot cues. Use `Playback.audit` when you also know which tracks should remain active. It rejects duplicate initial tracks before reading the log and duplicate target tracks after a successful run.

Import `Gamelib.Presentation.Playback`.

```lean
namespace SystemsExamples.CheckAPlaybackLog
open Gamelib

def rain : Track String Nat := ⟨"particles", 7⟩
def wind : Track String Nat := ⟨"music", 8⟩
def chime : Track String Nat := ⟨"sound", 9⟩

#guard Playback.audit [rain, wind] [wind] [.once chime] ==
  some (.mismatch [] [rain])
#guard Playback.audit [rain, wind] [wind] [.once chime, .stop rain] == none
#guard Playback.audit [rain] [] [.stop rain, .once chime, .stop rain] ==
  some (.inactive 3 rain)
end SystemsExamples.CheckAPlaybackLog
```

`.mismatch missing unexpected` lists missing tracks in target order and unexpected tracks in playback order, with the newest starts first. `Playback.audit_iff` proves that an audit passes exactly when the run succeeds and its result is a permutation of the target. One-shot cues leave persistent tracks unchanged. Import `Gamelib.Presentation.Lifecycle` to use `Presentation.contract` to check the catalog, exact command order and required cues at each step.

Given unique initial tracks, `Presentation.monitor_audit` proves that a trace accepted by `System.monitor` with the presentation contract passes the playback audit. If that contract holds for every step, `Presentation.contract_replay` covers every successful replay.

## Measure peak load during playback
%%%
tag := "systems-measure-peak-load-during-playback"
%%%

Two music changes can leave the same track playing but need different numbers of voices. Assign each track a cost. Use zero for channels outside the budget.

Import `Gamelib.Presentation.Playback`.

```lean
namespace SystemsExamples.MeasurePeakLoadDuringPlayback
open Gamelib

def oldTheme : Track String Nat := ⟨"music", 1⟩
def newTheme : Track String Nat := ⟨"music", 2⟩
def voices (t : Track String Nat) := if t.channel == "music" then 1 else 0

#guard (Playback.peak voices [oldTheme] [.start newTheme, .stop oldTheme]).toOption ==
  some ⟨1, 2⟩
#guard (Playback.peak voices [oldTheme] [.stop oldTheme, .start newTheme]).toOption ==
  some ⟨0, 1⟩
end SystemsExamples.MeasurePeakLoadDuringPlayback
```

`Playback.peak` returns the first index with the highest load. Index 0 measures the initial tracks. Later indices count commands. The first log needs two voices at command 1. The second needs only one. An invalid command anywhere in the log returns the same error as `Playback.run`.

A one-shot cue adds its cost only at its own command, even if the same track is already playing. For clips with start and end times, use {ref "audio-limit-overlapping-sounds-and-effects"}[Capacity.peak].

`Playback.peak_sound` proves the reported index reaches the maximum first. `Playback.peak_le_iff` proves that comparing the peak with a budget covers every prefix, including the empty one.

## Find the heaviest reachable transition
%%%
tag := "systems-find-the-heaviest-reachable-transition"
%%%

Use `System.stepPeak` when two actions can leave the game in the same state but consume different resources. Give it an initial measurement, a function of the source state, action and actual output, the available inputs and an action limit. The limit includes the action being measured.

In this scene, input `true` briefly plays a second track. Both inputs leave the original track playing. Checking just the final state would count one voice every time.

Import `Gamelib.Presentation.Lifecycle`, `Gamelib.Verification.Branch.Peak`.

```lean
namespace SystemsExamples.FindTheHeaviestReachableTransition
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

private def checkResult1 : Bool :=
  match search [false, true] 1 with
    | .exact _ path =>
      match scene.explainLoad game voices path with
      | some (.ok snap) =>
        snap.peak == ⟨1, 2⟩ && snap.active == [layer, theme] &&
          snap.command == some (.start layer)
      | _ => false
    | _ => false
#guard checkResult1
end SystemsExamples.FindTheHeaviestReachableTransition
```

`Presentation.stepLoad` checks the emitted commands against the persistent tracks at both ends. A playback error or a mismatch scores `.invalid`, which outranks every numeric load. Pass the witness path to `Presentation.explainLoad`. It inspects the last transition of an accepted path. An empty path checks the initial tracks.

- `some (.ok snap)` gives the earliest peak within that transition, its persistent tracks and the command at that index. A one-shot cue contributes to the load through `snap.command`. It leaves `snap.active` unchanged. Index 0 has no command.
- `some (.error issue)` gives the playback error from `Playback.audit`.
- `none` means the game rejected an input on the path.

Use `Playback.explain` directly for a supplied log and `Presentation.contract` for catalog bindings and exact cue order. For other transition scores, `System.inspectLast` runs the setup without retaining its signals. `System.stepScore_iff_inspectLast` connects the result to the search score for paths over the supplied actions.

The search keeps a separate entry for each reachable pair of game state and last score. Choose a total order for the scores. `System.stepPeak_sound` proves that the reported path is a shortest witness. An `.exact` result bounds every accepted path over the supplied inputs. A `.throughLimit` result bounds paths up to the limit. An `.invalidCertificate` result gives no bound.

If the inputs cover all enabled actions at reachable states, `System.stepPeak_le` extends an exact bound to every reachable transition. For playback, `Playback.load_le_iff` turns a numeric bound into a successful audit and a bound on every command prefix.

# Related guides
%%%
tag := "systems-related-guides"
%%%

## {ref "economy"}[Economy and production]
%%%
tag := "systems-ref-economyeconomy-and-production"
%%%

- <a name="find-repeatable-gains"></a>{ref "economy-find-repeatable-gains"}[Find repeatable gains]
- <a name="bound-cash-over-any-number-of-trades"></a>{ref "economy-bound-cash-over-any-number-of-trades"}[Bound cash over any number of trades]
- <a name="check-crafting-and-exchanges-across-several-resources"></a>{ref "economy-check-crafting-and-exchanges-across-several-resources"}[Check crafting and exchanges across several resources]
- <a name="find-the-smallest-grants-that-unlock-crafting"></a>{ref "economy-find-the-smallest-grants-that-unlock-crafting"}[Find the smallest grants that unlock crafting]
- <a name="trade-off-grants-against-crafting-steps"></a>{ref "economy-trade-off-grants-against-crafting-steps"}[Trade off grants against crafting steps]
- <a name="compare-crafting-time-with-recipe-count"></a>{ref "economy-compare-crafting-time-with-recipe-count"}[Compare crafting time with recipe count]
- <a name="check-for-unlimited-production"></a>{ref "economy-check-for-unlimited-production"}[Check for unlimited production]

## {ref "controls"}[Input and focus]
%%%
tag := "systems-ref-controlsinput-and-focus"
%%%

- <a name="rebind-controls-across-contexts"></a>{ref "controls-rebind-controls-across-contexts"}[Rebind controls across contexts]
- <a name="reduce-the-number-of-physical-controls"></a>{ref "controls-reduce-the-number-of-physical-controls"}[Reduce the number of physical controls]
- <a name="replay-the-same-actions-after-rebinding"></a>{ref "controls-replay-the-same-actions-after-rebinding"}[Replay the same actions after rebinding]
- <a name="minimize-effort-across-a-replay"></a>{ref "controls-minimize-effort-across-a-replay"}[Minimize effort across a replay]
- <a name="find-actions-blocked-by-input-restrictions"></a>{ref "controls-find-actions-blocked-by-input-restrictions"}[Find actions blocked by input restrictions]
- <a name="choose-controls-during-live-play"></a>{ref "controls-choose-controls-during-live-play"}[Choose controls during live play]
- <a name="explain-why-live-controls-fail"></a>{ref "controls-explain-why-live-controls-fail"}[Explain why live controls fail]
- <a name="find-an-action-lost-after-rebinding"></a>{ref "controls-find-an-action-lost-after-rebinding"}[Find an action lost after rebinding]
- <a name="follow-controller-focus-across-screens"></a>{ref "controls-follow-controller-focus-across-screens"}[Follow controller focus across screens]
- <a name="restore-focus-through-nested-dialogs"></a>{ref "controls-restore-focus-through-nested-dialogs"}[Restore focus through nested dialogs]
- <a name="detect-unbounded-dialog-nesting"></a>{ref "controls-detect-unbounded-dialog-nesting"}[Detect unbounded dialog nesting]

## {ref "text"}[Localization and captions]
%%%
tag := "systems-ref-textlocalization-and-captions"
%%%

- <a name="find-ambiguous-controls-after-translation"></a>{ref "text-find-ambiguous-controls-after-translation"}[Find ambiguous controls after translation]
