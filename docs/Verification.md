# Verification guide

[README](../README.md) · [Module guide](Modules.md) · [Checking interacting systems](Systems.md) · [Modeling guide](Modeling.md) · [Finite models](Finite.md)

Build the package, then save one example at a time as `Check.lean` and run `lake env lean Check.lean`. Each example stands on its own.

## 1. Find overlapping rules

The input 10 satisfies both `≤ 10` and `≥ 10`. In a [decision table](../Gamelib/Logic/Decision.lean), `explain` returns the first match, `low`. Use `audit` to find both matches, then change the first condition to `< 10`.

```lean
import Gamelib.Logic.Decision
open Gamelib

def rules : Decision Nat Bool := [
  onValue "low" (· ≤ 10) false,
  onValue "high" (· ≥ 10) true
]

#guard rules.explain 10 == some ("low", false)
#guard (rules.audit [9, 10, 11]).overlaps == [(10, ["low", "high"])]

def disjoint : Decision Nat Bool := [
  onValue "low" (· < 10) false,
  onValue "high" (· ≥ 10) true
]

#guard (disjoint.audit [9, 10, 11]).unique
```

A result of `unique = true` means each input in the sample matches exactly one row and all row names are distinct. This example covers 9, 10 and 11. Check `unused` for rows the sample never selects.

### Find a playable route to a choice

Use [`Decision.branch`](../Gamelib/Verification/Branch.lean) to check a row from the initial state. Pass the allowed inputs, the maximum number of inputs and the zero-based row index. Labels may repeat.

```lean
import Gamelib.Verification.Branch
open Gamelib

def dialogue : Decision (Nat × String) (Change Nat String) := [
  onValue "read" (· == (0,"read")) ⟨1,["clue"]⟩,
  onValue "ask" (· == (1,"ask")) ⟨1,["answer"]⟩,
  onValue "ask" (· == (1,"ask")) ⟨2,["secret"]⟩,
  onValue "leave" (· == (2,"leave")) ⟨3,["exit"]⟩
]

def inputs := ["read","ask","leave"]
#guard dialogue.branch 0 inputs 1 1 == .cutoff
#guard dialogue.branch 0 inputs 2 1 == .selected ["read","ask"]
#guard dialogue.branch 0 inputs 2 2 == .shadowed ["read","ask"]
#guard dialogue.branch 0 inputs 2 3 == .disabled
#guard dialogue.blocker 0 2 ["read","ask"] == some 1
#guard (dialogue.system 0).findTransition (dialogue.blocks 2 1) inputs 2 ==
  .found ["read","ask"]
```

After `read`, both `ask` rows accept the same input. Row 1 wins. Row 2 can never win, so the player cannot enter state 2 to leave.

Use `blocker start i path` to identify the earlier row that won over row `i` on the last input. Both rows here have the label `ask`. The index identifies the winner even when labels repeat. You get `none` for an empty or rejected path, a missing row, a false guard or a win by row `i`.

One loss can coexist with a win on another path. Use `branch` to check whether the row ever wins. For a `shadowed` result, `shadowed_blocker` proves that an earlier row won on the returned path. Different rows may win elsewhere. Search with `rows.blocks i j` to find a shortest path where row `j` takes priority over row `i` while both accept.

`branch_sound` proves that `selected` gives a shortest winning path and `shadowed` gives a shortest path satisfying the guard while ruling out a win at any depth. Both paths include the final input. For `disabled`, `disabled_guard` proves the guard stays false after every playable sequence. All guarantees use the supplied inputs. A `cutoff` rules out wins only through the bound. Check the index for `unknownRow`. Treat `invalidCertificate` as inconclusive.

For any `System`, use `findTransition` with a predicate on the prior state, input and resulting change. It can find a signal even when the action leaves the state unchanged. Rejected actions never trigger the predicate.

### Check every natural number

For rules with constant outputs on half-open ranges, use [Band](../Gamelib/Logic/Bands.lean). Membership can change at a start or an exclusive stop. `Band.representative` proves that every input has the same matching labels as one of those boundaries or zero.

```lean
import Gamelib.Logic.Bands
open Gamelib

def prices : List (Band Nat) :=
  [⟨"free", 0, some 5, 0⟩, ⟨"paid", 5, none, 10⟩]

def charge := Band.resolve prices (by decide)
#guard charge 4 == 0 && charge 5 == 10

def gap := [Band.mk "free" 0 (some 4) 0, Band.mk "paid" 5 none 10]
#guard (Band.audit gap).gaps == [4]
```

`Band.partitioned_iff` covers the unbounded tail as well. Each input must match exactly one row. Check `Band.audit` separately for duplicate labels or unused rows, including empty ranges.

## 2. Find the first violation in a trace

Add 1, 2 and 3 to a counter that may increase by at most 2 per step. [System.monitor](../Gamelib/Logic/Contract.lean) reports that the third input violates the `step` contract. The counter held 3 before that input.

```lean
import Gamelib.Logic.Contract
open Gamelib

def counter : Gamelib.System Nat Nat Unit :=
  ⟨0, fun s n => some ⟨s + n, []⟩⟩

def limit : Contract Nat Nat Unit :=
  Contract.increasesByAtMost "step" id 2

#guard (counter.monitor [limit] [1, 2]).isOk
#guard match counter.monitor [limit] [1, 2, 3] with
  | .error f => f.index == 3 && f.before == 3 && f.violations == ["step"]
  | .ok _ => false
```

`Failure.index` counts from 1. Use `outcome` and `violations` to identify the cause.

| Cause | `outcome` | `violations` |
|---|---|---|
| The system rejected the transition | `none` | Empty list |
| The transition broke a contract | `some` with the transition result | Names of the contracts it broke |

To prove a condition holds in every reachable state, use [System.invariant](../Gamelib/Simulation/Dynamics.lean). Prove the condition holds in the initial state. Then prove that every successful transition from a state satisfying the condition preserves it.

### Find a shortest contract violation

A menu should emit one click for every accepted press. The second press closes the menu silently. The third key in the input list is unbound.

```lean
import Gamelib.Verification.Search
open Gamelib

def menu (fixed : Bool) : Gamelib.System Bool String String where
  initial := false
  step shown key :=
    if !shown && key == "open" then some ⟨true,["click"]⟩
    else if shown && key == "close" then some ⟨false,if fixed then ["click"] else []⟩
    else none

def keys := ["open","close","extra"]
def click : Contract Bool String String := .emits "one click" (· == "click") 1

#guard (menu false).findBreach keys 1 [click] == .cutoff
#guard (menu false).findBreach keys 2 [click] == .found ["open","close"]
#guard (menu true).findBreach keys 1 [click] == .unreachable
#guard match (menu false).monitor [click] ["open","close"] with
  | .error f => f.index == 2 && f.violations == ["one click"]
  | _ => false
```

`findBreach` checks contracts on accepted actions. A rejected input ends that branch. To check rejection feedback as well, use [`findInputIssue`](Audio.md#check-feedback-on-accepted-and-rejected-inputs).

The search keeps one shortest path per state and checks each outgoing action, including actions that lead to the same destination. Include any history needed by a rule in the state. Use `breach` for bounded trace enumeration when the state lacks a hash function or decidable equality.

`findBreach_sound` proves that a found path is a shortest accepted replay that fails monitoring. By `findBreach_last`, the failure index equals the path length and the report lists all failed labels in rule order. A cutoff rules out failures through the inclusive limit. An unreachable result rules them out at every depth for the listed inputs. With a proof that these inputs cover all enabled actions, `findBreach_unreachable` establishes the contracts on every reachable transition. An invalid certificate gives no verdict.

### Search several checks in one pass

Use `ReplayAudit` to check the opening state and accepted transitions. This example tracks inventory capacity and a missing pickup sound. The missing sound occurs first, so the combined search reports it even though capacity has priority on ties.

```lean
import Gamelib.Verification.ReplayAudit
open Gamelib

def pickup : System Nat Unit String :=
  ⟨0,fun n _ => some ⟨n+1,[]⟩⟩

def capacity : ReplayAudit Nat Unit String Nat where
  initial n := if n > 1 then some n else none
  step _ _ out := if out.state > 1 then some out.state else none

def sound : ReplayAudit Nat Unit String String where
  step _ _ out := if out.signals.contains "pickup" then none else some "pickup"

def checks := capacity.combine sound
#guard checks.findIssue pickup [()] 2 == .found [()]
#guard checks.diagnose pickup [(),()] == some (.inr "pickup")
#guard checks.diagnose {pickup with initial := 1} [()] == some (.inl 2)
#guard checks.findIssue {pickup with initial := 2} [] 0 == .found []
```

`.inl` carries the first check's diagnostic and `.inr` carries the second's. The search checks the opening once at depth zero. At each accepted input, it runs the second check only if the first passes. A rejected input stops that branch. Use `System.findInputIssue` when the rejection itself matters.

`combine_findIssue_spec` proves that a found path is shortest across the checks. `findIssue_last` identifies the failing transition or opening state. A cutoff excludes failures through the limit. If the listed inputs cover every enabled action, `findIssue_unreachable` establishes `Valid` for the opening and every reachable transition. Apply `combine_valid` to recover each component's guarantee.

### Inspect the first stop in a recording

Use `ReplayAudit.inspect` to see where a recording stopped. In this game a pickup adds one token. The second pickup exceeds capacity. After two tokens the game rejects further pickups.

```lean
import Gamelib.Verification.ReplayAudit
open Gamelib

def collect : System Nat Unit String :=
  ⟨0,fun n _ => if n < 2 then some ⟨n+1,["token"]⟩ else none⟩

def limit (maxTokens : Nat) : ReplayAudit Nat Unit String String where
  initial n := if n > maxTokens then some "opening stock" else none
  step _ _ out := if out.state > maxTokens then some "full" else none

#guard (limit 1).inspect collect [()] == .passed 1
#guard (limit 1).inspect collect [(),(),()] == .failed 1 1 () 2 ["token"] "full"
#guard (limit 2).inspect collect [(),(),()] == .rejected 2 2 ()
#guard (limit 1).inspect {collect with initial := 2} [] == .opening 2 "opening stock"
```

Input indices start at zero. The report stops at the first failure or rejection.

| Report | What it records |
|---|---|
| `.passed state` | Every input ran and all checks passed. |
| `.opening state error` | The initial check failed before any input. |
| `.rejected index before action` | The game rejected this input after a clean prefix. |
| `.failed index before action after signals error` | The game accepted the input and the check failed. The signals belong to that input alone. |

`report.diagnostic` gives the same result as `diagnose`, which returns `none` for both a rejection and a complete pass. `inspect_passed_iff` proves that a pass requires a successful replay ending in the reported state and no diagnostic. `inspect_spec` connects the reported input and snapshots to the game. For a failure at index `i`, `inspect_failed_prefix` proves that `path.take (i+1)` yields the same report. For a shortest path from `findIssue`, `findIssue_inspect` places the error at the opening or the final input.

### Find a specific first error or rejection

A direct jump skips a checkpoint. Walking first allows a jump, but the landing sound then goes missing. Use `findStop` to reproduce the sound error even though a different failure needs fewer inputs.

```lean
import Gamelib.Verification.ReplayAudit
open Gamelib

inductive Input where
  | walk | jump
  deriving DecidableEq

def course : System Nat Input String where
  initial := 0
  step s a := match s,a with
    | 0,.walk => some ⟨1,["step"]⟩
    | 0,.jump => some ⟨2,["land"]⟩
    | 1,.jump => some ⟨2,[]⟩
    | _,_ => none

def rules : ReplayAudit Nat Input String String where
  step s a out :=
    if a == .jump && s == 0 then some "checkpoint"
    else if out.signals.isEmpty then some "sound"
    else none

def keys : List Input := [.jump,.walk]
def silent : StopFilter Nat Input String String := .diagnostic (· == "sound")

#guard rules.findIssue course keys 2 == .found [.jump]
#guard rules.findStop course silent keys 2 == .found [.walk,.jump]
#guard rules.findStop course silent [.jump] 2 == .unreachable
#guard rules.findStop course {rejected := fun _ _ => true} keys 2 == .found [.walk,.walk]

def recording : List Input := [.walk,.jump,.walk]
#guard (rules.inspect course recording).trim recording == [.walk,.jump]
```

A filter selects the first stop on each path. A rejected input or an earlier error closes the branch even when the filter ignores it. Combined audits still give the first check priority on ties. To include later errors, [filter the full recording](#report-failures-after-the-first-error).

`StopFilter.diagnostic` tests opening and transition errors. For more context, supply `opening`, `failed` or `rejected` predicates. Omitted predicates return false. The search visits states by shortest distance, so predicates can inspect the current state and immediate result. Include any relevant history in the state.

`findStop_spec` proves shortest length among matches using the listed inputs. A cutoff excludes matches through the search limit. `ReplayReport.trim` drops unused inputs after the first stop. `inspect_trim` proves replaying this prefix yields the same report, and `findStop_trim` proves that a found path has no unused inputs.

### Report failures after the first error

A pickup has no sound. The next pickup also exceeds capacity. Use `ReplayAudit.collect` to keep every check's diagnostic at each step and `timeline` to continue after a failure.

```lean
import Gamelib.Verification.ReplayAudit
open Gamelib

def pickup : System Nat Unit String :=
  ⟨0,fun n _ => if n < 2 then some ⟨n+1,[]⟩ else none⟩

def sound : ReplayAudit Nat Unit String String where
  step _ _ out := if out.signals.contains "pickup" then none else some "silent"

def capacity : ReplayAudit Nat Unit String String where
  step _ _ out := if out.state > 1 then some "full" else none

def checks := ReplayAudit.collect [sound,capacity]
#guard checks.timeline pickup [(),(),(),()] ==
  [.failed 0 0 () 1 [] ["silent"],.failed 1 1 () 2 [] ["silent","full"],.rejected 2 2 ()]

def overflow := checks.filterMap (fun errors => errors.find? (· == "full"))
#guard overflow.findIssue pickup [()] 2 == .found [(),()]
#guard overflow.inspect pickup [(),()] == .failed 1 1 () 2 [] "full"
```

`collect` preserves declaration order and duplicate messages. Checks must use the same diagnostic type. To mix types, map each diagnostic into a shared type with `check.filterMap (fun d => some (tag d))`. Use `combine` when you only need the first diagnostic at a given input.

`timeline` records opening errors, then every failed transition and the first rejection. It skips successful inputs. A rejection ends the recording because there is no next state. An empty timeline means the entire recording passed. `timeline_failed_iff` relates each reported transition to its input index, the state reached before it and the signals it emitted.

`filterMap` skips errors mapped to `none`. In the example, the first pickup still advances the game. `filterMap_findIssue` proves that a found path is shortest among paths containing a selected error. Use `findStop` when earlier errors should disqualify the path.

### Reproduce an exact event sequence

A single input can emit several signals. Other inputs may move the player without emitting anything. Use `System.signalRoute` when the event order and final state both matter.

```lean
import Gamelib.Verification.SignalRoute
open Gamelib

def tour : System Nat String String where
  initial := 0
  step s key := match s, key with
    | 0, "enter" => some ⟨1, ["bell", "welcome"]⟩
    | 0, "skip" => some ⟨1, ["welcome"]⟩
    | 1, "leave" => some ⟨2, []⟩
    | _, _ => none

def keys := ["enter","skip","leave"]
#guard tour.signalRoute ["bell","welcome"] keys 2 (· == 2) == .found ["enter","leave"]
#guard tour.signalRoute ["welcome"] keys 2 (· == 2) == .found ["skip","leave"]
#guard tour.signalRoute ["bell"] keys 2 (· == 2) == .unreachable
```

The search counts inputs and compares the complete signal list, including repetitions. An empty target permits only silent steps. Pass `fun _ => true` to accept any final state. The search tracks the game state and the number of matched signals. It can revisit the same state after a different number of signals.

`signalRoute_spec` proves that a found path is shortest among paths using the listed inputs. A cutoff rules out matches through the input limit. An unreachable result rules out all matches. An invalid certificate gives no guarantee.

### Reproduce selected events or complete steps

A new build might add telemetry, rename controls or move an audio cue to a later input. Choose the comparison that matches the requirement.

Use `System.mapSignals` to select a channel. Return an empty list to drop an event, a singleton to rename it or several signals to expand it. The following check finds the shortest way to play the chime and reach the exit. It permits any number of telemetry events.

```lean
import Gamelib.Verification.SignalRoute
open Gamelib

def tour : System Nat String String where
  initial := 0
  step s key := match s, key with
    | 0, "enter" => some ⟨1, ["log","bell","log"]⟩
    | 1, "leave" => some ⟨2, ["log"]⟩
    | _, _ => none

def audio := tour.mapSignals fun e => if e == "bell" then ["chime"] else []
#guard audio.signalRoute ["chime"] ["enter","leave"] 2 (· == 2) ==
  .found ["enter","leave"]
```

`mapSignals_replay` proves that projection preserves the order of the selected signals. `mapSignals_endpoint` and `mapSignals_reachable` preserve input rejection, final states and reachability. `mapSignals_route` proves minimality against the original game's replays.

Use `Observation.capture` when each event must occur on the same input as in a reference recording. It stores the initial observation and one entry per accepted input, including silent steps. `Observation.reproduce` finds inputs in a second game that match this recording. The games can use different input, state and event types.

```lean
import Gamelib.Verification.Observation
open Gamelib

def old : System Bool Unit Bool :=
  ⟨false,fun s _ => some ⟨!s, if s then [] else [true]⟩⟩

def updated : System Nat String String where
  initial := 0
  step s key := match s, key with
    | 0, "skip" => some ⟨1, ["log"]⟩
    | 0, "open" => some ⟨1, ["log","chime"]⟩
    | 1, "close" => some ⟨0, []⟩
    | _, _ => none

def before : Observation Bool Bool Bool Bool := ⟨id,fun b => [b]⟩
def after : Observation Nat String Bool Bool :=
  ⟨(· == 1),fun e => if e == "chime" then [true] else []⟩

def reconstruct (keys : List String) :=
  (before.capture old [(),()]).map (after.reproduce updated keys)

#guard reconstruct ["skip","open","close"] == some (.found ["open","close"])
#guard reconstruct ["skip","close"] == some .unreachable
#guard after.capture updated ["open","open"] == none
```

`capture` returns `none` if any input fails. `record` retains the accepted prefix. `capture_length` proves that a successful recording has one entry per input after the initial observation, so the search uses that count as its depth limit. `reproduce_spec` covers the supplied inputs. `reproduce_found` proves that the returned path replays successfully and reproduces every recorded step. Multiple paths can give the same observations. A match establishes the observed states and events without identifying the original controls or hidden state.

### Check whether a recording identifies the inputs

Two buttons can produce the same observation and reach the same hidden state. Use `Observation.classifyRecording` before inferring which button the player pressed.

```lean
import Gamelib.Verification.Observation
open Gamelib

def menu : System Nat String Unit where
  initial := 0
  step s key := match s, key with
    | 0, "enter" | 0, "tap" => some ⟨1,[]⟩
    | 1, "next" => some ⟨2,[]⟩
    | _, _ => none

def screen : Observation Nat Unit Nat Unit := ⟨id,fun _ => []⟩
def target : Nat × List (Nat × List Unit) := (0,[(1,[]),(2,[])])

#guard screen.classifyRecording menu ["enter","tap","next"] target ==
  .ambiguous ["enter","next"] ["tap","next"]
#guard screen.classifyRecording menu ["enter","next"] target == .unique ["enter","next"]
#guard screen.classifyRecording menu ["enter"] target == .impossible

#guard menu.otherRoute ["enter","next"] ["enter","tap","next"] 2 (· == 2) ==
  .found ["tap","next"]
```

`classifyRecording_spec` proves the classification for the supplied inputs. An ambiguous result gives two distinct paths that reproduce every frame. A unique result rules out every other input list. An impossible result excludes all matches. An invalid certificate gives no conclusion. The recording length bounds the search because each accepted input produces one frame.

For a state goal alone, `System.otherRoute` excludes one exact input list and finds a shortest alternative. A shorter prefix, a longer path with an extra loop or a path through the same states can qualify. The reference need not reach the goal. `otherRoute_spec` proves minimality and the usual depth guarantees. `markPath` tracks the matching input position until the first difference so that converging paths stay distinguishable.

### Find the shortest ambiguous recording

Use `Observation.findAmbiguity` to test a recording format before collecting logs. This menu records a tone for either answer. Keeping the destination screen distinguishes the choices.

```lean
import Gamelib.Verification.Ambiguity
open Gamelib

def menu : System Nat String String where
  initial := 0
  step s key := match s, key with
    | 0, "open" => some ⟨1,[]⟩
    | 1, "accept" => some ⟨2,["tone"]⟩
    | 1, "decline" => some ⟨3,["tone"]⟩
    | _, _ => none

def keys := ["open","accept","decline"]
def sound : Observation Nat String Unit String := ⟨fun _ => (),fun e => [e]⟩
def screen : Observation Nat String Nat String := ⟨id,fun e => [e]⟩

#guard sound.findAmbiguity menu keys 1 == .cutoff
#guard sound.findAmbiguity menu keys 2 == .found ["open"] "accept" "decline"
#guard screen.findAmbiguity menu keys 3 == .unreachable
```

For `.found setup a b`, append `[a]` and `[b]` separately to the shared setup. Both input lists succeed and give the same observation after every step. No shorter pair does. To inspect a known state directly, use `sound.ambiguity? menu keys 1`.

The limit includes the differing input. A cutoff rules out ambiguous recordings through that length. A limit of zero yields a cutoff. An unreachable result proves uniqueness for successful paths of any length over the listed inputs. An invalid certificate leaves the question open.

Two different paths with the same recording must first diverge at a shared game state. The search visits reachable states in breadth-first order and compares the accepted inputs at each state. `findAmbiguity_spec` proves the result guarantees. `capture_injective` lets a proof recover equality of input lists from a shared recording after an exhaustive check. If every enabled input at each reachable state appears in the list, `System.run_covered` supplies the membership proof and `capture_injective_of_coverage` applies to all successful paths.

### Diagnose a recording that fails to replay

Use `System.diagnoseSignals` to separate a missing event sequence from a final state that the recording cannot reach. The returned path counts inputs. The reported count measures signals.

```lean
import Gamelib.Verification.SignalRoute
open Gamelib

def tour : System Nat String String where
  initial := 0
  step s key := match s, key with
    | 0, "enter" => some ⟨1, ["bell", "welcome"]⟩
    | 1, "leave" => some ⟨2, []⟩
    | _, _ => none

def check (events : List String) (limit target : Nat) :=
  tour.diagnoseSignals events ["enter","leave"] limit (· == target)

#guard check ["bell","welcome"] 2 2 == .matched ["enter","leave"]
#guard check ["bell","welcome"] 1 2 == .cutoff 2 ["enter"]
#guard check ["bell","welcome"] 2 0 == .wrongState ["enter"]
#guard check ["bell","welcome","music"] 2 2 == .blocked 2 ["enter"]
#guard check ["bell"] 2 1 == .blocked 0 []
```

Each input emits its entire batch. In the last check, the player cannot stop after the bell because the same input also emits the welcome.

| Result | Guarantee for the supplied inputs |
|---|---|
| `.matched path` | A shortest replay emits exactly the recording and ends in the requested state. |
| `.blocked n path` | The path emits the first `n` signals. No path emits a longer prefix without extra or different signals. |
| `.wrongState path` | A shortest replay emits the full recording. Every replay that emits it misses the state condition. |
| `.cutoff n path` | The path emits a longest prefix through the input limit. No full match meets the state condition within that limit. |
| `.invalidCertificate` | The checks did not establish a result. |

Use `System.signalPrefix` to ignore the final state. It returns a shortest input sequence among the longest reproducible prefixes. `.exact` covers all input lengths. `.throughLimit` covers lengths up to the limit. `signalPrefix_spec` and `diagnoseSignals_spec` prove the bounds. `blocked_signals` and `wrongState_signals` give the corresponding replay guarantees.

### Summarize a long replay

Each room grants two rewards. Sum the rewards as the player collects them and carry the room number and total into the next chunk.

```lean
import Gamelib.Simulation.Dynamics
open Gamelib

def rooms : Gamelib.System Nat Nat Nat :=
  ⟨0,fun next room =>
    if room == next then some ⟨next+1,[10,room]⟩ else none⟩

def firstChunk := rooms.foldSignals (· + ·) rooms.initial 0 [0,1]
#guard firstChunk == some (2,21)
#guard firstChunk.bind (fun (s,total) => rooms.foldSignals (· + ·) s total [2]) ==
  some (3,33)
#guard rooms.foldSignals (· + ·) rooms.initial 0 [0,1,2] == some (3,33)
#guard rooms.foldSignals (· + ·) rooms.initial 0 [0,1,3] == none
```

Use `System.endpoint` for the final state, `foldSignals` for a running summary, and `replay` for the complete event list from the initial state. All three return `none` on a rejected input. An empty chunk leaves the state and accumulator unchanged.

`foldSignals_eq` proves that the summary equals a left fold over the ordered events of `runFrom`. The update function can depend on event order. `foldSignals_append` proves that splitting a log at any input boundary gives the same result. Compiled replay uses a tail-recursive loop. The summary keeps only the current state, accumulator and current step's events in addition to the input list. An accumulator that stores every event still grows with the recording.

### Keep the total before a failed input

A reward grant may add at most 10 coins. After two valid grants the player has earned 12 coins. The third grant would add 11 more. Keep the total at 12 and inspect the proposed grant in the failure report.

```lean
import Gamelib.Logic.Contract
open Gamelib

def grants : Gamelib.System Nat Nat Nat :=
  ⟨0,fun balance n => some ⟨balance+n,[n]⟩⟩

def cap : Contract Nat Nat Nat := .increasesByAtMost "grant" id 10

#guard match grants.monitorFold [cap] (· + ·) 0 [5,7,11,2] with
  | .error (f,total) => f.index == 3 && f.before == 12 && total == 12 &&
      f.violations == ["grant"] && f.outcome.any (·.signals == [11])
  | _ => false

def first := grants.monitorFold [cap] (· + ·) 0 [5,7]
#guard match first with
  | .ok (state,total) =>
    match grants.monitorFoldFrom [cap] (· + ·) 3 state total [11,2] with
    | .error (f,earned) => f.index == 3 && earned == 12
    | _ => false
  | _ => false
```

`monitorFold` returns the final state and summary on success. It stops at the first rejection or contract violation. The failure includes every violated label in rule order. The summary includes only earlier steps that passed all checks.

Start `monitorFoldFrom` with the next input index, current state and summary. The first input in a fresh recording has index 1. After a successful chunk, advance the index by the number of inputs in that chunk. `monitorFoldFrom_append` proves this agrees with checking the combined recording. `monitorFoldFrom_eq` proves agreement with `monitorFrom` on the failure or final result. `monitorFoldFrom_error` identifies the successful prefix and proves that its events account for the reported summary.

## 3. Prove that a goal remains reachable

Start a counter at 2. At each step, keep its value or subtract 1. To prove that a path leads to 0, use the counter itself as the [progress rank](../Gamelib/Verification/Progress.lean). The steps from 2 to 1 and from 1 to 0 each decrease the rank.

```lean
import Gamelib.Verification.Progress
open Gamelib

def countdown : Progress Nat where
  states := [0, 1, 2]
  next := fun n => [n, n - 1]
  goal := (· == 0)
  rank := id

#guard countdown.faults.isEmpty

theorem canFinish : countdown.SoftlockFree 2 :=
  countdown.safe (countdown.checked (by decide)) (by decide)

def stuck : Progress Nat := { countdown with next := fun n => [n] }
#guard stuck.faults == [1, 2]
```

`Progress.faults_iff` proves that the fault list is empty if and only if `Progress.valid` holds. Use `checked` to derive validity from an empty list. Pass that proof to `safe` along with a proof that the starting state belongs to `states`.

`canFinish` guarantees a finite path to 0 from every state reachable from 2. A player can still choose to stay at 2 forever.

In `stuck`, each state can only transition to itself. Starting at 2, you cannot reach 1. Both 1 and 2 appear in `faults` because the check covers every entry in `states`.

### Diagnose a failed progress check

1. Check that `states` includes every successor of each listed state.
2. For each state outside the goal, find a successor with a lower rank. A poor choice of rank can fail this check even when a path exists. Use [progressTo](../Gamelib/Verification/Allocation.lean) to compute ranks by following edges backward from the goal.

## Document model assumptions

If you model a successful chase as a single transition, state in the proof that you assume the player can complete the chase. To verify that the player can reach the exit, include movement speed and collision rules in the model.

## Compose design requirements

```lean
import Gamelib.Tactic
open Gamelib

def stock : Specification Nat :=
  .ofChecks "stock" [⟨"positive",fun n => 0 < n⟩] ["review opening quantity"]
def price : Specification Nat := .ofChecks "price" [⟨"cap",fun n => n ≤ 10⟩]
def offer : Specification (Nat × Nat) :=
  (stock.on Prod.fst).combine (price.on Prod.snd)

example : offer.Valid (1,10) := by
  simp only [offer,stock,price,game_simps]
  decide
```

Use `Specification.on` to read a subsystem from shared state. `combine` keeps the requirements and review notes of both components. A validity proof covers formal requirements only. `Specification.ofChecks_iff` connects executable checks to the proof through `Check.failures`. The default diagnostic labels for `objective` and `invariant` are now `reachable objective` and `state invariant`.

## Distinguish sampled histories from exhaustive checks

```lean
import Gamelib.Logic.Specification
open Gamelib

def allowed (limit spent : Nat) := decide (spent ≤ limit)
def checks : List (Check (Nat × Nat)) := [⟨"reserve",fun x => x.2 < x.1⟩]
#guard (Rulebook.audit allowed checks 1 [0,2]).passed
#guard (Rulebook.audit allowed checks 1 [0,1,2]).violations == [(1,["reserve"])]

example : ¬(Rulebook.ofChecks allowed checks).Valid 1 := by
  rw [← Rulebook.exhaustive_iff allowed checks 1 [0,1] [] (by
    intro n h
    simp [allowed] at h
    simp
    omega)]
  decide
```

The first sample omits the only failing history. Spending two units is impossible, so it contributes neither a violation nor a witness. An audit passes only if at least one sampled history is possible and every possible sampled history satisfies every check. To conclude `Rulebook.Valid`, supply evidence that the sample includes every possible history for this design.
