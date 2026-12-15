# Input and focus

[Module guide](Modules.md) · [Layout and scrolling](Layout.md) · [Verification guide](Verification.md) · [Modeling guide](Modeling.md) · [Interacting systems](Systems.md)

Run each example in its own file with `lake env lean Check.lean`.

[Bindings and replay](#bindings-and-replay) · [Live input and counterexamples](#live-input-and-counterexamples) · [Focus and dialogs](#focus-and-dialogs) · [Settings previews](#apply-or-discard-edits-across-tabs)

## Bindings and replay

### Turn analog readings into button presses

A stick rests at 10. Its left and right travel differ. Calibrate each direction separately, then use a higher threshold to start scrolling than to stop. Small oscillations around the press threshold keep the current direction active.

```lean
import Gamelib.Interaction.Analog
open Gamelib Gamelib.Analog

def stick : Axis where
  center := 10
  negative := {dead := 2, full := 12, peak := 20}
  positive := {dead := 3, full := 23, peak := 20}

#guard [7,8,10,13,14,33].map stick.read == [-2,0,0,0,1,20]

def buttons := Analog.system [.negative,.positive]
  (fun _ => {release := 2, press := 5})
  (fun raw => Direction.level (stick.read raw))

def scroll := buttons.pipe (Hold.system fun _ => {delay := 3, period := some ⟨2,by decide⟩})

#guard (scroll.replay [⟨0,some 18⟩,⟨3,some 16⟩,⟨5,some 16⟩,⟨6,some 15⟩]).any fun out =>
  out.state.1.held.isEmpty &&
    out.signals.map (fun e => (e.atTime,e.event)) ==
      [(3,.positive,.hold),(5,.positive,.again)]
```

`Curve.level` takes a nonnegative distance from neutral. Distances through `dead` give zero. The remaining travel scales linearly to `peak` at `full`, rounding positive fractions up. Values beyond full travel saturate. For a trigger, use one curve directly. For a signed axis, `Axis.read` combines two curves. Here the neutral range includes every raw value from 8 through 13. Each axis has its own dead zone.

`Gate.active` presses an idle button at or above `press` and releases a held button at or below `release`. Between them, it keeps the previous state. The example presses at 5, stays active at 3 and releases at 2. `opposite_exclusive` proves that the two directions of one signed reading cannot both be active.

Give `Analog.system` a list of buttons, a gate per button and a function that reads one button's level from a complete device sample. Repeated button IDs count once. Each `some sample` releases old buttons before pressing new ones, then sends a tick to process holds and repeats. `repeat_sample` proves that an identical sample produces only the tick. Use `none` on focus loss to clear the held buttons and send a cancellation. Backward timestamps reject the step.

### Read a stick with a circular dead zone

Give both axes the same units. Positive X points east and positive Y points north. Set `center` to the resting sample. It defaults to `(0,0)`.

```lean
import Gamelib.Interaction.Stick
open Gamelib Gamelib.Analog

def stick : Stick := {center := (10,-10),curve := {dead := 5,full := 15,peak := 10}}

#guard stick.read (13,-6) == 0
#guard stick.read (15,-9) == 1
#guard stick.read (16,-2) == stick.read (20,-10)
#guard stick.heading Heading.compass (16,-2) == some .northEast

def menu := Analog.system Heading.compass (fun _ => {release := 1,press := 3})
  (stick.level Heading.compass)

#guard (menu.replay [⟨0,some (16,-2)⟩]).any fun out => out.state.held == [.northEast]
```

The offset `(3,4)` lies exactly on the dead zone boundary. The offset `(5,1)` lies just outside it. `Curve.radial` takes the squared distance and rounds the output up, so the second sample registers even though its radius is less than six. Rounding can reach `peak` before `full`. At and beyond `full`, the output stays at `peak`.

Use `Heading.cardinal` for four directions or `Heading.compass` for eight. Supply a shorter list to restrict the choices. The closest heading wins, with ties going to the first entry. Inside the dead zone or when all listed headings point sideways or backward, `heading` returns `none`. Pass the same list to `Analog.system` and `Stick.level`. Gates apply to strength. Crossing a sector boundary can switch directions immediately.

### Keep a menu direction near a sector boundary

Use `Stick.system` to prevent small movements near a boundary from restarting a held button's repeat timer. The margin runs from 0 to 100. It measures the allowed percentage drop from the highest direction score. Each score is twice the squared length of the positive projection onto that direction.

```lean
import Gamelib.Interaction.Stick
open Gamelib Gamelib.Analog

def stick : Stick := {curve := {dead := 5,full := 15,peak := 10}}
def gate (_ : Heading) : Gate := {release := 1,press := 3}
def scroll := stick.system Heading.cardinal gate 19

#guard (scroll.replay [⟨0,some (10,0)⟩,⟨1,some (9,10)⟩,⟨2,some (8,10)⟩]).any
  fun out => out.signals.map (·.event) ==
    [.key ⟨.east,true⟩,.tick,.tick,.key ⟨.east,false⟩,.key ⟨.north,true⟩,.tick]
```

At `(9,10)`, east scores 162 and north scores 200. East trails by exactly 19%, so it stays held. At `(8,10)`, east scores 128 and the menu switches to north. Doubling both offsets preserves the ratio. The release and press thresholds still depend on distance.

A zero margin follows the ordinary list order even on ties. `Stick.next_zero` proves that the resulting buttons agree with `Analog.update` for any previous direction. A positive margin favors the held direction on ties. Even at 100, it must still point forward, remain enabled and exceed its release threshold. After release, the nearest direction must meet its own press threshold. Entering the dead zone or losing focus clears the preference.

### Fit a direction margin to recorded inputs

Record the raw coordinates and the button that should remain down after each reading. Give each reading a unique ID. In this sequence, the menu should keep scrolling east at `(9,10)` and switch to north at `(8,10)`.

```lean
import Gamelib.Interaction.StickTuning
open Gamelib Gamelib.Analog Heading

def stick : Stick := {curve := {dead := 5,full := 15,peak := 10}}
def gate (_ : Heading) : Gate := {release := 1,press := 3}
def path : List (Stick.Observation Nat) :=
  [⟨0,(10,0),some east⟩,⟨1,(9,10),some east⟩,⟨2,(8,10),some north⟩]

def rows := stick.limits cardinal gate none path
#guard (Stick.tune rows).any fun r => r.first == 19 && r.stop == some 36
#guard Stick.closest rows 40 == some 35

def early := stick.limits cardinal gate (some east) [⟨3,(9,10),some north⟩]
#guard (Stick.tune (rows ++ early)).isNone
#guard (Band.conflict (rows ++ early)).any fun (a,b) => a.output == 1 && b.output == 3
```

The stop is exclusive, so margins from 19 through 35 work. `Stick.closest` returns a `Fin 101` you can pass directly to `Stick.system`. The second recording starts with east held and requires a switch at the same point where the first recording keeps east. IDs 1 and 3 identify the incompatible transitions. An impossible transition, such as pressing east inside the dead zone, can conflict with itself.

Start a new recording with `none` after focus loss. Concatenate the resulting rows to fit one margin across recordings. `Stick.limits_iff` proves that a margin satisfies every row exactly when replaying the raw readings from the given initial button produces every requested button state. This check covers button states in order. Use `Stick.system` with timestamps to test the timing of holds and repeats.

### Distinguish a tap from a held button

A short press opens an item preview. Holding the button scrolls after three ticks and repeats every two ticks. The menu receives each gesture at its scheduled time, even when the next update arrives late.

```lean
import Gamelib.Interaction.Hold
open Gamelib

def buttons := Hold.system fun (_ : Unit) =>
  { delay := 3, period := some ⟨2,by decide⟩ }

def menu : System Nat (Timed Nat (Unit × Hold.Gesture)) (Nat × String) where
  initial := 0
  step index e := match e.event.2 with
    | .tap => some ⟨index,[(e.atTime,"preview")]⟩
    | .hold | .again => some ⟨index+1,[(e.atTime,"scroll")]⟩

def controls := buttons.pipe menu
def press (t : Nat) : Timed Nat (Hold.Input Unit) := ⟨t,.key ⟨(),true⟩⟩
def release (t : Nat) : Timed Nat (Hold.Input Unit) := ⟨t,.key ⟨(),false⟩⟩

#guard (controls.replay [press 1,release 3,press 4,⟨8,.tick⟩,release 11]).any fun out =>
  out.state.2 == 3 &&
  out.signals == [(3,"preview"),(7,"scroll"),(9,"scroll"),(11,"scroll")]
#guard (controls.replay [press 4,release 7]).any fun out => out.signals == [(7,"scroll")]
#guard (controls.replay [press 4,⟨10,.cancel⟩,release 11]).any fun out => out.signals.isEmpty
```

Supply a `Hold` per physical control. For multiple players, use a pair of player and button IDs as the key. The delay and optional repeat period must be positive. Omit the period for a single hold. Send `.key` with a `KeyChange` on press and release. Use `.tick` to process deadlines while keys remain down. Replaying a recording stops at its final timestamp.

- A release before the deadline emits a tap. At the deadline the hold wins. A release on a repeat tick includes that repeat.
- Repeated down messages preserve the original start. A release without a matching press has no effect on that button.
- Timestamps may coincide. Earlier inputs at the same time run first. A backward timestamp rejects the step.
- Each key change processes scheduled events first, in time order. Tied deadlines follow press order. A tap at that tick follows the scheduled events.
- Use `.cancel` on focus loss to clear all held keys and discard pending gestures. Earlier outputs remain in the recording. To deliver events through the cancellation time, send a tick first.

`Hold.mem_between` characterizes the deadlines in each update. `Hold.due_ordered` proves chronological order and `Hold.due_append` proves that splitting the interval between key changes preserves the entire output sequence. Cancellation deliberately discards any events since the last update.

`System.pipe` passes the first system's signals to the second system as inputs. If either system rejects a step, the combined step fails. `System.pipe_replay` proves equivalence with running both recordings in succession. Use `buttons.replay` separately to inspect the gestures when a menu rejects one.

### Isolate one key in a recording

A player holds jump from tick 0. Pressing dash at tick 3 delivers the scheduled jump hold. Cancellation at tick 6 clears both keys and discards any undelivered repeats. Dropping the dash press would also drop the update at tick 3.

```lean
import Gamelib.Interaction.Hold
open Gamelib

def buttons := Hold.system fun (_ : String) =>
  {delay := 3, period := some ⟨2,by decide⟩}
def raw : Timeline Nat (Hold.Input String) :=
  [⟨0,.key ⟨"jump",true⟩⟩,⟨3,.key ⟨"dash",true⟩⟩,⟨6,.cancel⟩]
def jump := raw.map (Hold.isolateInput "jump")

#guard jump == [⟨0,.key ⟨"jump",true⟩⟩,⟨3,.tick⟩,⟨6,.cancel⟩]
#guard (buttons.replay jump).any fun out =>
  out.state.held.isEmpty && out.signals == [⟨3,"jump",.hold⟩]
```

`Hold.isolateInput` replaces other keys' changes with ticks and retains cancellations. `Hold.isolate_run` proves that replay from the isolated state yields the original final clock, held entries for that key and all its signals in order. Both runs reject the same backward timestamps. The theorem applies to any initial state and input list.

### Fit hold delays and repeat periods

A menu should preview an item on a three-tick press and start scrolling on a four-tick press. Each `Hold.Trial` describes one press from rest through release. Count the first hold and each repeat, including events due at release. A tap counts as zero. Both count bounds are inclusive. Omit `maximum` to allow any count at or above `minimum`.

```lean
import Gamelib.Interaction.HoldTuning
open Gamelib

def initial (_ : String) : Hold := {delay := 2,period := some ⟨2,by decide⟩}
def quick : Hold.Trial String String :=
  {id := "preview",key := "down",duration := 3,minimum := 0,maximum := some 0}
def long : Hold.Trial String String :=
  {id := "scroll",key := "down",duration := 4,minimum := 1}

#guard (Hold.tune initial .delay [quick,long]).toOption.any fun config =>
  (config "down").delay == 4 && config "up" == initial "up"

def three : Hold.Trial String String :=
  {id := "three steps",key := "down",duration := 9,minimum := 3,maximum := some 3}

#guard (Hold.tune initial .period [three]).toOption.any fun config =>
  (config "down").period.map Subtype.val == some 3 &&
    Hold.observed config "down" 20 9 == some 3

#guard match Hold.tune initial .delay [quick,{long with duration := 3}] with
  | .ok _ => false
  | .error (key,a,b) => key == "down" && a.output == "preview" && b.output == "scroll"
```

Each call starts from `initial`. The delay example keeps the period fixed. The period example keeps the two-tick delay and schedules events at ticks 22, 25 and 28 for a press starting at 20. Tuning the period preserves disabled repeats. A request for multiple events on such a key fails.

`Hold.tune` chooses the closest valid setting for each key. On failure it returns the key and two incompatible constraints. A single impossible trial may appear twice. `Trial.limit` calculates each range directly from the deadlines without generating the events. `Hold.tune_spec` connects a successful fit to `Hold.system` replay at any start time. For overlapping presses or cancellation, replay the full timeline separately.

### Fit a shared delay and period together

Two menu buttons should behave alike. A press lasting three ticks should tap. At four ticks the first hold must fire. The first repeat must wait until tick seven. Starting from a delay and period of two ticks, changing either setting alone cannot meet all four requirements with one shared rule.

```lean
import Gamelib.Interaction.HoldTuning
open Gamelib

def trials : List (Hold.Trial String String) :=
  [⟨"tap","up",3,0,some 0⟩,⟨"hold","up",4,1,some 1⟩,
   ⟨"wait","down",6,1,some 1⟩,⟨"repeat","down",7,2,some 2⟩]

#guard Hold.tuneRepeating trials 2 2 == some (Hold.repeating 4 3)
#guard (Hold.schedule trials).periods.accepts 3
#guard ((Hold.schedule trials).delays 3).accepts 4
#guard Hold.tuneRepeating (trials ++ [⟨"late","down",7,1,some 1⟩]) 2 2 == none
```

`Hold.tuneRepeating` returns one repeating rule shared by every key in the list. It chooses the feasible period closest to the requested period, then the closest delay for that period. Use separate calls for groups that need different settings. Use `Hold.tune` to preserve disabled repeats.

### Constrain a repeating event by its deadlines

Use `Cadence.Schedule` for any sequence with a positive initial delay and a fixed positive period. Event zero occurs at the delay. Event `i` occurs at `delay + i * period`. Each bound specifies an ID, an event index and a tick. Here the first pulse must occur after tick 2 and by tick 4. The third must occur by tick 10.

```lean
import Gamelib.Time.Cadence
open Gamelib

def pulses : Cadence.Schedule String where
  after := [⟨"intro",0,2⟩]
  byTick := [⟨"start",0,4⟩,⟨"finish",2,10⟩]

#guard pulses.fit 4 5 == some (4,3)
#guard !pulses.periods.accepts 4
#guard (pulses.delays 3).accepts 3
```

`Schedule.periods_iff` proves that a period belongs to the computed range exactly when some delay satisfies every bound. `Schedule.delays_iff` gives the corresponding guarantee for a fixed period. The calculation pairs each lower bound, including the positive delay requirement, with each upper bound. It needs no search horizon.

If no pair of settings works, use `Band.conflict pulses.periodLimits` to identify incompatible ranges. Each row carries a lower and an upper bound ID. A missing lower ID denotes the positive delay requirement. The two rows can involve up to four bounds.

### Wait for a second tap

A single tap selects an item. A double tap opens it without first selecting it. Give the item button three ticks to receive a second tap. Let the back button respond immediately.

```lean
import Gamelib.Interaction.DoubleTap
open Gamelib

def controls := DoubleTap.system (fun (_ : String) => {delay := 5})
  (fun k => if k == "item" then some 3 else none)

def tap (t : Nat) (k : String) : Timeline Nat (Hold.Input String) :=
  [⟨t,.key ⟨k,true⟩⟩,⟨t,.key ⟨k,false⟩⟩]

def gestures (xs : Timeline Nat (Hold.Input String)) :=
  (controls.replay xs).map fun out =>
    out.signals.map fun e => (e.atTime,e.event)

#guard gestures (tap 1 "item" ++ tap 4 "item") == some [(4,"item",.double)]
#guard gestures (tap 1 "item" ++ tap 2 "back" ++ [⟨9,.tick⟩]) ==
  some [(2,"back",.single),(5,"item",.single)]
#guard gestures (tap 1 "item" ++ [⟨4,.cancel⟩]) == some []
```

`DoubleTap.system` takes the same raw input as `Hold.system`. The first argument sets each key's hold and repeat timing. The second sets the inclusive gap between **release** times for two short presses on the same key. Use `none` for immediate singles or `some 0` to pair only releases on the same tick. Holds and repeats pass through without consuming a pending tap.

After a first release at tick `t` with gap `n`, the single becomes due at `t + n + 1`. A second tap before that deadline consumes both taps and emits one double. A third starts a new pair. Send a tick through the final deadline to flush pending singles. Until then, the second component of the state lists pending deadlines and keys in first-release order.

A late update delivers singles at their original deadlines. Tied singles follow first-release order and precede other gestures due at the same time in that update. Cancellation clears pending singles and held keys, including events due since the last update. A backward timestamp rejects the step.

`DoubleTap.replay_count` proves the tap count for any accepted recording without cancellation. Count one per pending or emitted single and two per double to recover the number of taps recognized by `Hold.system`.

### Inspect pending taps for one key

The first dash release schedules a single at tick 4. A jump press at tick 4 delivers that single before cancellation at tick 5. Replace the jump press with a tick to preserve that update.

```lean
import Gamelib.Interaction.DoubleTap
open Gamelib

def buttons := DoubleTap.system (fun (_ : String) => {delay := 6}) (fun _ => some 3)
def raw : Timeline Nat (Hold.Input String) :=
  [⟨0,.key ⟨"dash",true⟩⟩,⟨0,.key ⟨"dash",false⟩⟩,
   ⟨4,.key ⟨"jump",true⟩⟩,⟨5,.cancel⟩]

#guard (buttons.replay (raw.take 2)).any fun out =>
  out.state.2 == [⟨4,"dash"⟩] && out.signals.isEmpty
#guard (buttons.replay (raw.map (Hold.isolateInput "dash"))).any fun out =>
  out.state.2.isEmpty && out.signals == [⟨4,"dash",.single⟩]
```

`DoubleTap.isolate_replay` proves that replacing other keys' changes with ticks preserves the selected key's gesture order, timestamps, held entries and pending deadlines. Both replays reject the same backward timestamps. `DoubleTap.isolate_run` extends the result to any starting state projected with `DoubleTap.isolateState`. Both results keep the full clock, including every cancellation.

### Remove intermediate ticks from a replay

A pending single is due at tick 4. The update at tick 4 delivers it before cancellation at tick 5. The earlier update at tick 1 can be removed.

```lean
import Gamelib.Interaction.DoubleTap
open Gamelib

def controls := DoubleTap.system (fun (_ : String) => {delay := 6}) (fun _ => some 3)
def raw : Timeline Nat (Hold.Input String) :=
  [⟨0,.key ⟨"dash",true⟩⟩,⟨0,.key ⟨"dash",false⟩⟩,
   ⟨1,.tick⟩,⟨4,.tick⟩,⟨5,.cancel⟩]

#guard DoubleTap.compact raw == raw.take 2 ++ raw.drop 3
#guard (controls.replay (DoubleTap.compact raw)).any fun out =>
  out.signals == [⟨4,"dash",.single⟩]

example : controls.replay (DoubleTap.compact raw) = controls.replay raw :=
  DoubleTap.replay_compact _ _ _
```

`DoubleTap.compact` drops a tick when its timestamp falls between the current clock and the next update, including either endpoint, and that update does not cancel input. It keeps the final tick and the last tick before each cancellation. For replay from a saved state `s`, use `compactFrom s.1.now`.

`replay_compact` and `compactFrom_eq` prove equality of the entire replay result, including rejection of backward timestamps. A signal can reach the caller on a later update with its original timestamp. Keep the original recording when testing delivery on a particular frame.

### Fit a double-tap gap and a single-tap deadline

A dash should trigger on two releases three ticks apart. Releases five ticks apart should stay separate. Players should wait at most four ticks for a single. These requirements leave one choice for dash.

```lean
import Gamelib.Interaction.DoubleTapTuning
open Gamelib

def trials : List (DoubleTap.Trial String String) :=
  [⟨"fast","dash",.pair 3⟩,⟨"slow","dash",.separate 5⟩,
   ⟨"response","dash",.singleWithin 4⟩,⟨"instant","menu",.singleAt 0⟩]

def current (_ : String) := some 6

#guard match DoubleTap.tune current trials with
  | .ok gap => gap "dash" == some 3 && gap "menu" == none && gap "jump" == some 6
  | .error _ => false

#guard match DoubleTap.tune current (⟨"faster","dash",.singleWithin 3⟩ :: trials) with
  | .error (a,b) => [a.id,b.id].contains "fast" && [a.id,b.id].contains "faster"
  | .ok _ => false
```

`DoubleTap.tune` minimizes the change in single-tap latency independently for each key. Latency is zero for `none` and `n + 1` ticks for `some n`. Use `singleWithin t` for a maximum delay and `singleAt t` for an exact delay from release. Pairing releases three ticks apart requires at least four ticks of latency. A three-tick deadline conflicts with that pair even if every other trial is removed.

`tune_spec` proves optimality or identifies two incompatible trials for the same key. `replay_pair` and `replay_single` prove the event times for isolated zero-duration taps starting at tick zero.

### Choose which taps form a double

Four taps arrive on the same key at ticks 0, 3, 5 and 5. The first should stay single, the middle two should pair, and the last should start a new single. The gap must be less than three ticks and at least two ticks.

```lean
import Gamelib.Interaction.DoubleTapTuning
open Gamelib Gamelib.DoubleTap

def groups : List (Group String) :=
  [{id := "first", delay := 0},
   {id := "middle", delay := 3, second := some 2},
   {id := "last", delay := 0}]

def trials := Group.trialsFor "dash" groups

#guard trials == [⟨"first","dash",.separate 3⟩,⟨"middle","dash",.pair 2⟩]
#guard match tune (fun _ => some 6) trials with
  | .error _ => false
  | .ok gap =>
    let wait := latency (gap "dash")
    let raw := Group.inputs "dash" wait 0 groups
    let expected := Group.forecast "dash" wait 0 groups
    let controls := DoubleTap.system (fun _ => {delay := 5}) gap
    gap "dash" == some 2 && (controls.replay raw).any fun result =>
      result.state == expected.state && result.signals == expected.signals &&
      expected.signals.map (fun e => (e.atTime,e.event.2)) ==
        [(3,.single),(5,.double),(8,.single)]
```

Each `delay` measures ticks from the previous group's last release, starting at the recording's initial tick. Set `second := some d` for a double with releases `d` ticks apart. After a double, the very next tap can start a group on that same tick. The final single imposes no constraint on the gap.

Combine recordings by appending their trial lists. Give each group a distinct ID so a conflict points to the two groups involved.

`Group.forecast` computes the signal times and final state for the requested grouping. A single fires at its release time plus the latency. A double fires on the second release. The final tick clears pending singles. An incompatible gap can produce a different grouping, so use the fitted gap when forecasting.

`Group.forecast_iff` proves that the controller matches the forecast exactly when the trials hold. `Group.tune_forecast` gives this guarantee for any successful fit that includes the trials. The proofs cover any number of zero-duration taps on one key starting from an idle controller.

### Check press durations against a tap sequence

A single tap ends at tick 3. The next press starts at tick 5 and ends at tick 8. The first single comes due at tick 7, while the key is down. The next update delivers that single with timestamp 7. The releases at ticks 8 and 10 form a double.

```lean
import Gamelib.Interaction.DoubleTapTuning
open Gamelib Gamelib.DoubleTap

def groups : List (Group String) :=
  [{id := "first", delay := 3}, {id := "pair", delay := 5, second := some 2}]
def lengths (id : String) : Group.Durations :=
  if id == "first" then {first := 3} else {first := 3, second := 2}
def hold (_ : String) : Hold := {delay := 4}
def gap (_ : String) := some 3

#guard match Group.recording hold gap "dash" lengths groups 0 with
  | .error _ => false
  | .ok raw =>
    ((DoubleTap.system hold gap).replay raw).any fun out =>
      out.signals.map (fun e => (e.atTime,e.event.2)) == [(7,.single),(10,.double)]

#guard match Group.recording hold gap "dash" (fun _ => ⟨1,3⟩) groups 0 with
  | .error (stroke,.overlap) => stroke.id == "pair" && stroke.second
  | _ => false
```

`Group.recording` keeps the release times fixed and moves each press earlier by its duration. Each press must start at or after the previous release, or at or after the initial tick for the first press. A press may begin on the same tick as the preceding release. If a duration exceeds the available interval, the first error is `.overlap`. Otherwise a duration at least as long as the hold delay gives `.hold`. Use `Hold.system` or `DoubleTap.system` directly for recordings that intentionally contain holds.

`Group.Stroke.record_spec` identifies the first invalid press. A successful recording checks the press durations only. `Group.recording_eq` proves that the resulting single-key replay preserves all signals and the final state of the zero-duration version. `Group.recording_iff` proves that this replay matches the forecast exactly when the release trials hold.

### Replay overlapping keys

Two buttons can be down at once. Here the player presses both at tick zero, releases jump at tick 2 and releases dash at tick 4. Both singles fall due at tick 6. Jump fires first because its release entered the pending list first.

```lean
import Gamelib.Interaction.DoubleTapTracks
open Gamelib Gamelib.DoubleTap

def hold (_ : String) : Hold := {delay := 5}
def gap (key : String) := if key == "jump" then some 3 else some 1

def tracks : List (KeyTrack String Nat) :=
  [{key := "dash", groups := [{id := 0, delay := 4}], durations := fun _ => ⟨4,0⟩},
   {key := "jump", groups := [{id := 1, delay := 2}], durations := fun _ => ⟨2,0⟩}]

#guard match KeyTrack.audit hold gap tracks with
  | .ok none => true
  | _ => false

def jump : Output String := ⟨6,"jump",.single⟩
def dash : Output String := ⟨6,"dash",.single⟩

#guard match KeyTrack.compare hold gap tracks [dash,jump] with
  | .ok (some d) => d.index == 0 && d.expected == some dash && d.actual == some jump
  | _ => false
```

Use one track per key. The optional `start` offsets the entire track. Durations default to zero. `KeyTrack.combine` rejects a duplicate key or an invalid press in declaration order. It sorts raw inputs by tick, retaining each track's final tick. Simultaneous inputs keep track order and their order within the track. `KeyTrack.play` runs this sequence through one controller.

Pass `KeyTrack.trials tracks` to `DoubleTap.tune` to fit all keys. Use `audit` to compare each key's timestamps and gestures to its forecast. It reports the first failing track in declaration order and the first difference within that key. Use `compare` to require a specific order across keys. Both return `.ok none` on a match. `TraceDiff.find_spec` proves that all events before the zero-based difference index match. A missing expected or actual event means that side ended first.

### Fit and verify overlapping keys

Use `KeyTrack.fit` to choose gaps that reproduce each key’s forecast in a combined replay. The dash releases below are three ticks apart, so pairing them requires a single-tap latency of at least four ticks. Jump must respond immediately.

```lean
import Gamelib.Interaction.DoubleTapTracks
open Gamelib Gamelib.DoubleTap

def tracks : List (KeyTrack String String) :=
  [{key := "dash", groups := [{id := "double", delay := 1, second := some 3}]},
   {key := "jump", groups := [{id := "jump", delay := 2}]}]

def hold (_ : String) : Hold := {delay := 5}
def old (_ : String) := some 1

#guard match KeyTrack.fit hold old tracks [⟨"instant","jump",.singleAt 0⟩] with
  | .ok next => next "dash" == some 3 && next "jump" == none
  | .error _ => false

#guard match KeyTrack.fit hold old tracks [⟨"fast","dash",.singleWithin 3⟩] with
  | .error (.conflict a b) => [a.id,b.id].contains "double" && [a.id,b.id].contains "fast"
  | _ => false
```

Pass `[]` when there are no extra requirements. `fit` checks timing conflicts first, then recording errors such as duplicate keys and overlapping presses on the same key. A `.conflict` identifies two requirements that no setting can satisfy. A `.recording` error identifies the duplicate key or rejected stroke.

`KeyTrack.fit_exists_iff` gives the two conditions for success. The tracks must form a valid recording with distinct keys, and some assignment of gaps must meet every timing requirement. `KeyTrack.fit_iff` proves that the chosen gaps minimize the latency change for each key and reproduce the forecasts in the combined replay.

`KeyTrack.play_track` proves that each track meeting its own timing requirements produces its predicted events, even if another track misses its target. A track that finishes early has no more gestures pending. Later ticks can advance its clock without adding events. The proof covers any number of tracks.

Compiled `fit` checks the strokes directly and skips sorting and replay. Lean proves that this returns the same result as the full check and that `fit` cannot return `.mismatch`. Use `KeyTrack.audit` to diagnose a manually chosen gap and `KeyTrack.compare` to check the order of different keys' events at the same tick.

### Buffer an action until it becomes available

A player presses jump two ticks before landing. The action can wait for two ticks. At the landing tick the game accepts it, starts the next jump and emits the execution time.

```lean
import Gamelib.Interaction.Buffer
open Gamelib

def movement : System Nat (Timed Nat String) Nat where
  initial := 10
  step landing input :=
    if input.event == "jump" && landing ≤ input.atTime then
      some ⟨input.atTime + 5,[input.atTime]⟩
    else none

def controls := InputBuffer.system movement (fun _ => 2) 1

#guard (controls.replay [⟨8,.submit "jump"⟩,⟨10,.tick⟩]).any fun out =>
  out.state.game == 15 && out.state.pending.isEmpty &&
    out.signals.map (·.outcome) == [.executed [10]]
#guard (controls.replay [⟨8,.submit "jump"⟩,⟨11,.tick⟩]).any fun out =>
  out.state.game == 10 && out.signals.map (·.outcome) == [.expired]
```

The game receives the time of each attempt. Returning `none` leaves the action blocked. Supply an inclusive lifetime per action and a maximum number of waiting requests. Each `.submit` or `.tick` does three things in order.

1. Report requests past their deadlines as `.expired`. The deadline is the submission time plus the action's lifetime.
2. Try requests in arrival order, including the new submission. Execute the first one the game accepts. Older blocked requests stay in the queue.
3. Keep the oldest remaining requests up to capacity. Report the excess as `.overflow`. Capacity zero still allows immediate execution.

Each input allows at most one execution. Equal timestamps follow input order. A backward timestamp rejects the step. Send ticks when the game should retry blocked actions. Skipping directly from tick 8 to tick 11 in the example misses the opportunity at tick 10. Use `.cancel` on a context change to report all pending requests as `.cancelled` without attempting them.

Each report contains the original timed request, the decision time and the outcome. `InputBuffer.select_spec` proves that all requests skipped before the chosen action were blocked. `dispatch_timing` checks the capacity and deadlines. `replay_correct` accounts for all request occurrences, including duplicates, across reports and the final queue. It also proves that replaying `out.signals.filterMap InputBuffer.Report.action?` reproduces the game state and the events in `out.signals.flatMap InputBuffer.Report.signals`.

### Tune a buffer without changing a replay

A jump request waits from tick 0 through tick 2. At tick 4 the game reports that the request expired. The recording establishes a minimum lifetime of 2 and an exclusive upper bound of 4. A second request overflowed at tick 1, so capacity must stay at one.

```lean
import Gamelib.Interaction.BufferTuning
open Gamelib

def movement : System Unit (Timed Nat String) Unit where
  initial := ()
  step _ input := if input.atTime ≥ 4 then some ⟨(),[]⟩ else none

def sample : Timeline Nat (InputBuffer.Input String) :=
  [⟨0,.submit "jump"⟩,⟨1,.submit "dash"⟩,⟨2,.tick⟩,⟨4,.tick⟩]

#guard (InputBuffer.profile movement (fun _ => 2) 1 sample).any fun b =>
  let jump := b.forAction "jump"
  let dash := b.forAction "dash"
  jump.first == 2 && jump.stop == some 4 && jump.closest? 8 == some 3 &&
  dash.first == 0 && dash.stop.isNone &&
  b.capacity.first == 1 && b.capacity.stop == some 2 &&
  b.accepts (fun a => if a == "jump" then 3 else 0) 1

def baseline := InputBuffer.profile movement (fun _ => 2) 1 sample
def dashWait := InputBuffer.profile movement (fun _ => 2) 1
  [⟨0,.submit "dash"⟩,⟨2,.tick⟩]
def lateJump := InputBuffer.profile movement (fun _ => 4) 1 sample

#guard baseline.any fun b => dashWait.any fun d =>
  let target := fun a => if a == "jump" then 8 else 0
  match InputBuffer.Bounds.tune [("base",b),("dash",d)] target 4 with
  | .ok (times,size) => times "jump" == 3 && times "dash" == 2 && size == 1
  | _ => false

#guard baseline.any fun b => lateJump.any fun j =>
  match InputBuffer.Bounds.tune [("base",b),("late",j)] (fun _ => 2) 1 with
  | .error (.lifetime "jump",a,c) =>
    a.output == "late" && a.first == 4 && c.output == "base" && c.stop == some 4
  | _ => false
```

`profile` processes the reference inputs once. It returns `none` for a backward timestamp. For valid recordings, `Bounds.accepts` checks a candidate lifetime function and capacity together. Use `forAction` to inspect one action. An action that never appeared has the full range. A cancellation clears pending requests without testing their age.

`profile_spec` characterizes equality of the entire `recordFrom` trace. It includes the queue, game state and reports after every input. Two settings can reach the same final game state while producing different intermediate queues. `profile_replay` proves that accepted settings also preserve the final replay result. These guarantees apply to the supplied recording.

Use `Bounds.combine` to intersect profiles for several recordings. For each range, `first` is inclusive and `stop` is exclusive. Check a proposed configuration with `accepts` because profiles from different settings can conflict. If any configuration works, `Bounds.minimum` proves that the smallest capacity and all smallest lifetimes work together.

### Resolve conflicts between buffer recordings

Pass labeled profiles to `InputBuffer.Bounds.tune` with the current lifetime function and capacity. In the [buffer example](#tune-a-buffer-without-changing-a-replay), the base recording permits a jump lifetime of 2 or 3 ticks. The dash recording requires at least 2 ticks for a dash. Starting at 8 and 0 respectively gives 3 and 2. Capacity drops from 4 to 1 to preserve the overflow.

The late jump recording requires at least 4 ticks, while the base recording requires fewer than 4. The error contains the affected setting and both incompatible ranges. Read each range's `output` for the recording label. Use distinct labels to tell the sources apart. A capacity conflict returns `.capacity` in place of `.lifetime action`.

`Bounds.tune_spec` proves that a successful result satisfies every supplied profile and minimizes the absolute change to each setting independently. Unconstrained actions keep their current lifetimes. A conflict rules out every configuration. For other independent natural-number settings, `Band.fit` takes a list of key and range pairs and a function giving the current value for each key.

### Rebind controls across contexts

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

### Reduce the number of physical controls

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

### Replay the same actions after rebinding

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

### Minimize effort across a replay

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

### Find actions blocked by input restrictions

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

## Live input and counterexamples

### Choose controls during live play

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

### Explain why live controls fail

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

### Find an action lost after rebinding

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

### Find a button that stops working

This menu has a purchase button and a lock button. Locking the store leaves the purchase button active, but the game rejects the purchase. The probe requires a 24 by 24 area that sends the purchase action, keeps the store unlocked and emits a receipt.

```lean
import Gamelib.Interaction.Access
open Gamelib

def menu : Panel Nat Bool Unit String := ⟨⟨0,0,60,30⟩,[
  {id := 0, frame := ⟨0,0,30,30⟩, handle := fun _ _ => some "buy"},
  {id := 1, frame := ⟨30,0,30,30⟩, handle := fun _ _ => some "lock"}]⟩

def store : Gamelib.System Bool String String := ⟨false,fun locked action =>
  match action with
  | "lock" => some ⟨true,[]⟩
  | "buy" => if locked then none else some ⟨false,["receipt"]⟩
  | _ => none⟩

def buy : ActionProbe Nat Unit String Bool String :=
  ⟨0,(),"buy",(24,24),fun out => !out.state && out.signals == ["receipt"]⟩

def lock : Input Unit Unit Point2 := ⟨(),(),(45,15)⟩
#guard menu.checkAction store false buy matches .ok (_,⟨false,["receipt"]⟩)
#guard menu.findActionIssue store (fun _ => [buy]) [lock] 1 matches .found [_]
#guard menu.firstActionIssue store true (fun _ => [buy])
  matches some (_, .rejected ⟨0,0,24,24⟩)
```

`checkAction` first searches for an [action area](Modeling.md#find-a-region-that-triggers-one-action). It evaluates the game step once because every point sends the same action. `checkAction_spec` proves that every point in the returned area produces the reported result through the panel controller.

| Result | Meaning |
| --- | --- |
| `.ok (area, out)` | The game accepts the action and the change passes the probe. |
| `.error .noArea` | No qualifying area exists. Check panel validity, target availability, size and routing. |
| `.error (.rejected area)` | The widget sends the action and the game rejects it. |
| `.error (.unexpected area out)` | The game accepts the action but the state or events fail the probe. |

`firstActionIssue` checks the probes for the current state in list order. An empty list imposes no requirements. Use a state-dependent list when a button should work only on certain screens. Omitting the `accepts` field in a structure literal allows any successful game step.

`findActionIssue` searches accepted pointer inputs through the panel binding. Its shortest path ends at the failing state, before the probe. The initial state can fail with an empty path. The supplied inputs restrict navigation. The probe can test points outside that list. `Input` supports decidable equality when its fields do.

`findActionIssue_sound` proves shortestness for `.found`. A `.cutoff` rules out failures through the inclusive input limit. An `.unreachable` result rules them out at every depth for those inputs. An `.invalidCertificate` gives no guarantee.

### Search every pointer position

A sampled click list can miss a one-pixel target. Here the overlay handles every click at first. After it closes, only the bottom-right pixel opens a tray. The tray then requires a close action that the panel never sends.

```lean
import Gamelib.Interaction.Pointer
open Gamelib

def panel : Panel Nat Nat Unit String := ⟨⟨10,20,4,2⟩,[
  {id := 0, frame := ⟨10,20,4,2⟩, handle := fun _ pt =>
    if pt == (13,21) then some "open" else none},
  {id := 1, frame := ⟨10,20,4,2⟩, visible := (· == 0),
    handle := fun _ _ => some "dismiss"}]⟩

def game : Gamelib.System Nat String Unit := ⟨0,fun s action =>
  match s, action with
  | 0, "dismiss" => some ⟨1,[]⟩
  | 1, "open" => some ⟨2,[]⟩
  | _, _ => none⟩

def probes (s : Nat) : List (ActionProbe Nat Unit String Nat Unit) :=
  if s == 2 then [{widget := 0, control := (), expected := "close", size := (1,1)}]
  else []

#guard panel.findActionIssue game probes [⟨(),(),(12,21)⟩] 2 matches .unreachable
#guard (panel.pointerInputs [()]).map Input.value == [(10,20),(13,21)]
#guard panel.findPointerIssue game [()] probes 2 matches
  .found [⟨(),(),(10,20)⟩,⟨(),(),(13,21)⟩]
```

`pointerInputs` visits controls in list order, then rows from top to bottom and columns from left to right. It keeps the first input for each distinct combination of widget coverage and handler results. Hidden and disabled widgets participate because they can become active in a later state. An unbound widget still intercepts input. Two different controls can share a representative when every widget handles them identically.

`pointerInputs_replay` proves that every trace using the supplied controls inside the viewport has an equally long representative trace with the same result from every starting state. This covers rejection, final state and emitted events. Use the representatives with the panel binding. A separate input system that reads raw coordinates can distinguish them.

`findPointerIssue_sound` proves the [same search guarantees](#find-a-button-that-stops-working) for all integer positions in the viewport. The scan checks each widget at each coordinate for each control before searching states. It requires hashable actions and can retain every input when every coordinate has a distinct response. For a fixed list of recorded inputs, use `findActionIssue`.

### Sample rectangular controls at their edges

Use `RegionPanel` for buttons whose actions depend on rectangular regions. This panel sends a different action at the bottom-right pixel. A temporary overlay covers both actions.

```lean
import Gamelib.Interaction.Pointer
open Gamelib

def screen : Rect := ⟨0,0,1920,1080⟩
def layout : RegionPanel Nat Bool Unit String := ⟨screen,[
  {id := 0, frame := screen, fallback := fun _ => some "move",
    regions := [(⟨1919,1079,1,1⟩,fun _ => some "inspect")]},
  {id := 1, frame := screen, visible := id,
    fallback := fun _ => some "dismiss"}]⟩

def clicks := layout.pointerInputs [()]
#guard clicks.map Input.value == [(0,0),(1919,1079)]
#guard clicks.map (layout.panel.binding.resolve true) == [some "dismiss",some "dismiss"]
#guard layout.actionArea false 0 () "inspect" (1,1) == some ⟨1919,1079,1,1⟩
#guard (layout.actionArea false 0 () "inspect" (2,1)).isNone
#guard (layout.actionArea true 0 () "inspect" (1,1)).isNone
#guard clicks.map (layout.panel.binding.resolve false) == [some "move",some "inspect"]
```

Each `RegionWidget` uses absolute viewport coordinates. The first region containing the point handles the control. Returning `none` there blocks later regions and the fallback. The fallback applies only outside all listed regions and defaults to `none`. The widget frame clips every region. Later visible widgets still cover earlier ones. Use `layout.panel` for ordinary panel operations.

`Rect.samplePoints` takes the viewport origin and the horizontal and vertical boundaries of all frames and regions. It samples each in-bounds intersection once. `samplePoints_cover` proves that every viewport point belongs to exactly the same rectangles as some sample. `RegionPanel.pointerInputs` then merges equivalent responses. For N rectangles it checks at most (2N + 1)² points per control, independent of resolution.

Use `layout.findPointerIssue game controls probes limit` for a shortest replay. `RegionPanel.pointerInputs_complete` and `RegionPanel.findPointerIssue_sound` cover all integer viewport positions, including positions under changing overlays. The search uses `RegionPanel.actionWorks` to check the game step and target area at each state. Use the [full scan](#search-every-pointer-position) for arbitrary coordinate-dependent handlers.

`RegionPanel.actionArea` tests one point per cell and keeps the failing points. It tries rectangle origins at the cell corners and rejects any candidate containing a failing point. A target can span several regions if the same widget sends the expected action throughout. With M sample points, the search evaluates at most M point tests and can make up to M² containment checks.

`RegionPanel.actionArea_spec` proves that the result meets the same requirements as [`Panel.actionArea`](Modeling.md#find-a-region-that-triggers-one-action). A missing result rules out every qualifying rectangle. The underlying `Rect.findRegionPatch` requires a test that depends only on membership in the supplied rectangles. `Rect.findRegionPatch_spec` takes a proof of this condition, which the region panel supplies automatically.

### Measure the largest usable button

A 96 by 48 button passes a frame-size check. A disabled overlay across its center leaves two strips, each 36 pixels wide. The largest square that still sends the action measures 36 by 36. A two-to-one target fits at 36 by 18.

```lean
import Gamelib.Interaction.Pointer
open Gamelib

def layout : RegionPanel Nat Bool Unit String := ⟨⟨0,0,96,48⟩,[
  {id := 0, frame := ⟨0,0,96,48⟩, fallback := fun _ => some "confirm"},
  {id := 1, frame := ⟨36,0,24,48⟩, visible := id, enabled := fun _ => false}]⟩

#guard (layout.actionArea true 0 () "confirm" (40,40)).isNone
#guard layout.largestActionArea true 0 () "confirm" (1,1) == some (36,⟨0,0,36,36⟩)
#guard layout.largestActionArea true 0 () "confirm" (2,1) == some (18,⟨0,0,36,18⟩)
#guard layout.largestActionArea false 0 () "confirm" (2,1) == some (48,⟨0,0,96,48⟩)
```

`largestActionArea` returns the greatest positive integer scale and a rectangle at that scale. The base dimensions set the step size. Use `(2,1)` to allow every integer two-to-one size. With `(4,2)`, widths must be multiples of four. Zero dimensions, an invalid panel, an inactive or missing widget, or no usable area at the base size yield `none`.

Both `Panel.largestActionArea_spec` and `RegionPanel.largestActionArea_spec` prove that every point in the returned rectangle sends the requested action through the named widget and that no larger multiple works anywhere in its frame. This measures input dispatch. Use [action probes](#find-a-button-that-stops-working) to check the resulting game step.

For point tests outside the UI, use `Rect.largestPatch` or `Rect.largestRegionPatch`. The latter assumes the test depends only on region membership and reuses the sampled results across scales. Both use `Threshold.greatest?` to search a downward-closed condition. A passing rectangle contains a rectangle at every smaller positive scale.

### Keep a button usable at the same position

A notification covers 32 pixels on the left of a 96 by 48 button. In the next state it moves to the right edge. Each state leaves room for a 48 by 48 square, but the shared strip is only 32 pixels wide.

```lean
import Gamelib.Interaction.Pointer
open Gamelib

def view : Rect := ⟨0,0,96,48⟩
def layout : RegionPanel Nat Bool Unit String := ⟨view,[
  {id := 0, frame := view, fallback := fun _ => some "confirm"},
  {id := 1, frame := ⟨0,0,32,48⟩, visible := (· == false)},
  {id := 2, frame := ⟨64,0,32,48⟩, visible := id}]⟩
def before : PointerTarget Nat Bool Unit String := ⟨layout,false,0,(),"confirm"⟩
def after := {before with state := true}

#guard [false,true].all fun s => (layout.actionArea s 0 () "confirm" (48,48)).isSome
#guard (before.sharedArea [after] view (48,48)).isNone
#guard before.sharedArea [after] view (32,48) == some ⟨32,0,32,48⟩
#guard before.largestSharedArea [after] view (1,1) == some (32,⟨32,0,32,32⟩)
```

Supply one required target and a list of additional targets. Each target can specify a different layout, state, widget, control and action. Use the same coordinate system for every layout. The search rectangle limits where the common area can lie. Pass a smaller rectangle to exclude a screen inset.

The search samples boundaries from every viewport, widget and input region. `sharedArea_spec` proves that every pixel reaches the named widget and sends the expected action for each target, or that no rectangle of the requested size works. Invalid panels fail the check. `largestSharedArea_spec` proves maximality among positive integer multiples of the base size. Both checks cover only the supplied targets. Use [action probes](#find-a-button-that-stops-working) to check what the game does with the action.

### Measure a button across reachable screens

Each press opens another tray over a 96 by 48 button. The first tray covers the left 32 pixels and the second covers the right 32. A third tray would cover the entire button, but the game caps the number of trays at two.

```lean
import Gamelib.Interaction.Pointer
open Gamelib

def view : Rect := ⟨0,0,96,48⟩
def layout : RegionPanel Nat Nat Unit String := ⟨view,[
  {id := 0, frame := view, fallback := fun _ => some "open"},
  {id := 1, frame := ⟨0,0,32,48⟩, visible := (· ≥ 1)},
  {id := 2, frame := ⟨64,0,32,48⟩, visible := (· ≥ 2)},
  {id := 3, frame := view, visible := (· ≥ 3)}]⟩
def menu : Gamelib.System Nat String Unit :=
  ⟨0,fun s a => if a == "open" then some ⟨min 2 (s+1),[]⟩ else none⟩
def square := layout.largestReachableArea menu [()] 0 () "open" (1,1)

#guard square 1 == .throughLimit (some (48,⟨32,0,48,48⟩))
#guard square 2 == .exact (some (32,⟨32,0,32,32⟩))
#guard layout.largestReachableArea menu [()] 0 () "open" (40,40) 2 == .exact none
```

At depth one, a 48-pixel square works after every sequence of at most one press. At depth two the search closes. A 32-pixel square works for every finite replay, and no larger square works across all those states.

`largestReachableArea_spec` covers the initial screen and every successful pointer replay within the [reported range](Planning.md#list-reachable-states). It covers all viewport coordinates for the listed controls by replacing each input with an equivalent boundary sample. The target control can differ from the controls used to explore. The check measures dispatch through the named widget, including states where the game rejects the dispatched action.

`none` inside a report means no positive multiple fits. `.invalidCertificate` gives no conclusion. Use [explicit targets](#keep-a-button-usable-at-the-same-position) for different layouts or for requirements that apply only to selected screens.

### Reproduce a blocked button at a fixed position

A notification opens after the first press. The button still has a usable 48 by 48 square on the left. A player who keeps pressing the right side now hits the notification. Check the original rectangle to catch this change.

```lean
import Gamelib.Interaction.PointerArea
open Gamelib

def button : Rect := ⟨0,0,96,48⟩
def layout : RegionPanel Nat Bool Unit String := ⟨button,[
  {id := 0, frame := button, fallback := fun _ => some "confirm"},
  {id := 1, frame := ⟨64,0,32,48⟩, visible := id}]⟩
def menu : Gamelib.System Bool String Unit :=
  ⟨false,fun _ action => if action == "confirm" then some ⟨true,[]⟩ else none⟩

#guard layout.areaIssue false 0 () "confirm" button == none
#guard layout.areaIssue true 0 () "confirm" button == some (.pixel (64,0) (.blocked 1))
#guard layout.findAreaIssue 0 () "confirm" button menu [()] 0 == .cutoff
#guard layout.findAreaIssue 0 () "confirm" button menu [()] 1 ==
  .found [⟨(),(),(0,0)⟩] true (.pixel (64,0) (.blocked 1))
#guard layout.findAreaIssue 0 () "confirm" ⟨0,0,48,48⟩ menu [()] 1 == .unreachable
```

The replay presses at `(0,0)` to open the notification. The separate coordinate `(64,0)` identifies a failing pixel on that screen. The search stops before pressing that pixel. It considers every viewport position for the listed controls, including the empty replay.

`areaIssue` checks for an empty rectangle first, then an invalid panel. On a valid panel, it samples the proposed rectangle in row order, including portions outside the viewport. A pixel issue identifies an outside or uncovered point, an intercepting widget, a disabled widget, an unbound input or a different action. `areaIssue_none_iff` covers every pixel. `areaIssue_first` proves that the reported pixel has the stated diagnosis and that every earlier pixel works, including [unsampled points](Modeling.md#find-the-first-failing-pixel).

`findAreaIssue_sound` proves that a reported replay is shortest and reaches the reported state. `.cutoff` excludes failures through the given input count. `.unreachable` excludes failures at every depth. `.invalidCertificate` gives no conclusion. Use [action probes](#find-a-button-that-stops-working) to check game responses after dispatch.

## Focus and dialogs

### Apply or discard edits across tabs

Keep a saved value and a draft while the player switches tabs. This menu edits the volume and caption preference together. A failed request leaves the draft intact. The player can retry without reentering either setting.

```lean
import Gamelib.Interaction.EditSession
open Gamelib

structure Options where
  volume : Nat
  captions : Bool
  deriving DecidableEq

inductive Tab where
  | audio | text

inductive Edit where
  | volume (n : Nat)
  | captions (on : Bool)

def menu : EditSession Options Tab Edit where
  edit tab draft input := match tab, input with
    | .audio, .volume n => some {draft with volume := n}
    | .text, .captions on => some {draft with captions := on}
    | _, _ => none
  valid draft := draft.volume ≤ 10

def old : Options := ⟨5,false⟩
def ui := menu.system old .audio
def edits : List (EditSession.Input Tab Edit) :=
  [.change (.volume 8),.switchTab .text,.change (.captions true)]
def retry := edits ++ [.apply,.complete 1 false,.apply]

#guard (ui.replay [.apply]).isNone
#guard (ui.replay (edits ++ [.back,.discard])).any fun c => c.state.draft == old
#guard (ui.replay (retry ++ [.complete 1 true])).isNone
#guard (ui.replay (retry ++ [.complete 2 true])).any fun c =>
  c.state.saved == Options.mk 8 true && !c.state.dirty &&
    menu.audit old c.signals == some c.state.record

#guard (menu.audit old [.request 1 ⟨8,true⟩,.committed 1 ⟨8,false⟩]).isNone
```

Use `edit` to reject unsupported input. Use `valid` for checks on the complete draft. `canApply` requires an open editor, a change and a valid draft. `revert` restores the last saved value without closing the menu.

| Phase | Accepted inputs |
|---|---|
| `editing` | Edit, switch tabs, revert, submit a valid change or go back. Back opens confirmation for a dirty draft unless `confirmDiscard` is false. Otherwise it closes the editor and discards the draft. |
| `confirming` | `keepEditing` retains the draft. `discard` restores the saved value and closes the editor. |
| `pending` | Only `complete` with the active ticket. Success replaces the entire saved value. Both outcomes return to editing. |
| `closed` | None. Use a new session to reopen the editor. |

Handle the `request` event in the storage adapter. Send `complete` with the same ticket and the write outcome. If responses can outlive a session, pass the last issued ticket to `system` and `audit` when reopening. Reusing a ticket can let an old response match a new write.

`saved_valid` proves that a valid starting value stays valid across all reachable states. `audit_replay` proves that replaying the emitted events reconstructs the saved value, ticket, outstanding request and closed flag. The audit accepts a log ending mid-request. Check `pending.isNone` when the write must have finished. The audit checks event consistency. It cannot establish whether a storage device wrote the data or whether a particular tab allowed the edit.

### Preview settings with a confirmation deadline

Use `EditSession.Preview.system` to try a display mode before saving it. In
this example the player has 15 ticks to keep the new width. The first 10
ticks pass without a response. A click four ticks later requests a save.
A click five ticks later restores the saved width.

```lean
import Gamelib.Interaction.EditPreview
open Gamelib EditSession.Preview

def display : EditSession Nat Unit Nat where
  edit := fun _ _ width => some width
  valid := fun width => [1280,1920].contains width

def trial (delay : Nat) :=
  ((system display 15 1280 ()).replay
    [.editor (.change 1920), .editor .apply, .respond 10 .wait, .respond delay .keep]).map
    fun c => (c.state.displayed, c.state.editor.saved, c.signals)

#guard trial 4 == some (1920,1280,[.request 1 1920])
#guard trial 5 == some (1280,1280,[])
```

`.editor .apply` requires a positive duration and an eligible draft. During the
countdown, send only `.respond elapsed decision`. Supply ticks since the last
response or the start of this preview. Send `.wait` even when the player is
idle. The caller chooses the clock and routes responses to the current dialog.
Responses carry no dialog ID. A response outside a countdown has no effect.

`.cancel` and expiry both restore the saved display and retain the draft for
editing. An early `.keep` leaves the draft on screen while the write is pending.
Pass the matching ticket to `.editor (.complete ticket success)`. Failure restores
the saved display. A retry starts another countdown.

`respond_add` proves that splitting the delay across frames preserves the
result. `replay_spec` proves that every accepted trace with time remaining has
an eligible draft and that the save log reconstructs the editor's persistence
record for every accepted trace.

### Ignore replies from an earlier preview

Use `Preview.Queued.system` when a callback can outlive its dialog. Capture
`state.dialog` when the preview opens and include that number in the reply.
In this trace the first dialog expires at tick 15. The player immediately
opens a second one. A delayed confirmation for dialog 1 arrives at tick 16.

```lean
import Gamelib.Interaction.EditPreview
open Gamelib EditSession.Preview

def menu : EditSession Nat Unit Nat where
  edit := fun _ _ n => some n

def trial := Queued.system menu 5 1280 ()
def inputs : List (Queued.Delivery Unit Nat) :=
  [⟨10,.editor (.change 1920)⟩, ⟨10,.editor .apply⟩,
   ⟨15,.editor .apply⟩, ⟨16,.reply 1 .keep⟩]

#guard (trial.replay inputs).map (fun c =>
  (c.state.dialog,c.state.preview.remaining,c.signals)) == some (2,4,[])
#guard (trial.replay (inputs ++ [⟨19,.reply 2 .keep⟩])).map Change.signals ==
  some [.request 1 1920]
```

Supply absolute receipt ticks in nondecreasing order. Equal ticks follow list
order. Send `.tick` during idle periods. The countdown advances before each
message. A decreasing timestamp rejects the trace. A mismatched ID has the
same effect as `.tick` (`Queued.stale`).

Each accepted Apply increments the dialog counter (`Queued.dialog_count`).
Only a save request increments the persistence ticket. When reopening a menu
with outstanding callbacks, pass the previous `ticket`, `dialog` and `tick`
to `Queued.system`. They default to zero.

`Queued.request_iff` gives the exact ID and time checks for a confirmation
in a valid state. `Queued.replay_spec` uses `System.audit_runFrom` to extend
the one-step check across any accepted trace. The log recovers the saved
value, pending write, ticket and closure flag. Dialog numbers and receipt
times stay outside that log.

### Diagnose a rejected save event

Use `inspect` to find the first invalid event. Here the first write fails and the
player retries with a new value. A late acknowledgement for ticket 1 arrives
while ticket 2 is pending.

```lean
import Gamelib.Interaction.EditSession
open Gamelib

def menu : EditSession Nat Unit Nat where
  edit := fun _ _ n => some n
  valid := fun n => n ≤ 10

def first : List (EditSession.Event Nat) := [.request 1 8, .failed 1, .request 2 9]
def later : List (EditSession.Event Nat) := [.committed 1 8, .closed]

#guard match (menu.inspect 5 first).bind (fun r => menu.inspectFrom r first.length later) with
  | .error issue => issue.index == 3 && issue.reason == EditSession.LogIssue.wrongTicket 2 1 &&
      issue.before.pending == some 9 && issue.before.saved == 5
  | .ok _ => false
```

Pass the previous record and the number of events already read to `inspectFrom`.
The index is zero-based across chunks. `inspectFrom_append` proves that splitting
the log preserves the result. By `inspect_failure`, every prefix ending before
the reported event passes `audit`, and every prefix containing it fails.

`checkEvent` rejects events after closure first. It then checks whether a write
is pending. A second request or a close must wait, and a reply needs an active
request. Ticket checks precede value checks. A request must change the saved
value and pass validation. A commit must match the pending value.
A log may end with a pending write. The check cannot verify what reached storage.

### Find focus traps on one screen

Widget 0 closes a menu. A player can move right from 0 to 1, but needs a second key to move back. Check both directions with the keys available on each device.

```lean
import Gamelib.Verification.Modal
open Gamelib

def bar : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,80,40⟩
  widgets := (List.range 2).map fun i =>
    { id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none }

def arrows : FocusPlan Nat Unit String Unit where
  moves _ := [⟨0,"right",1⟩,⟨1,"left",0⟩]
  activate _ _ _ := none

#guard (bar.focusPaths arrows () 0 ["right"] [0]).toOption == some [
  ⟨0,.found [],.found []⟩,⟨1,.found ["right"],.unreachable⟩]
#guard (bar.focusPaths arrows () 0 ["right","left"] [0]).toOption == some [
  ⟨0,.found [],.found []⟩,⟨1,.found ["right"],.found ["left"]⟩]
```

`Panel.focusPaths` returns one row per visible, enabled widget in scope. Each row gives the widget ID, the shortest path from the start (`enter`) and the shortest path from the widget to any exit (`leave`). A reachable widget with `leave = .unreachable` traps focus. An empty path means the widget already meets the goal. An invalid panel or unavailable start returns an error.

The search follows the first matching move for each key. A move outside the scope fails even when a later entry for that key would succeed. Only listed keys can move focus. Exit IDs outside the scope cannot count as destinations. Reaching an exit does not activate it. Use `Panel.controller` to check actions that change screens. Call [`System.recoveryWith`](Planning.md#check-for-a-way-back-without-a-purchase) on that controller to require a return without purchases or other forbidden effects.

`focusPaths_spec` proves coverage of the scope and the route guarantees in both directions. A cutoff excludes paths through the scope size. An invalid certificate leaves the result undecided. `movement_replay` proves that movement paths replay on the matching controller with unchanged game state and no emitted events.

### Check whether a device can perform every action

A player can reach both buttons from the opening focus. A controller without a left key strands the player on button 1. The action on button 0 still works from the opening focus, so checking the opening alone misses the problem.

```lean
import Gamelib.Verification.Activation
open Gamelib

def bar : Panel Nat Unit Unit Nat where
  viewport := ⟨0,0,80,40⟩
  widgets := (List.range 2).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

def game : System Unit Nat Nat where
  initial := ()
  step _ a := if a < 2 then some ⟨(),[a]⟩ else none

def pad : FocusPlan Nat Unit String Nat where
  moves _ := [⟨0,"right",1⟩,⟨1,"left",0⟩]
  activate _ i k := if k == "ok" then some i else none

def required (_ : Unit) := [0,1]
def keys := ["right","ok"]

#guard bar.activationPath game pad keys () 0 1 == .found ["right","ok"]
#guard bar.activationPath game pad keys () 1 0 == .unreachable
#guard bar.activationGap? game pad keys required ((),1) == some (0,.unreachable)

def check (device : List String) :=
  (bar.controller game pad 0).toOption.map fun ui =>
    bar.auditActions game pad device required ui 2

#guard check keys == some (.found ["right"])
#guard check ("left" :: keys) == some .unreachable
```

Build the controller with the same panel, game and plan used for the audit. Handle any controller setup error first. The example maps setup errors to `none`. Supply the actions the player needs at each game state. For a [dialogue menu](Text.md#check-branching-dialogue), map each visible reply ID to `.choose`, request `.advance` on lines and return an empty list at endings. Keep a live focus target on the ending screen so the last activation can restore focus.

- `activationPath` searches for a shortest sequence of moves followed by one activation. The last key counts toward the length. Movement takes precedence over activation. The game must accept the action and the restored focus must be in scope.
- `auditActions` searches for a shortest sequence of device keys that reaches a focus position with an unresolved action. Its depth limit counts the keys before the access check. Replay the path on the controller and pass the resulting state to `activationGap?` to inspect the first unresolved action.
- An inner `.unreachable` proves that the action cannot be performed by navigation and a single activation. An outer `.unreachable` proves that every required action has a route from every focus position reachable with the supplied keys. A cutoff or invalid certificate on the inner search leaves that action undecided.

`activationPath_spec` proves minimality. `Activates.replay` links a route to the matching controller and preserves the game step's events. `auditActions_replay` applies that guarantee after any successful device prefix. When the required list covers every legal action, `auditActions_trace` proves that each game trace has a device trace with the same final game state and event sequence.

### Minimize presses for a sequence of actions

A shortcut can leave focus far from the next action. Here “open” at widget 0 restores focus to widget 2. Moving right first keeps focus on widget 1, where “run” works.

```lean
import Gamelib.Verification.Activation
open Gamelib

def game : System Unit String Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
def bar : Panel Nat Unit Unit String where
  viewport := ⟨0,0,90,30⟩
  widgets := (List.range 3).map fun i =>
    {id := i,frame := ⟨30*i,0,30,30⟩,handle := fun _ _ => none}

def pad : FocusPlan Nat Unit String String where
  moves _ := [⟨2,"right",0⟩,⟨0,"right",1⟩]
  activate _ i k :=
    if k == "open" && i != 2 then some "open"
    else if k == "run" && i == 1 then some "run" else none
  restore _ i _ _ := if i == 0 then 2 else i

def keys := ["open","run","right"]
#guard bar.activationPath game pad keys () 0 "open" == .found ["open"]
#guard (bar.actionSequence game pad 0 keys ["open","run"] 4).toOption ==
  some (.found ["right","open","run"])
#guard ((bar.actionLog game pad 0).replay ["open","right","right","run"]).map
  (·.signals) == some ["open","run"]
```

`actionSequence` validates the panel and initial focus before searching. The limit counts all key presses. `actionLog` records accepted actions in order and omits focus moves. Two actions can have identical game effects and still count as different inputs.

`actionSequence_spec` proves the [exact sequence search](Verification.md#reproduce-an-exact-event-sequence) minimizes the total number of presses. `actionLog_endpoint` proves that recording preserves rejected inputs and the final focus and game state. `actionSequence_replay` proves that the matching controller reproduces the requested game trace's final state and events. Use [the device audit](#check-whether-a-device-can-perform-every-action) to check access from every reachable focus position.

To [diagnose a failed sequence](Verification.md#diagnose-a-recording-that-fails-to-replay), validate the controller and call `(bar.actionLog game pad 0).diagnoseSignals ["open","run"] ["open","run"] 4 (fun _ => true)`. Without the right key, this returns `.blocked 1 ["open"]`. The count refers to game actions. The path contains device keys.

### Follow controller focus across screens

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

### Restore focus through nested dialogs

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

### Detect unbounded dialog nesting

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
