import VersoManual
import Gamelib.Logic.Bands.Repair
import Gamelib.Logic.Bands.Priority
import Gamelib.Logic.Bands.WeightedFit
import Gamelib.Simulation.Dynamics.Pipe
import Gamelib.Core.Slider
import Gamelib.Core.Threshold.Candidates
import Gamelib.Core.Threshold.Witness
import Gamelib.Interaction.Access
import Gamelib.Interaction.Analog
import Gamelib.Interaction.BeamFocus
import Gamelib.Interaction.Buffer
import Gamelib.Interaction.BufferTuning.Indexed
import Gamelib.Interaction.Chord
import Gamelib.Interaction.DoubleTap
import Gamelib.Interaction.DoubleTapTracks.Indexed
import Gamelib.Interaction.DoubleTapTuning
import Gamelib.Interaction.DoubleTapTuning.Indexed
import Gamelib.Interaction.DragArea
import Gamelib.Interaction.DragDrop
import Gamelib.Interaction.DragRoute
import Gamelib.Interaction.EditPreview
import Gamelib.Interaction.EditSession
import Gamelib.Interaction.Focus
import Gamelib.Interaction.Focus.Outcome
import Gamelib.Interaction.Focus.Indexed
import Gamelib.Interaction.Focus.MixedReplay
import Gamelib.Interaction.Focus.Priority
import Gamelib.Interaction.Feedback
import Gamelib.Interaction.TimedRun
import Gamelib.Interaction.Hold
import Gamelib.Interaction.HoldConfirm
import Gamelib.Interaction.HoldTuning.Indexed
import Gamelib.Interaction.Keymap
import Gamelib.Interaction.Loop
import Gamelib.Interaction.Pointer
import Gamelib.Interaction.Probe
import Gamelib.Interaction.PointerArea
import Gamelib.Interaction.Policy
import Gamelib.Interaction.Rebinding
import Gamelib.Interaction.Remap
import Gamelib.Interaction.SpatialFocus
import Gamelib.Interaction.Stick
import Gamelib.Interaction.StickTuning
import Gamelib.Time.Cadence
import Gamelib.Verification.Activation
import Gamelib.Verification.Activation.Budget
import Gamelib.Verification.InputParity
import Gamelib.Verification.Focus
import Gamelib.Verification.Focus.Audit
import Gamelib.Verification.Focus.Trap
import Gamelib.Verification.Focus.Repair
import Gamelib.Verification.Modal
import Gamelib.Verification.Observation
import Gamelib.Verification.Response

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Input and focus" =>
%%%
tag := "controls"
%%%

# Bindings and replay
%%%
tag := "controls-bindings-and-replay"
%%%

## Turn analog readings into button presses
%%%
tag := "controls-turn-analog-readings-into-button-presses"
%%%

A stick rests at 10. Its left and right travel differ. Calibrate each direction separately, then use a higher threshold to start scrolling than to stop. Small oscillations around the press threshold keep the current direction active.

Import `Gamelib.Interaction.Analog`, `Gamelib.Interaction.Hold.Controller`, `Gamelib.Simulation.Dynamics.Pipe`.

```lean
namespace ControlsExamples.TurnAnalogReadingsIntoButtonPresses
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
end ControlsExamples.TurnAnalogReadingsIntoButtonPresses
```

`Curve.level` takes a nonnegative distance from neutral. Distances through `dead` give zero. The remaining travel scales linearly to `peak` at `full`, rounding positive fractions up. Values beyond full travel saturate. For a trigger, use one curve directly. For a signed axis, `Axis.read` combines two curves. Here the neutral range includes every raw value from 8 through 13. Each axis has its own dead zone.

`Gate.active` presses an idle button at or above `press` and releases a held button at or below `release`. Between them, it keeps the previous state. The example presses at 5, stays active at 3 and releases at 2. `opposite_exclusive` proves that the two directions of one signed reading cannot both be active.

Give `Analog.system` a list of buttons, a gate per button and a function that reads one button's level from a complete device sample. Repeated button IDs count once. Each `some sample` releases old buttons before pressing new ones, then sends a tick to process holds and repeats. `repeat_sample` proves that an identical sample produces only the tick. Use `none` on focus loss to clear the held buttons and send a cancellation. Backward timestamps reject the step.

{name Gamelib.Analog.replay_isSome}`Analog.replay_isSome`, {name Gamelib.Hold.replay_isSome}`Hold.replay_isSome`, {name Gamelib.HoldConfirm.replay_isSome}`HoldConfirm.replay_isSome` and {name Gamelib.DoubleTap.replay_isSome}`DoubleTap.replay_isSome` give the same condition for a successful replay. Timestamps can repeat but cannot decrease. When resuming from a saved state, `runFrom_isSome` also requires each timestamp to be at least the saved clock value.

To check a recording before generating gestures, start at the saved clock. The first two rows below pass. The third row goes back from tick 9 to tick 8.

Import `Gamelib.Interaction.Hold.Controller`, `Gamelib.Interaction.TimedRun`.

```lean
namespace ControlsExamples.ResumeHold
open Gamelib

def config (_ : Unit) : Hold := {delay := 3}
def inputs : Timeline Nat (Hold.Input Unit) := [⟨7,.tick⟩,⟨9,.tick⟩,⟨8,.cancel⟩]
#guard TimeOrder.firstViolation? Timed.atTime 7 inputs == some ⟨2,9,8⟩
#guard TimeOrder.firstViolation? Timed.atTime 8 inputs == some ⟨0,8,7⟩

example (s : Hold.State Unit) (xs : Timeline Nat (Hold.Input Unit)) :
    ((Hold.system config).runFrom s xs).isSome ↔
      TimeOrder.firstViolation? Timed.atTime s.now xs = none := by
  rw [TimeOrder.firstViolation_eq_none]
  exact (Hold.system config).runFrom_isSome_iff_checkFrom Hold.State.now
    (Hold.step_isSome config) (Hold.step_now config) s xs
end ControlsExamples.ResumeHold
```

## Read a stick with a circular dead zone
%%%
tag := "controls-read-a-stick-with-a-circular-dead-zone"
%%%

Give both axes the same units. Positive X points east and positive Y points north. Set `center` to the resting sample. It defaults to `(0,0)`.

Import `Gamelib.Interaction.Stick`.

```lean
namespace ControlsExamples.ReadAStickWithACircularDeadZone
open Gamelib Gamelib.Analog

def stick : Stick := {center := (10,-10),curve := {dead := 5,full := 15,peak := 10}}

#guard stick.read (13,-6) == 0
#guard stick.read (15,-9) == 1
#guard stick.read (16,-2) == stick.read (20,-10)
#guard stick.heading Heading.compass (16,-2) == some .northEast

def menu := Analog.system Heading.compass (fun _ => {release := 1,press := 3})
  (stick.level Heading.compass)

#guard (menu.replay [⟨0,some (16,-2)⟩]).any fun out => out.state.held == [.northEast]
end ControlsExamples.ReadAStickWithACircularDeadZone
```

The offset `(3,4)` lies exactly on the dead zone boundary. The offset `(5,1)` lies just outside it. `Curve.radial` takes the squared distance and rounds the output up, so the second sample registers even though its radius is less than six. Rounding can reach `peak` before `full`. At and beyond `full`, the output stays at `peak`.

Use `Heading.cardinal` for four directions or `Heading.compass` for eight. Supply a shorter list to restrict the choices. The closest heading wins, with ties going to the first entry. Inside the dead zone or when all listed headings point sideways or backward, `heading` returns `none`. Pass the same list to `Analog.system` and `Stick.level`. Gates apply to strength. Crossing a sector boundary can switch directions immediately.

## Keep a menu direction near a sector boundary
%%%
tag := "controls-keep-a-menu-direction-near-a-sector-boundary"
%%%

Use `Stick.system` to prevent small movements near a boundary from restarting a held button's repeat timer. The margin runs from 0 to 100. It measures the allowed percentage drop from the highest direction score. Each score is twice the squared length of the positive projection onto that direction.

Import `Gamelib.Interaction.Stick`.

```lean
namespace ControlsExamples.KeepAMenuDirectionNearASectorBoundary
open Gamelib Gamelib.Analog

def stick : Stick := {curve := {dead := 5,full := 15,peak := 10}}
def gate (_ : Gamelib.Analog.Heading) : Gate := {release := 1,press := 3}
def scroll := stick.system Heading.cardinal gate 19

#guard (scroll.replay [⟨0,some (10,0)⟩,⟨1,some (9,10)⟩,⟨2,some (8,10)⟩]).any
  fun out => out.signals.map (·.event) ==
    [.key ⟨.east,true⟩,.tick,.tick,.key ⟨.east,false⟩,.key ⟨.north,true⟩,.tick]
end ControlsExamples.KeepAMenuDirectionNearASectorBoundary
```

At `(9,10)`, east scores 162 and north scores 200. East trails by exactly 19%, so it stays held. At `(8,10)`, east scores 128 and the menu switches to north. Doubling both offsets preserves the ratio. The release and press thresholds still depend on distance.

A zero margin follows the ordinary list order even on ties. `Stick.next_zero` proves that the resulting buttons agree with `Analog.update` for any previous direction. A positive margin favors the held direction on ties. Even at 100, it must still point forward, remain enabled and exceed its release threshold. After release, the nearest direction must meet its own press threshold. Entering the dead zone or losing focus clears the preference.

## Fit a direction margin to recorded inputs
%%%
tag := "controls-fit-a-direction-margin-to-recorded-inputs"
%%%

Record the raw coordinates and the button that should remain down after each reading. Give each reading a unique ID. In this sequence, the menu should keep scrolling east at `(9,10)` and switch to north at `(8,10)`.

Import `Gamelib.Interaction.StickTuning`.

```lean
namespace ControlsExamples.FitADirectionMarginToRecordedInputs
open Gamelib Gamelib.Analog Heading

def stick : Stick := {curve := {dead := 5,full := 15,peak := 10}}
def gate (_ : Gamelib.Analog.Heading) : Gate := {release := 1,press := 3}
def path : List (Stick.Observation Nat) :=
  [⟨0,(10,0),some east⟩,⟨1,(9,10),some east⟩,⟨2,(8,10),some north⟩]

def rows := stick.limits cardinal gate none path
#guard (Stick.tune rows).any fun r => r.first == 19 && r.stop == some 36
#guard Stick.closest rows 40 == some 35

def early := stick.limits cardinal gate (some east) [⟨3,(9,10),some north⟩]
#guard (Stick.tune (rows ++ early)).isNone
private def checkResult1 : Bool :=
  (Band.conflict (rows ++ early)).any fun (a,b) => a.output == 1 && b.output == 3
#guard checkResult1
end ControlsExamples.FitADirectionMarginToRecordedInputs
```

The stop is exclusive, so margins from 19 through 35 work. `Stick.closest` returns a `Fin 101` you can pass directly to `Stick.system`. The second recording starts with east held and requires a switch at the same point where the first recording keeps east. IDs 1 and 3 identify the incompatible transitions. An impossible transition, such as pressing east inside the dead zone, can conflict with itself.

Start a new recording with `none` after focus loss. Concatenate the resulting rows to fit one margin across recordings. `Stick.limits_iff` proves that a margin satisfies every row exactly when replaying the raw readings from the given initial button produces every requested button state. This check covers button states in order. Use `Stick.system` with timestamps to test the timing of holds and repeats.

## Distinguish a tap from a held button
%%%
tag := "controls-distinguish-a-tap-from-a-held-button"
%%%

A short press opens an item preview. Holding the button scrolls after three ticks and repeats every two ticks. The menu receives each gesture at its scheduled time, even when the next update arrives late.

Import `Gamelib.Interaction.Hold`, `Gamelib.Simulation.Dynamics.Pipe`.

```lean
namespace ControlsExamples.DistinguishATapFromAHeldButton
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
end ControlsExamples.DistinguishATapFromAHeldButton
```

Supply a `Hold` per physical control. For multiple players, use a pair of player and button IDs as the key. The delay and optional repeat period must be positive. Omit the period for a single hold. Send `.key` with a `KeyChange` on press and release. Use `.tick` to process deadlines while keys remain down. Replaying a recording stops at its final timestamp.

- A release before the deadline emits a tap. At the deadline the hold wins. A release on a repeat tick includes that repeat.
- Repeated down messages preserve the original start. A release without a matching press has no effect on that button.
- Timestamps may coincide. Earlier inputs at the same time run first. A backward timestamp rejects the step.
- Each key change processes scheduled events first, in time order. Tied deadlines follow press order. A tap at that tick follows the scheduled events.
- Use `.cancel` on focus loss to clear all held keys and discard pending gestures. Earlier outputs remain in the recording. To deliver events through the cancellation time, send a tick first.

`Hold.mem_between` characterizes the deadlines in each update. `Hold.due_ordered` proves chronological order and `Hold.due_append` proves that splitting the interval between key changes preserves the entire output sequence. Cancellation deliberately discards any events since the last update.

`System.pipe` passes the first system's signals to the second system as inputs. If either system rejects a step, the combined step fails. `System.pipe_replay` proves equivalence with running both recordings in succession. Use `buttons.replay` separately to inspect the gestures when a menu rejects one.

## Hold to confirm a menu action
%%%
tag := "controls-hold-to-confirm-a-menu-action"
%%%

Restart requires a one-second hold. A pointer leaves the button after 400 milliseconds. Moving back while still pressed does not restart the timer. The player must release and press again.

Import `Gamelib.Interaction.HoldConfirm`.

```lean
namespace ControlsExamples.HoldToConfirmAMenuAction
open Gamelib Gamelib.HoldConfirm

def delay (_ : String) : Hold := {delay := 1000}
def confirm := system (K := Nat) delay
def sample (ms : Nat) (down inside : Bool) : Timed Nat (Frame Nat String) :=
  ⟨ms,⟨if down then [0] else [],fun _ => if inside then some "restart" else none⟩⟩

def cancelled := [sample 0 true true, sample 400 true false, sample 1000 true true]
#guard (confirm.replay cancelled).any fun out =>
  out.signals.isEmpty && progress delay out.state == 0
#guard (confirm.replay (cancelled ++ [sample 1100 false true, sample 1200 true true,
    sample 2200 false true])).any fun out =>
  out.signals == [⟨2200,0,"restart"⟩]
end ControlsExamples.HoldToConfirmAMenuAction
```

A frame supplies the controls currently down and a target lookup. Report every press, release, target change, focus loss and relevant screen change. Include a sample at the deadline for punctual feedback. Missing intermediate events cannot be inferred. Timestamps must be nondecreasing.

Use `panelFrame` with `some (.inl point)` for a pointer and `some (.inr id)` for a focused widget. `Panel.hit` checks the frontmost visible widget. A disabled overlay blocks pointer input to widgets behind it. On focus loss return `none` for all targets and keep reporting physical downs. On release supply the final location so a release at the deadline can confirm.

Only one control can own a hold. The first eligible fresh press in list order wins. A change of target cancels the hold before the deadline check, even on a late frame. The first valid sample at or after the deadline emits its timestamp, control and widget. A successful frame clears the capture and ignores competing presses. Only the delay of each `Hold` applies. Confirmation never repeats. Use `progress` for the fraction of the ring to draw while pending.

`confirmed_iff` describes each signal. `pending_valid` checks ownership, target and deadline after an update. `idle_run` proves that a cancelled or completed hold stays idle until a new press.

## Schedule a segmented hold indicator
%%%
tag := "controls-schedule-a-segmented-hold-indicator"
%%%

`HoldConfirm.progress_pending` expresses progress as `Ramp.fraction` of the positive hold delay while the press is pending. A six-tick hold starts at tick 2. At tick 4 the exact fraction is `1/3`. One of four segments is full. The second fills at tick 5. A controller with no visible ring still needs a sample at tick 8 to confirm.

Import `Gamelib.Interaction.HoldConfirm`.

```lean
namespace ControlsExamples.ScheduleASegmentedHoldIndicator
open Gamelib Gamelib.HoldConfirm

def rule (_ : Unit) : Hold := {delay := 6}
def frame (t : Nat) : Timed Nat (Frame Unit Unit) :=
  ⟨t,⟨[()],fun _ => some ()⟩⟩
def run := (system (K := Unit) rule).replay

#guard (run [frame 2,frame 4]).any fun out =>
  progress rule out.state == 1/3 &&
  indicator rule 4 out.state == some (1,5) &&
  indicator rule 0 out.state == some (0,8)
#guard (run [frame 2,frame 8]).any fun out =>
  (indicator rule 4 out.state).isNone && out.signals == [⟨8,(),()⟩]
end ControlsExamples.ScheduleASegmentedHoldIndicator
```

`indicator` returns the filled count and the next absolute tick, or `none` when idle. Recompute after each input or focus change. At the scheduled tick, sample the current target again. Several segments can fill on one tick. Use the confirmation signal for a completion effect because the ring clears on that frame.

For a separate clock, `Hold.nextSample` takes and returns elapsed ticks. `Hold.nextSample_le_iff` proves the result is the earliest tick when the count increases or the delay expires. `progress_active` and `indicator_bounds` prove that a reachable pending hold stays below full and its next sample falls after the current tick and no later than the deadline.

## Stop a loop when a hold ends
%%%
tag := "controls-stop-a-loop-when-a-hold-ends"
%%%

Start a charging hum when a button captures the pointer. Stop it on confirmation, early release or focus loss. The recording below misses the stop at tick 5.

Import `Gamelib.Interaction.HoldConfirm`, `Gamelib.Interaction.Loop`.

```lean
namespace ControlsExamples.StopALoopWhenAHoldEnds
open Gamelib Gamelib.HoldConfirm

def rule (_ : String) : Hold := {delay := 6}
def button := system (K := Nat) rule
def press : Timed Nat (Frame Nat String) := ⟨2,⟨[0],fun _ => some "restart"⟩⟩
def blur : Timed Nat (Frame Nat String) := ⟨5,⟨[0],fun _ => none⟩⟩
def owner : Capture Nat String := ⟨0,"restart",2⟩
def hum := button.trackLoop State.pending

#guard (hum.replay [press,blur]).any fun out =>
  out.signals == [⟨2,.start owner⟩,⟨5,.stop owner⟩]
#guard button.auditLoop State.pending [press,blur] [⟨2,.start owner⟩] ==
  .mismatch ⟨1,some ⟨5,.stop owner⟩,none⟩
#guard button.auditLoop State.pending [press] [⟨2,.start owner⟩] ==
  .matched (some owner)
end ControlsExamples.StopALoopWhenAHoldEnds
```

`System.trackLoop` follows one channel. Supply a function from state to an optional key. Use the full capture to distinguish attempts, or just the widget ID to keep a sound running across an immediate handoff on the same widget. An unchanged key emits nothing. A change of owner emits a stop followed by a start on the same tick. The projected system emits only loop commands. Use `withLoop` to retain confirmation signals in the same recording.

Initialize the channel from the starting state. `LoopCommand.step` rejects a second start on an occupied channel and a stop for the wrong owner. `trackLoop_endpoint` proves the projected system accepts the same input sequences and reaches the same state. `trackLoop_play` proves that playing its commands in order leaves the expected key active after each accepted prefix.

`System.auditLoop` compares timestamps, owners and command order exactly. It reports the first zero-based difference or `.invalidInput` if the source system rejects the input. A recording can end during a hold, so `.matched` reports the remaining active key. The check covers commands sent to the channel. It cannot verify audible output or detect a device that ignores a stop.

## Stop the charging sound before confirmation
%%%
tag := "controls-stop-the-charging-sound-before-confirmation"
%%%

At tick 8 the hold completes. The charging sound must stop before the confirmation signal can trigger a success sound. A recording that swaps those two events still has the correct timestamps.

Import `Gamelib.Interaction.HoldConfirm`, `Gamelib.Interaction.Loop`.

```lean
namespace ControlsExamples.StopTheChargingSoundBeforeConfirmation
open Gamelib Gamelib.HoldConfirm

def rule (_ : Unit) : Hold := {delay := 6}
def frame (t : Nat) : Timed Nat (Frame Unit Unit) :=
  ⟨t,⟨[()],fun _ => some ()⟩⟩
def menu := (system (K := Unit) rule).withLoop State.pending
def owner : Capture Unit Unit := ⟨(),(),2⟩

#guard (menu.replay [frame 2,frame 8]).any fun out =>
  let start := Timed.mk 2 (LoopCommand.start owner)
  let stop := Timed.mk 8 (LoopCommand.stop owner)
  let confirm := Timed.mk 8 ((),())
  let swapped := [Sum.inr start,Sum.inl confirm,Sum.inr stop]
  out.signals.filterMap Sum.getLeft? == [confirm] &&
    out.signals.filterMap Sum.getRight? == [start,stop] &&
    TraceDiff.find out.signals swapped == some ⟨1,some (.inr stop),some (.inl confirm)⟩
end ControlsExamples.StopTheChargingSoundBeforeConfirmation
```

`withLoop` runs the game step once per input. When ownership changes, it stops the old loop, emits all game signals in order and starts the new loop. An unchanged owner produces only game signals. The left channel carries the original signals and the right channel carries timed commands.

`withLoop_events` and `withLoop_commands` prove that splitting the recording recovers both separate runs, including the final state and any rejection. `withLoop_play` proves the commands leave the expected loop active. Compare the combined recording with `TraceDiff.find` when order across channels matters.

## Route a hold to sound, animation and vibration
%%%
tag := "controls-route-a-hold-to-sound-animation-and-vibration"
%%%

Two players can hold the same button. When the second player takes over at tick 4, the hum continues on that button. The ring restarts for the new player. Vibration is enabled only for the first player.

Import `Gamelib.Interaction.HoldConfirm`, `Gamelib.Interaction.Loop`.

```lean
namespace ControlsExamples.RouteAHoldToSoundAnimationAndVibration
open Gamelib Gamelib.HoldConfirm

inductive Channel where
  | hum | ring | vibration
  deriving DecidableEq

def owner (s : State Nat Nat) (channel : Channel) : Option Nat := do
  let c ← s.pending
  match channel with
  | .hum => return c.widget
  | .ring => return c.owner
  | .vibration => if c.owner == 1 then some c.owner else none

def menu := (system (fun _ => {delay := 6})).withLoops
  [.hum,.ring,.vibration,.ring] owner
def frame (t player : Nat) : Timed Nat (Frame Nat Nat) :=
  ⟨t,⟨[player],fun _ => some 9⟩⟩

private def checkResult1 : Bool :=
  (menu.replay [frame 2 1,frame 4 2,frame 10 2]).any fun out =>
    let commands := fun (ch : Channel) => out.signals.filterMap (LoopCommand.select ch)
    commands .hum == [⟨2,.start 9⟩,⟨10,.stop 9⟩] &&
    commands .ring == [⟨2,.start 1⟩,⟨4,.stop 1⟩,⟨4,.start 2⟩,⟨10,.stop 2⟩] &&
    commands .vibration == [⟨2,.start 1⟩,⟨4,.stop 1⟩] &&
    out.signals.filterMap Sum.getLeft? == [⟨10,2,9⟩]
#guard checkResult1
end ControlsExamples.RouteAHoldToSoundAnimationAndVibration
```

`System.withLoops` keeps the first occurrence of each channel. It stops changed owners in that order, emits the game signals once, then starts replacements in the same channel order. An empty channel list passes through only the game signals. Select keys that identify what should keep playing. A key can have different meanings on different channels.

`withLoops_events` recovers the original game recording. `withLoops_commands` proves that selecting one configured channel gives its independent `trackLoop` recording. Omitted channels emit nothing. `withLoops_play` proves the resulting owner for each configured channel when playback starts from its initial owner.

## Handle a rejected confirmation
%%%
tag := "controls-handle-a-rejected-confirmation"
%%%

The game blocks restarts until tick 10. A hold confirms at tick 8. The menu reports the rejection once. Keeping the button down past tick 10 has no effect. A new hold succeeds at tick 18.

Import `Gamelib.Interaction.HoldConfirm`, `Gamelib.Interaction.Feedback`.

```lean
namespace ControlsExamples.HandleARejectedConfirmation
open Gamelib Gamelib.HoldConfirm

def game : System Nat (Timed Nat (Unit × Unit)) Nat where
  initial := 0
  step n e := if e.atTime < 10 then none else some ⟨n+1,[e.atTime]⟩

def menu := (system fun _ => {delay := 6}).pipe
  (game.withFeedback () fun _ _ e result =>
    ⟨(),if result.isNone then [e.atTime] else []⟩)

def sample (t : Nat) (down : Bool) : Timed Nat (Frame Unit Unit) :=
  ⟨t,⟨if down then [()] else [],fun _ => some ()⟩⟩

#guard (menu.replay [sample 2 true, sample 8 true, sample 10 true,
    sample 11 false, sample 12 true, sample 18 false]).any fun out =>
  out.state.2.1 == 1 && out.signals == [.inr 8,.inl 18]
end ControlsExamples.HandleARejectedConfirmation
```

With `controller.pipe game`, a rejected action fails the whole step. Wrapping the game in `withFeedback` lets the controller clear the hold. The game keeps its state and the feedback rule can emit a warning. Here `.inr` records the warning time and `.inl` records the restart time.

`System.pipe_withFeedback_endpoint` proves that the controller reaches the same state as it would alone. A backwards timestamp still fails. `HoldConfirm.no_retry` proves that after confirmation, valid frames without a new press leave the consumer unchanged and emit no further signals.

## Isolate one key in a recording
%%%
tag := "controls-isolate-one-key-in-a-recording"
%%%

A player holds jump from tick 0. Pressing dash at tick 3 delivers the scheduled jump hold. Cancellation at tick 6 clears both keys and discards any undelivered repeats. Dropping the dash press would also drop the update at tick 3.

Import `Gamelib.Interaction.Hold`.

```lean
namespace ControlsExamples.IsolateOneKeyInARecording
open Gamelib

def buttons := Hold.system fun (_ : String) =>
  {delay := 3, period := some ⟨2,by decide⟩}
def raw : Timeline Nat (Hold.Input String) :=
  [⟨0,.key ⟨"jump",true⟩⟩,⟨3,.key ⟨"dash",true⟩⟩,⟨6,.cancel⟩]
def jump := raw.map (Hold.isolateInput "jump")

#guard jump == [⟨0,.key ⟨"jump",true⟩⟩,⟨3,.tick⟩,⟨6,.cancel⟩]
#guard (buttons.replay jump).any fun out =>
  out.state.held.isEmpty && out.signals == [⟨3,"jump",.hold⟩]
end ControlsExamples.IsolateOneKeyInARecording
```

`Hold.isolateInput` replaces other keys' changes with ticks and retains cancellations. `Hold.isolate_run` proves that replay from the isolated state yields the original final clock, held entries for that key and all its signals in order. Both runs reject the same backward timestamps. The theorem applies to any initial state and input list.

## Fit hold delays and repeat periods
%%%
tag := "controls-fit-hold-delays-and-repeat-periods"
%%%

A menu should preview an item on a three-tick press and start scrolling on a four-tick press. Each `Hold.Trial` describes one press from rest through release. Count the first hold and each repeat, including events due at release. A tap counts as zero. Both count bounds are inclusive. Omit `maximum` to allow any count at or above `minimum`.

Import `Gamelib.Interaction.HoldTuning.Indexed`.

```lean
namespace ControlsExamples.FitHoldDelaysAndRepeatPeriods
open Gamelib

def initial (_ : String) : Hold := {delay := 2,period := some ⟨2,by decide⟩}
def quick : Hold.Trial String String :=
  {id := "preview",key := "down",duration := 3,minimum := 0,maximum := some 0}
def long : Hold.Trial String String :=
  {id := "scroll",key := "down",duration := 4,minimum := 1}

#guard (Hold.tuneIndexed initial .delay [quick,long]).toOption.any fun config =>
  (config "down").delay == 4 && config "up" == initial "up"

def three : Hold.Trial String String :=
  {id := "three steps",key := "down",duration := 9,minimum := 3,maximum := some 3}

#guard (Hold.tune initial .period [three]).toOption.any fun config =>
  (config "down").period.map Subtype.val == some 3 &&
    Hold.observed config "down" 20 9 == some 3

private def checkResult1 : Bool :=
  match Hold.tune initial .delay [quick,{long with duration := 3}] with
    | .ok _ => false
    | .error (key,a,b) => key == "down" && a.output == "preview" && b.output == "scroll"
#guard checkResult1

example (field : Hold.Field) (trials : List (Hold.Trial String String)) :
    Hold.tuneIndexed initial field trials = Hold.tune initial field trials :=
  Hold.tuneIndexed_eq initial field trials
end ControlsExamples.FitHoldDelaysAndRepeatPeriods
```

Each call starts from `initial`. The delay example keeps the period fixed. The period example keeps the two-tick delay and schedules events at ticks 22, 25 and 28 for a press starting at 20. Tuning the period preserves disabled repeats. A request for multiple events on such a key fails.

Use `Hold.tuneIndexed` for many hashable keys. It checks keys in order of first appearance in the trials and keeps the original settings for absent keys. Here only the down key changes. `Hold.tuneIndexed_eq` proves agreement with `Hold.tune` on the full configuration and the first conflict.

`Hold.tune` chooses the closest valid setting for each key. On failure it returns the key and two incompatible constraints. A single impossible trial may appear twice. `Trial.limit` calculates each range directly from the deadlines without generating the events. `Hold.tune_spec` connects a successful fit to `Hold.system` replay at any start time. For overlapping presses or cancellation, replay the full timeline separately.

## Fit a shared delay and period together
%%%
tag := "controls-fit-a-shared-delay-and-period-together"
%%%

Two menu buttons should behave alike. A press lasting three ticks should tap. At four ticks the first hold must fire. The first repeat must wait until tick seven. Starting from a delay and period of two ticks, changing either setting alone cannot meet all four requirements with one shared rule.

Import `Gamelib.Interaction.HoldTuning`.

```lean
namespace ControlsExamples.FitASharedDelayAndPeriodTogether
open Gamelib

def trials : List (Hold.Trial String String) :=
  [⟨"tap","up",3,0,some 0⟩,⟨"hold","up",4,1,some 1⟩,
   ⟨"wait","down",6,1,some 1⟩,⟨"repeat","down",7,2,some 2⟩]

#guard Hold.tuneRepeating trials 2 2 == some (Hold.repeating 4 3)
#guard (Hold.schedule trials).periods.accepts 3
#guard ((Hold.schedule trials).delays 3).accepts 4
#guard Hold.tuneRepeating (trials ++ [⟨"late","down",7,1,some 1⟩]) 2 2 == none
end ControlsExamples.FitASharedDelayAndPeriodTogether
```

`Hold.tuneRepeating` returns one repeating rule shared by every key in the list. It chooses the feasible period closest to the requested period, then the closest delay for that period. Use separate calls for groups that need different settings. Use `Hold.tune` to preserve disabled repeats.

## Constrain a repeating event by its deadlines
%%%
tag := "controls-constrain-a-repeating-event-by-its-deadlines"
%%%

Use `Cadence.Schedule` for any sequence with a positive initial delay and a fixed positive period. Event zero occurs at the delay. Event `i` occurs at `delay + i * period`. Each bound specifies an ID, an event index and a tick. Here the first pulse must occur after tick 2 and by tick 4. The third must occur by tick 10.

Import `Gamelib.Time.Cadence`.

```lean
namespace ControlsExamples.ConstrainARepeatingEventByItsDeadlines
open Gamelib

def pulses : Cadence.Schedule String where
  after := [⟨"intro",0,2⟩]
  byTick := [⟨"start",0,4⟩,⟨"finish",2,10⟩]

#guard pulses.fit 4 5 == some (4,3)
#guard !pulses.periods.accepts 4
#guard (pulses.delays 3).accepts 3
end ControlsExamples.ConstrainARepeatingEventByItsDeadlines
```

`Schedule.periods_iff` proves that a period belongs to the computed range exactly when some delay satisfies every bound. `Schedule.delays_iff` gives the corresponding guarantee for a fixed period. The calculation pairs each lower bound, including the positive delay requirement, with each upper bound. It needs no search horizon.

If no pair of settings works, use `Band.conflict pulses.periodLimits` to identify incompatible ranges. Each row carries a lower and an upper bound ID. A missing lower ID denotes the positive delay requirement. The two rows can involve up to four bounds.

## Wait for a second tap
%%%
tag := "controls-wait-for-a-second-tap"
%%%

A single tap selects an item. A double tap opens it without first selecting it. Give the item button three ticks to receive a second tap. Let the back button respond immediately.

Import `Gamelib.Interaction.DoubleTap.Replay`.

```lean
namespace ControlsExamples.WaitForASecondTap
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
end ControlsExamples.WaitForASecondTap
```

`DoubleTap.system` takes the same raw input as `Hold.system`. The first argument sets each key's hold and repeat timing. The second sets the inclusive gap between *release* times for two short presses on the same key. Use `none` for immediate singles or `some 0` to pair only releases on the same tick. Holds and repeats pass through without consuming a pending tap.

After a first release at tick `t` with gap `n`, the single becomes due at `t + n + 1`. A second tap before that deadline consumes both taps and emits one double. A third starts a new pair. Send a tick through the final deadline to flush pending singles. Until then, the second component of the state lists pending deadlines and keys in first-release order.

A late update delivers singles at their original deadlines. Tied singles follow first-release order and precede other gestures due at the same time in that update. Cancellation clears pending singles and held keys, including events due since the last update. A backward timestamp rejects the step.

`DoubleTap.replay_count` proves the tap count for any accepted recording without cancellation. Count one per pending or emitted single and two per double to recover the number of taps recognized by `Hold.system`.

## Inspect pending taps for one key
%%%
tag := "controls-inspect-pending-taps-for-one-key"
%%%

The first dash release schedules a single at tick 4. A jump press at tick 4 delivers that single before cancellation at tick 5. Replace the jump press with a tick to preserve that update.

Import `Gamelib.Interaction.DoubleTap.Isolation`.

```lean
namespace ControlsExamples.InspectPendingTapsForOneKey
open Gamelib

def buttons := DoubleTap.system (fun (_ : String) => {delay := 6}) (fun _ => some 3)
def raw : Timeline Nat (Hold.Input String) :=
  [⟨0,.key ⟨"dash",true⟩⟩,⟨0,.key ⟨"dash",false⟩⟩,
   ⟨4,.key ⟨"jump",true⟩⟩,⟨5,.cancel⟩]

#guard (buttons.replay (raw.take 2)).any fun out =>
  out.state.2 == [⟨4,"dash"⟩] && out.signals.isEmpty
#guard (buttons.replay (raw.map (Hold.isolateInput "dash"))).any fun out =>
  out.state.2.isEmpty && out.signals == [⟨4,"dash",.single⟩]
end ControlsExamples.InspectPendingTapsForOneKey
```

`DoubleTap.isolate_replay` proves that replacing other keys' changes with ticks preserves the selected key's gesture order, timestamps, held entries and pending deadlines. Both replays reject the same backward timestamps. `DoubleTap.isolate_run` extends the result to any starting state projected with `DoubleTap.isolateState`. Both results keep the full clock, including every cancellation.

## Remove intermediate ticks from a replay
%%%
tag := "controls-remove-intermediate-ticks-from-a-replay"
%%%

A pending single is due at tick 4. The update at tick 4 delivers it before cancellation at tick 5. The earlier update at tick 1 can be removed.

Import `Gamelib.Interaction.DoubleTap.Recording`.

```lean
namespace ControlsExamples.RemoveIntermediateTicksFromAReplay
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

def keys := Hold.system (fun (_ : String) => {delay := 6})
#guard Hold.compact raw == DoubleTap.compact raw
#guard (keys.replay (Hold.compact raw)).any fun out => out.signals == [⟨0,"dash",.tap⟩]
#guard (keys.replay (Hold.compact (Hold.press "dash" 3 2))).isNone

example : Hold.compact (Hold.compact raw) = Hold.compact raw :=
  Hold.compact_idem raw
end ControlsExamples.RemoveIntermediateTicksFromAReplay
```

{name Gamelib.Hold.compact}`Hold.compact` and `DoubleTap.compact` produce the same recording. The hold controller reports the release at tick 0. The double-tap controller waits until tick 4 for a partner. Removing the update at tick 4 would let cancellation discard the pending single.

The compactor drops a tick when its timestamp falls between the current clock and the next update, including either endpoint, and that update does not cancel input. It keeps the final tick and the last tick before each cancellation. For replay from a saved state `s`, use `Hold.compactFrom s.now` or `DoubleTap.compactFrom s.1.now`.

{name Gamelib.Hold.compactFrom_filter_nonTick}`Hold.compactFrom_filter_nonTick` proves that key changes and cancellations retain their order and repetitions. {name Gamelib.Hold.compactFrom_idem}`Hold.compactFrom_idem` proves that another pass with the same starting clock leaves the recording unchanged.

`replay_compact` and `compactFrom_eq` prove equality of the entire replay result, including rejection of backward timestamps. A signal can reach the caller on a later update with its original timestamp. Keep the original recording when testing delivery on a particular frame.

## Fit a double-tap gap and a single-tap deadline
%%%
tag := "controls-fit-a-double-tap-gap-and-a-single-tap-deadline"
%%%

A dash should trigger on two releases three ticks apart. Releases five ticks apart should stay separate. Players should wait at most four ticks for a single. These requirements leave one choice for dash.

Import `Gamelib.Interaction.DoubleTapTuning.Indexed`.

```lean
namespace ControlsExamples.FitADoubleTapGapAndASingleTapDeadline
open Gamelib

def trials : List (DoubleTap.Trial String String) :=
  [⟨"fast","dash",.pair 3⟩,⟨"slow","dash",.separate 5⟩,
   ⟨"response","dash",.singleWithin 4⟩,⟨"instant","menu",.singleAt 0⟩]

def current (_ : String) := some 6

#guard DoubleTap.gapForLatency 0 == none
#guard DoubleTap.gapForLatency 1 == some 0
#guard (DoubleTap.firstFailedTrial? current trials).map DoubleTap.Trial.id == some "slow"

private def checkResult1 : Bool :=
  match DoubleTap.tuneIndexed current trials with
    | .ok gap => gap "dash" == some 3 && gap "menu" == none && gap "jump" == some 6 &&
        (DoubleTap.firstFailedTrial? gap trials).isNone
    | .error _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match DoubleTap.tune current (⟨"faster","dash",.singleWithin 3⟩ :: trials) with
    | .error (a,b) => [a.id,b.id].contains "fast" && [a.id,b.id].contains "faster"
    | .ok _ => false
#guard checkResult2

example (gap : String → Option Nat) (rows : List (DoubleTap.Trial String String)) :
    DoubleTap.tuneIndexed gap rows = DoubleTap.tune gap rows :=
  DoubleTap.tuneIndexed_eq gap rows
end ControlsExamples.FitADoubleTapGapAndASingleTapDeadline
```

Use `firstFailedTrial?` to check settings in trial order. The six-tick gap pairs releases five ticks apart, so the first failure is `slow`. The four-tick deadline also fails. `tune_passes` proves that a successful fit passes every supplied trial.

`DoubleTap.tune` minimizes the change in single-tap latency independently for each key. Latency is zero for `none` and `n + 1` ticks for `some n`. Use `singleWithin t` for a maximum delay and `singleAt t` for an exact delay from release. Pairing releases three ticks apart requires at least four ticks of latency. A three-tick deadline conflicts with that pair even if every other trial is removed.

`DoubleTap.tuneIndexed` groups trials by key and checks keys in order of first appearance. Jump has no trials, so it keeps its six-tick gap. `DoubleTap.tuneIndexed_eq` proves that the indexed version returns the same gap function or the same two conflicting trials.

`tune_spec` proves optimality or identifies two incompatible trials for the same key. `replay_pair` and `replay_single` prove the event times for isolated zero-duration taps starting at tick zero.

## Choose which taps form a double
%%%
tag := "controls-choose-which-taps-form-a-double"
%%%

Four taps arrive on the same key at ticks 0, 3, 5 and 5. The first should stay single, the middle two should pair, and the last should start a new single. The gap must be less than three ticks and at least two ticks.

Import `Gamelib.Interaction.DoubleTapTuning`.

```lean
namespace ControlsExamples.ChooseWhichTapsFormADouble
open Gamelib Gamelib.DoubleTap

def groups : List (Group String) :=
  [{id := "first", delay := 0},
   {id := "middle", delay := 3, second := some 2},
   {id := "last", delay := 0}]

def trials := Group.trialsFor "dash" groups

#guard trials == [⟨"first","dash",.separate 3⟩,⟨"middle","dash",.pair 2⟩]
private def checkResult1 : Bool :=
  match tune (fun _ => some 6) trials with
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
#guard checkResult1
end ControlsExamples.ChooseWhichTapsFormADouble
```

Each `delay` measures ticks from the previous group's last release, starting at the recording's initial tick. Set `second := some d` for a double with releases `d` ticks apart. After a double, the very next tap can start a group on that same tick. The final single imposes no constraint on the gap.

Combine recordings by appending their trial lists. Give each group a distinct ID so a conflict points to the two groups involved.

`Group.forecast` computes the signal times and final state for the requested grouping. A single fires at its release time plus the latency. A double fires on the second release. The final tick clears pending singles. An incompatible gap can produce a different grouping, so use the fitted gap when forecasting.

`Group.forecast_iff` proves that the controller matches the forecast exactly when the trials hold. `Group.tune_forecast` gives this guarantee for any successful fit that includes the trials. The proofs cover any number of zero-duration taps on one key starting from an idle controller.

## Check press durations against a tap sequence
%%%
tag := "controls-check-press-durations-against-a-tap-sequence"
%%%

A single tap ends at tick 3. The next press starts at tick 5 and ends at tick 8. The first single comes due at tick 7, while the key is down. The next update delivers that single with timestamp 7. The releases at ticks 8 and 10 form a double.

Import `Gamelib.Interaction.DoubleTapTuning`.

```lean
namespace ControlsExamples.CheckPressDurationsAgainstATapSequence
open Gamelib Gamelib.DoubleTap

def groups : List (Group String) :=
  [{id := "first", delay := 3}, {id := "pair", delay := 5, second := some 2}]
def lengths (id : String) : Group.Durations :=
  if id == "first" then {first := 3} else {first := 3, second := 2}
def hold (_ : String) : Hold := {delay := 4}
def gap (_ : String) := some 3

private def checkResult1 : Bool :=
  match Group.recording hold gap "dash" lengths groups 0 with
    | .error _ => false
    | .ok raw =>
      ((DoubleTap.system hold gap).replay raw).any fun out =>
        out.signals.map (fun e => (e.atTime,e.event.2)) == [(7,.single),(10,.double)]
#guard checkResult1

private def checkResult2 : Bool :=
  match Group.recording hold gap "dash" (fun _ => ⟨1,3⟩) groups 0 with
    | .error (stroke,.overlap) => stroke.id == "pair" && stroke.second
    | _ => false
#guard checkResult2
end ControlsExamples.CheckPressDurationsAgainstATapSequence
```

`Group.recording` keeps the release times fixed and moves each press earlier by its duration. Each press must start at or after the previous release, or at or after the initial tick for the first press. A press may begin on the same tick as the preceding release. If a duration exceeds the available interval, the first error is `.overlap`. Otherwise a duration at least as long as the hold delay gives `.hold`. Use `Hold.system` or `DoubleTap.system` directly for recordings that intentionally contain holds.

`Group.Stroke.record_spec` identifies the first invalid press. A successful recording checks the press durations only. `Group.recording_eq` proves that the resulting single-key replay preserves all signals and the final state of the zero-duration version. `Group.recording_iff` proves that this replay matches the forecast exactly when the release trials hold.

## Replay overlapping keys
%%%
tag := "controls-replay-overlapping-keys"
%%%

Two buttons can be down at once. Here the player presses both at tick zero, releases jump at tick 2 and releases dash at tick 4. Both singles fall due at tick 6. Jump fires first because its release entered the pending list first.

Import `Gamelib.Interaction.DoubleTapTracks.Replay`.

```lean
namespace ControlsExamples.ReplayOverlappingKeys
open Gamelib Gamelib.DoubleTap

def hold (_ : String) : Hold := {delay := 5}
def gap (key : String) := if key == "jump" then some 3 else some 1

def tracks : List (KeyTrack String Nat) :=
  [{key := "dash", groups := [{id := 0, delay := 4}], durations := fun _ => ⟨4,0⟩},
   {key := "jump", groups := [{id := 1, delay := 2}], durations := fun _ => ⟨2,0⟩}]

private def checkResult1 : Bool :=
  match KeyTrack.audit hold gap tracks with
    | .ok none => true
    | _ => false
#guard checkResult1

def jump : Output String := ⟨6,"jump",.single⟩
def dash : Output String := ⟨6,"dash",.single⟩

private def checkResult2 : Bool :=
  match KeyTrack.compare hold gap tracks [dash,jump] with
    | .ok (some d) => d.index == 0 && d.expected == some dash && d.actual == some jump
    | _ => false
#guard checkResult2
end ControlsExamples.ReplayOverlappingKeys
```

Use one track per key. The optional `start` offsets the entire track. Durations default to zero. `KeyTrack.combine` rejects a duplicate key or an invalid press in declaration order. It sorts raw inputs by tick, retaining each track's final tick. Simultaneous inputs keep track order and their order within the track. `KeyTrack.play` runs this sequence through one controller.

Pass `KeyTrack.trials tracks` to `DoubleTap.tune` to fit all keys. Use `audit` to compare each key's timestamps and gestures to its forecast. It reports the first failing track in declaration order and the first difference within that key. Use `compare` to require a specific order across keys. Both return `.ok none` on a match. `TraceDiff.find_spec` proves that all events before the zero-based difference index match. A missing expected or actual event means that side ended first.

## Fit and verify overlapping keys
%%%
tag := "controls-fit-and-verify-overlapping-keys"
%%%

Use `KeyTrack.fit` to choose gaps that reproduce each key’s forecast in a combined replay. The dash releases below are three ticks apart, so pairing them requires a single-tap latency of at least four ticks. Jump must respond immediately.

Import `Gamelib.Interaction.DoubleTapTracks.Indexed`.

```lean
namespace ControlsExamples.FitAndVerifyOverlappingKeys
open Gamelib Gamelib.DoubleTap

def tracks : List (KeyTrack String String) :=
  [{key := "dash", groups := [{id := "double", delay := 1, second := some 3}]},
   {key := "jump", groups := [{id := "jump", delay := 2}]}]

def hold (_ : String) : Hold := {delay := 5}
def old (_ : String) := some 1

private def checkResult1 : Bool :=
  match KeyTrack.fitIndexed hold old tracks [⟨"instant","jump",.singleAt 0⟩] with
    | .ok next => next "dash" == some 3 && next "jump" == none && next "menu" == old "menu"
    | .error _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match KeyTrack.fit hold old tracks [⟨"fast","dash",.singleWithin 3⟩] with
    | .error (.conflict a b) => [a.id,b.id].contains "double" && [a.id,b.id].contains "fast"
    | _ => false
#guard checkResult2

def duplicateRejected : Bool :=
  match KeyTrack.fitIndexed hold old (tracks ++ tracks) [] with
  | .error (.recording (.duplicate key)) => key == "dash"
  | _ => false

#guard duplicateRejected

example (config : String → Hold) (gap : String → Option Nat)
    (rows : List (KeyTrack String String)) (extra : List (Trial String String)) :
    KeyTrack.fitIndexed config gap rows extra = KeyTrack.fit config gap rows extra :=
  KeyTrack.fitIndexed_eq config gap rows extra
end ControlsExamples.FitAndVerifyOverlappingKeys
```

Pass `[]` when there are no extra requirements. `fit` checks timing conflicts first, then recording errors such as duplicate keys and overlapping presses on the same key. A `.conflict` identifies two requirements that no setting can satisfy. A `.recording` error identifies the duplicate key or rejected stroke.

For many tracks, use `KeyTrack.fitIndexed`. It checks for duplicate keys with a hash set and validates each recording in track order without running the combined replay. The repeated track list fails on the second dash track. `KeyTrack.fitIndexed_eq` proves that the fitted gaps and the first error agree with `KeyTrack.fit`.

`KeyTrack.fit_exists_iff` gives the two conditions for success. The tracks must form a valid recording with distinct keys, and some assignment of gaps must meet every timing requirement. `KeyTrack.fit_iff` proves that the chosen gaps minimize the latency change for each key and reproduce the forecasts in the combined replay.

`KeyTrack.play_track` proves that each track meeting its own timing requirements produces its predicted events, even if another track misses its target. If every trial fits, `KeyTrack.audit_eq_of_fits` rules out discrepancies. Duplicate keys and invalid strokes still produce the same errors as `combine`. You can use this guarantee with gaps you chose yourself.

Import `Gamelib.Interaction.DoubleTapTracks.Isolation`.

```lean
namespace ControlsExamples.CheckChosenGaps
open Gamelib Gamelib.DoubleTap

example (hold : String → Hold) (gap : String → Option Nat)
    (tracks : List (KeyTrack String Nat))
    (fits : ∀ r ∈ KeyTrack.trials tracks, r.want.fits (gap r.key))
    (valid : ∃ raw, KeyTrack.combine hold gap tracks = .ok raw) :
    KeyTrack.audit hold gap tracks = .ok none := by
  obtain ⟨raw, merged⟩ := valid
  rw [KeyTrack.audit_eq_of_fits hold gap tracks fits, merged]
  rfl

end ControlsExamples.CheckChosenGaps
```

Compiled `fit` checks the strokes directly and skips sorting and replay. Lean proves that this returns the same result as the full check and that `fit` cannot return `.mismatch`. Use `KeyTrack.audit` to diagnose a manually chosen gap and `KeyTrack.compare` to check the order of different keys' events at the same tick.

## Buffer an action until it becomes available
%%%
tag := "controls-buffer-an-action-until-it-becomes-available"
%%%

A player presses jump two ticks before landing. The action can wait for two ticks. At the landing tick the game accepts it, starts the next jump and emits the execution time.

Import `Gamelib.Interaction.Buffer`.

```lean
namespace ControlsExamples.BufferAnActionUntilItBecomesAvailable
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
end ControlsExamples.BufferAnActionUntilItBecomesAvailable
```

The game receives the time of each attempt. Returning `none` leaves the action blocked. Supply an inclusive lifetime per action and a maximum number of waiting requests. Each `.submit` or `.tick` does three things in order.

1. Report requests past their deadlines as `.expired`. The deadline is the submission time plus the action's lifetime.
2. Try requests in arrival order, including the new submission. Execute the first one the game accepts. Older blocked requests stay in the queue.
3. Keep the oldest remaining requests up to capacity. Report the excess as `.overflow`. Capacity zero still allows immediate execution.

Each input allows at most one execution. Equal timestamps follow input order. A backward timestamp rejects the step. Send ticks when the game should retry blocked actions. Skipping directly from tick 8 to tick 11 in the example misses the opportunity at tick 10. Use `.cancel` on a context change to report all pending requests as `.cancelled` without attempting them.

Each report contains the original timed request, the decision time and the outcome. `InputBuffer.select_spec` proves that all requests skipped before the chosen action were blocked. `dispatch_timing` checks the capacity and deadlines. `replay_correct` accounts for all request occurrences, including duplicates, across reports and the final queue. It also proves that replaying `out.signals.filterMap InputBuffer.Report.action?` reproduces the game state and the events in `out.signals.flatMap InputBuffer.Report.signals`.

## Tune a buffer without changing a replay
%%%
tag := "controls-tune-a-buffer-without-changing-a-replay"
%%%

A jump request waits from tick 0 through tick 2. At tick 4 the game reports that the request expired. The recording establishes a minimum lifetime of 2 and an exclusive upper bound of 4. A second request overflowed at tick 1, so capacity must stay at one.

Import `Gamelib.Interaction.BufferTuning.Indexed`.

```lean
namespace ControlsExamples.TuneABufferWithoutChangingAReplay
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

private def checkResult1 : Bool :=
  baseline.any fun b => dashWait.any fun d =>
    let target := fun a => if a == "jump" then 8 else if a == "dash" then 0 else 6
    match InputBuffer.Bounds.tuneIndexed [("base",b),("dash",d)] target 4 with
    | .ok (times,size) =>
      times "jump" == 3 && times "dash" == 2 && times "sprint" == 6 && size == 1
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  baseline.any fun b => lateJump.any fun j =>
    match InputBuffer.Bounds.tune [("base",b),("late",j)] (fun _ => 2) 1 with
    | .error (.lifetime "jump",a,c) =>
      a.output == "late" && a.first == 4 && c.output == "base" && c.stop == some 4
    | _ => false
#guard checkResult2

example (profiles : List (String × InputBuffer.Bounds String)) (times : String → Nat) (size : Nat) :
    InputBuffer.Bounds.tuneIndexed profiles times size = InputBuffer.Bounds.tune profiles times size :=
  InputBuffer.Bounds.tuneIndexed_eq profiles times size
end ControlsExamples.TuneABufferWithoutChangingAReplay
```

`profile` processes the reference inputs once. It returns `none` for a backward timestamp. For valid recordings, `Bounds.accepts` checks a candidate lifetime function and capacity together. Use `forAction` to inspect one action. An action that never appeared has the full range. A cancellation clears pending requests without testing their age.

`profile_spec` characterizes equality of the entire `recordFrom` trace. It includes the queue, game state and reports after every input. Two settings can reach the same final game state while producing different intermediate queues. `profile_replay` proves that accepted settings also preserve the final replay result. These guarantees apply to the supplied recording.

Use `Bounds.combine` to intersect profiles for several recordings. For each range, `first` is inclusive and `stop` is exclusive. Check a proposed configuration with `accepts` because profiles from different settings can conflict. If any configuration works, `Bounds.minimum` proves that the smallest capacity and all smallest lifetimes work together.

## Resolve conflicts between buffer recordings
%%%
tag := "controls-resolve-conflicts-between-buffer-recordings"
%%%

Pass labeled profiles to `InputBuffer.Bounds.tune` with the current lifetime function and capacity. In the {ref "controls-tune-a-buffer-without-changing-a-replay"}[buffer example], the base recording permits a jump lifetime of 2 or 3 ticks. The dash recording requires at least 2 ticks for a dash. Starting at 8 and 0 respectively gives 3 and 2. Capacity drops from 4 to 1 to preserve the overflow.

For many hashable actions, use `InputBuffer.Bounds.tuneIndexed`. It checks capacity first, then action lifetimes in order of first occurrence across the profiles. An unconstrained action keeps its current lifetime, so sprint stays at 6 ticks. `Bounds.tuneIndexed_eq` proves that both methods return the same settings or the same first conflict.

The late jump recording requires at least 4 ticks, while the base recording requires fewer than 4. The error contains the affected setting and both incompatible ranges. Read each range's `output` for the recording label. Use distinct labels to tell the sources apart. A capacity conflict returns `.capacity` in place of `.lifetime action`.

`Bounds.tune_spec` proves that a successful result satisfies every supplied profile and minimizes the absolute change to each setting independently. A conflict rules out every configuration. For other independent natural-number settings, `Band.fit` takes a list of key and range pairs and a function giving the current value for each key.

Use `Band.fitIndexed` for many hashable keys. It groups the restrictions, computes one range per key and stores the fitted values. A query for an absent key calls your target function directly. `Band.fitIndexed_eq` proves agreement with `Band.fit` for every setting and for the first reported conflict. Keys follow their first occurrence in the input.

Import `Gamelib.Logic.Bands.Repair`.

```lean
namespace ControlsExamples.FitLifetimes
open Gamelib

def limits : List (String × Band Unit) :=
  [("jump",⟨"base",2,some 4,()⟩),("dash",⟨"dash",2,none,()⟩)]
def current (key : String) := if key == "jump" then 8 else 0

private def fitted : Bool :=
  match Band.fitIndexed limits current with
  | .ok values => values "jump" == 3 && values "dash" == 2 && values "other" == 0
  | .error _ => false
#guard fitted

def shortDash := limits ++ [("dash",⟨"expire",0,some 2,()⟩)]
def longDash := shortDash ++ [("dash",⟨"extend",5,none,()⟩)]
def combined := longDash ++ [("jump",⟨"late",4,none,()⟩)]

#guard Band.singleRemovals limits == []
#guard Band.singleRemovals shortDash == [1,2]
#guard Band.singleRemovals longDash == [2]
#guard Band.singleRemovals combined == []

private def jumpConflict : Bool :=
  [Band.fit combined current, Band.fitIndexed combined current].all fun result =>
    match result with
    | .error (key,a,b) => key == "jump" && a.label == "late" && b.label == "base"
    | .ok _ => false

#guard jumpConflict

#guard (Band.firstConflict? limits).isNone
private def dashConflict : Bool :=
  (Band.firstConflict? combined).any fun (i,key,a,b) =>
    i == 2 && key == "dash" && a.label == "dash" && a.first == 2 &&
      b.label == "expire" && b.stop == some 2

#guard dashConflict

example {i : Nat} {key : String} {a b : Band Unit}
    (hit : Band.firstConflict? combined = some (i,key,a,b)) (ticks : Nat) :
    ¬ (a.accepts ticks ∧ b.accepts ticks) :=
  (Band.firstConflict?_witness combined hit).2 ticks

example (i : Nat) (hit : i ∈ Band.singleRemovals longDash) :
    Band.Feasible (longDash.eraseIdx i) :=
  ((Band.mem_singleRemovals_iff longDash i).mp hit).2
end ControlsExamples.FitLifetimes
```

`Band.fit` and `Band.fitIndexed` report jump because it appears first and has incompatible limits. To find the first row that makes a setting impossible, use `Band.firstConflict?`. Row 2 (counting from zero) requires a dash lifetime below 2 ticks. Row 1 already requires at least 2. The reported pair excludes the later five-tick minimum. {name Gamelib.Band.firstConflict?_spec}`Band.firstConflict?_spec` proves that the earlier rows admit a solution and adding this row rules out every solution. {name Gamelib.Band.firstConflict?_witness}`Band.firstConflict?_witness` shows that the pair contains this row and that no value satisfies both limits.

Use {name Gamelib.Band.singleRemovals}`Band.singleRemovals` to find each row whose removal would restore a solution for all keys. The indices start at zero and appear in ascending order. In `shortDash`, removing either row 1 or row 2 works. After the five-tick minimum, only removing row 2 works. Once jump also conflicts, no single removal suffices.

You also get an empty list when the original constraints already admit a solution, as in `limits`. Check `Band.firstConflict?` to tell the two cases apart. {name Gamelib.Band.mem_singleRemovals_iff}`Band.mem_singleRemovals_iff` gives the exact conditions for an index to appear.

When no single deletion works, choose which rows to keep. Start by counting each row once, then mark deadlines that must hold.

Import `Gamelib.Logic.Bands.Priority`.

```lean
namespace ControlsExamples.RequiredLifetimes
open Gamelib

def combined : List (String × Band Unit) :=
  [("jump",⟨"base",2,some 4,()⟩), ("dash",⟨"dash",2,none,()⟩),
   ("dash",⟨"expire",0,some 2,()⟩), ("dash",⟨"extend",5,none,()⟩),
   ("jump",⟨"late",4,none,()⟩)]

#guard (Band.bestSettings combined).runMany ["jump","dash","other","jump"] == [2,5,0,2]
#guard Band.minimumRemovals combined == [2,4]
#guard Band.rejectedIndices combined (fun _ => 5) == [0,2]

example (values : String → Nat) :
    (Band.minimumRemovals combined).length ≤ (Band.rejectedIndices combined values).length :=
  Band.minimumRemovals_le combined values

#guard (Band.maximumFeasible combined).map (·.2.label) == ["base","dash","extend"]

example : Band.maximumFeasible combined = eraseIndices combined (Band.minimumRemovals combined) :=
  Band.maximumFeasible_eq combined

example : Band.Feasible (Band.maximumFeasible combined) :=
  Band.maximumFeasible_feasible combined

example {kept : List (String × Band Unit)} (sub : kept.Sublist combined) (ok : Band.Feasible kept) :
    kept.length ≤ (Band.maximumFeasible combined).length :=
  Band.maximumFeasible_longest combined sub ok

def required := eraseIndices combined [0,1,3]
def preferences := Band.maximumFeasible combined ++ [("dash",⟨"grace",1,none,()⟩)]

private def preserveDeadlines : Bool :=
  match Band.fitRequired required preferences with
  | .ok values => values.runMany ["jump","dash"] == [4,1] &&
      Band.rejectedIndices preferences values.run == [0,1,2]
  | .error _ => false

#guard preserveDeadlines

private def conflictLabels {A : Type} (result : Except (String × Band Unit × Band Unit) A) :=
  match result with
  | .error (key,a,b) => some (key,a.label,b.label)
  | .ok _ => none

#guard conflictLabels (Band.fitRequired combined preferences) == some ("jump","late","base")
#guard conflictLabels (Band.fitRequired combined preferences) ==
  conflictLabels (Band.fitIndexed combined (fun _ => 0))
end ControlsExamples.RequiredLifetimes
```

{name Gamelib.Band.bestSettings}`Band.bestSettings` caches the smallest value per key that satisfies the most rows. A five-tick dash meets both minimums. Jump can satisfy either recording, so the tie goes to two ticks. {name Gamelib.Memoized.runMany}`Memoized.runMany` preserves the order and duplicates in a batch of queries. The unlisted key `other` gets zero.

{name Gamelib.Band.minimumRemovals}`Band.minimumRemovals` rejects rows 2 and 4. Setting both lifetimes to five ticks rejects rows 0 and 2 instead. {name Gamelib.Band.minimumRemovals_le}`Band.minimumRemovals_le` proves that no settings reject fewer rows. Each restriction costs one, even when several come from the same recording.

{name Gamelib.Band.maximumFeasible}`Band.maximumFeasible` keeps `base`, `dash` and `extend` in order. Apply {name Gamelib.eraseIndices}`eraseIndices` once to the original positions for the same result. Removing row 2 first would shift row 4 to position 3. The last two proofs show that these rows can hold together and no longer feasible sublist exists.

To protect `expire` and `late`, pass them to {name Gamelib.Band.fitRequired}`Band.fitRequired` as requirements. Jump must last at least four ticks. Dash must expire before two ticks. A one-tick dash meets `grace` and rejects rows 0, 1 and 2 of `preferences`. {name Gamelib.Band.fitRequired_spec}`Band.fitRequired_spec` guarantees the fewest optional rejections among legal settings.

If some preferences matter more than others, give each one a point value.

Import `Gamelib.Logic.Bands.WeightedFit`.

```lean
namespace ControlsExamples.WeightedLifetimes
open Gamelib

def required : List (String × Band Unit) :=
  [("jump",⟨"late",4,none,()⟩), ("dash",⟨"expire",0,some 2,()⟩)]
def dashTrials : List (String × Band Nat) :=
  [("dash",⟨"turn",0,some 1,1⟩), ("dash",⟨"stop",0,some 1,1⟩),
   ("dash",⟨"dodge",1,some 2,3⟩), ("dash",⟨"extend",2,none,10⟩)]

def tiedTrials := dashTrials ++ [("dash",⟨"brake",0,some 1,1⟩), ("jump",⟨"extra",7,none,0⟩)]

#guard (Band.fitWeighted (fun _ => 1) required dashTrials).toOption.any fun result =>
  result.runMany ["jump","dash"] == [4,0] && Band.satisfiedWeight id dashTrials result.run == 2

private def scores : Bool := Id.run do
  let .ok prepared := Band.prepareWeighted (id : Nat → Nat) required | return false
  let [first,tied] := prepared.runMany [dashTrials,tiedTrials] | return false
  return first.runMany ["jump","dash"] == [4,1] && tied.runMany ["jump","dash"] == [4,0] &&
    Band.satisfiedWeight id dashTrials first.run == 3 && Band.satisfiedWeight id tiedTrials tied.run == 3

#guard scores
#guard Band.satisfiedWeight id tiedTrials (fun key => if key == "jump" then 7 else 1) == 3

example (result : Memoized String Nat) :
    Band.fitWeighted id required.reverse tiedTrials.reverse = .ok result ↔
      Band.fitWeighted id required tiedTrials = .ok result :=
  Band.fitWeighted_perm id (List.reverse_perm required) (List.reverse_perm tiedTrials) result

def incompatible := required ++ [("dash",⟨"extend",5,none,()⟩), ("jump",⟨"base",2,some 4,()⟩)]

private def conflict (rows : List (String × Band Unit)) :=
  match Band.fitWeighted id rows dashTrials with
  | .error (key,a,b) => some (key,a.label,b.label)
  | .ok _ => none

#guard conflict incompatible == some ("jump","late","base")
#guard conflict (incompatible.drop 1 ++ incompatible.take 1) == some ("dash","extend","expire")

example {O : Type} (weight : O → Nat) (rows : List (String × Band O))
    (bad : String × Band Unit × Band Unit) :
    Band.fitWeighted weight incompatible rows = .error bad ↔
      Band.feasibleRangesIndexed incompatible = .error bad :=
  Band.fitWeighted_error_iff weight incompatible rows bad
end ControlsExamples.WeightedLifetimes
```

For `dashTrials`, each row stores its point value in `output`. With unit weights, a zero-tick dash wins by satisfying `turn` and `stop`. Using the point values instead gives a one-tick dash that satisfies `dodge` for three points. The ten-point `extend` trial needs at least two ticks, which `expire` forbids.

Use {name Gamelib.Band.prepareWeighted}`Band.prepareWeighted` to check the required rows once. Here `id` reads each optional row’s point value. The call to `prepared.runMany` fits `dashTrials` and `tiedTrials` in that order. {name Gamelib.Band.prepareWeighted_ok}`Band.prepareWeighted_ok` proves that each result agrees with a separate call to {name Gamelib.Band.fitWeighted}`Band.fitWeighted`.

{name Gamelib.Band.satisfiedWeight}`Band.satisfiedWeight` sums the points for satisfied optional rows. {name Gamelib.Band.fitWeighted_spec}`Band.fitWeighted_spec` proves that a successful fit meets every requirement and achieves the highest possible score under those requirements.

Adding `brake` brings a zero-tick dash up to three points, tying a one-tick dash. The seven-tick jump preference has zero weight. {name Gamelib.Band.fitWeighted_le_of_eq}`Band.fitWeighted_le_of_eq` shows that the fitter picks the smallest value for each key among all legal settings with the best score. Here it picks four ticks for jump and zero for dash.

{name Gamelib.Band.fitWeighted_perm}`Band.fitWeighted_perm` preserves the entire successful result when you reorder either list or both.

Adding `extend` and `base` makes both keys infeasible. The fitter checks keys in order of first appearance, so it reports the jump conflict even though dash becomes infeasible sooner. {name Gamelib.Band.fitWeighted_error_iff}`Band.fitWeighted_error_iff` proves that the error matches the required range check for any optional rows and weights. The compiled fitter skips optional scoring when this check fails. Moving the first row of `incompatible` to the end puts dash first, so the fitter reports `extend` and `expire` instead.

## Show legal settings before the player chooses a value
%%%
tag := "controls-show-legal-settings"
%%%

A jump buffer must last at least two ticks and expire before tick five. A dash buffer needs at least one tick. Read the ranges before choosing a default or setting the endpoints of a slider.

Import `Gamelib.Logic.Bands.Indexed`.

```lean
namespace ControlsExamples.BufferRanges
open Gamelib

def rules : List (String × Band Unit) :=
  [("jump",⟨"early press",2,none,()⟩),
   ("dash",⟨"minimum",1,none,()⟩),
   ("jump",⟨"expired press",0,some 5,()⟩)]

def choices := Band.feasibleRangesIndexed rules
def endpoints := choices.toOption.map fun ranges =>
  ranges.map fun (entry : String × Band Unit) =>
    (entry.1,entry.2.first,entry.2.stop)

#guard endpoints == some [("jump",2,some 5),("dash",1,none)]

def conflict := Band.feasibleRanges (rules ++ [("jump",⟨"late press",5,none,()⟩)])
private def reportsConflict : Bool :=
  match conflict with
  | .error (key,a,b) => key == "jump" && a.label == "late press" && b.label == "expired press"
  | .ok _ => false
#guard reportsConflict
end ControlsExamples.BufferRanges
```

The jump slider can offer 2, 3 and 4. The dash rules supply no upper bound. Choose a display limit if the control needs one. The output lists each constrained key once, in order of first appearance. An empty input gives an empty list.

Use `Band.feasibleRanges` for keys with decidable equality. For many hashable keys, `Band.feasibleRangesIndexed` groups the rows once. Both return the same ranges or the same conflicting key and pair of rules. By `Band.feasibleRanges_spec`, each range contains its lower endpoint and accepts exactly the values that satisfy all rules for that key. Use `Band.closest?` on a returned range to preview several candidate values. By `Band.fit_ranges_eq`, looking up the range and choosing its closest value gives the same result as `Band.fit`. Keep the target value for a key with no range.

## Check overlapping key chords
%%%
tag := "controls-chords"
%%%

Use Space to dodge and Shift+Space to roll. If the dodge rule checks only Space, both rows claim Shift+Space. Forbid Shift on the dodge row to separate the two moves.

Import `Gamelib.Interaction.Chord`.

```lean
namespace ControlsExamples.Chords
open Gamelib Gamelib.Keymap

def space : Chord String := { trigger := "Space" }
def roll : Chord String := { space with required := ["Shift"] }
def dodge : Chord String := { space with forbidden := ["Shift"] }

def controls (first : Chord String) :=
  Chord.binding [⟨["field"],first,"dodge"⟩,⟨["field"],roll,"roll"⟩]

#guard space.overlap? roll == some ("Space",["Shift"])
#guard (controls space).resolve "field" ("Space",["Shift"]) == none
#guard dodge.overlap? roll == none

def keys : Timeline Nat (KeyChange String) :=
  [⟨4,"Shift",true⟩, ⟨4,"Space",true⟩, ⟨5,"Space",true⟩,
   ⟨6,"Shift",false⟩, ⟨6,"Space",false⟩, ⟨7,"Space",true⟩]

def moves := (Chord.edges keys).filterMap fun row =>
  (controls dodge).resolve "field" (row.1.key,row.2)

#guard moves == ["roll","dodge"]
end ControlsExamples.Chords
```

At tick 4, Shift precedes Space in the recording. At tick 5, the repeated key-down adds no move. After releasing both keys, the player presses Space alone at tick 7.

Use `Chord.overlap?` to get one press and held-key list that match both rows. It checks the key conditions alone. Use `Chord.compatible` to account for contexts. By `Chord.compatible_iff`, pairwise compatibility means at most one row matches each input in each context. `Chord.binding` returns `none` for zero or multiple matches, even when two rows name the same action.

`Keymap.rebind` compares keys for equality, so it can assign both `space` and `roll` in the same context. Use {ref "controls-rebind-chords"}[chord rebinding] to prevent that conflict.

## Rebind chords without losing a move
%%%
tag := "controls-rebind-chords"
%%%

The player wants Space for dodge and Shift+Space for roll. A dodge rule that ignores Shift would block the roll. Give the player two alternatives. They can restrict dodge to presses without Shift, or move roll to R.

Import `Gamelib.Interaction.Chord`.

```lean
namespace ControlsExamples.RebindChords
open Gamelib Gamelib.Keymap

def space : Chord String := { trigger := "Space" }
def plain : Chord String := { space with forbidden := ["Shift"] }
def shifted : Chord String := { space with required := ["Shift"] }
def r : Chord String := { trigger := "R" }

def moves : List (Slot String (Chord String) String) :=
  [⟨["field"],"dodge",[space,plain]⟩, ⟨["field"],"roll",[shifted,r]⟩]
def dodge : Request (Chord String) := ⟨0,space,2⟩
def roll : Request (Chord String) := ⟨1,shifted,5⟩

#guard Chord.rebind moves [] [dodge,roll] ==
  .assigned [⟨["field"],plain,"dodge"⟩,⟨["field"],shifted,"roll"⟩] [dodge] 2
#guard Chord.rebind moves [dodge] [roll] ==
  .assigned [⟨["field"],space,"dodge"⟩,⟨["field"],r,"roll"⟩] [roll] 5
#guard Chord.rebind moves [dodge,roll] [] == .impossible
end ControlsExamples.RebindChords
```

Pass locks first and preferences second. Changing dodge costs two, so the first assignment keeps roll. Locking dodge forces the change that costs five. Locking both leaves no solution.

Requests use zero-based slot indices and match the exact chord declaration, including list order and duplicate keys. An out-of-range index gives `.invalidRow`. `Chord.rows` drops choices that no fresh press can trigger, preserving each slot even if it runs out of choices.

`Chord.rebind_sound` proves minimum cost among assignments that satisfy the locks. `Chord.rebind_resolves` guarantees a playable chord for each slot and the correct action for any matching input in each listed context. The search can take exponential time as slots and preferences grow.

## Rebind controls across contexts
%%%
tag := "controls-rebind-controls-across-contexts"
%%%

A game can share a button between jump and menu confirmation because the two actions run in different contexts. Pause needs one button that works in both. Give each required control a `Keymap.Slot` with its contexts, action and allowed keys. For a second binding to the same action, add another slot.

Import `Gamelib.Interaction.Rebinding`.

```lean
namespace ControlsExamples.RebindControlsAcrossContexts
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

private def checkResult1 : Bool :=
  match rebind controls [⟨2, "A", 0⟩] keepKeys with
    | .assigned entries displaced cost =>
      let input := binding entries
      input.resolve "play" "B" == some "jump" &&
        input.resolve "menu" "B" == some "confirm" &&
        input.resolve "menu" "A" == some "pause" &&
        displaced == keepKeys && cost == 4
    | _ => false
#guard checkResult1
end ControlsExamples.RebindControlsAcrossContexts
```

Each request names a zero-based slot, key and weight. The lock moves pause to A. Jump and confirm must both move to B. Locks ignore weight. Each displaced preference adds its weight to the total. Use equal weights and one preference per saved slot to minimize the number of changes. An out-of-range request gives `.invalidRow`. An empty choice list or incompatible locks give `.impossible`.

For imported settings, `conflicts` lists ambiguous context and key pairs. Use `owners` to see the entries involved. `binding` returns no action for an unbound or ambiguous key. `missing` checks any `Binding` for slots that lack a single working key across all listed contexts. Include a context for each combination of screens that can handle input together. Keys can represent complete chords if the caller supplies a type with equality for those chords.

`rebind_sound` proves minimum penalty among assignments that satisfy all locks. `rebind_resolves` proves that each required slot gets a working key in every listed context. The solver searches combinations of keys and can take exponential time when many slots compete for the same controls.

## Reduce the number of physical controls
%%%
tag := "controls-reduce-the-number-of-physical-controls"
%%%

A player can reach Tab and Escape separately or use a shared switch. The switch opens the menu during play and closes it while the menu is visible. Each key costs one unit regardless of how many contexts use it.

Import `Gamelib.Interaction.Keymap`.

```lean
namespace ControlsExamples.ReduceTheNumberOfPhysicalControls
open Gamelib Gamelib.Keymap

def menu : Gamelib.System Bool String String where
  initial := false
  step visible action :=
    if action == (if visible then "close" else "open") then some ⟨!visible,[action]⟩ else none

def controls : List (Slot Bool String String) :=
  [⟨[false],"open",["Tab","Switch"]⟩,⟨[true],"close",["Esc","Switch"]⟩]

def available := ["Tab","Esc","Switch"]

private def checkResult1 : Bool :=
  match compact controls [] available (fun _ => 1) with
    | some (entries,keys,total) =>
      keys == ["Switch"] && total == 1 &&
        (Binding.direct.remap (binding entries) menu id keys ["open","close"]).toOption ==
          some ["Switch","Switch"]
    | none => false
#guard checkResult1

#guard (compact controls [] available (fun k => if k == "Switch" then 3 else 1)).map Prod.snd ==
  some (["Tab","Esc"],2)
#guard (compact controls [⟨0,"Tab",1⟩] ["Switch"] (fun _ => 1)).isNone
end ControlsExamples.ReduceTheNumberOfPhysicalControls
```

Pass the controls the player can reach as `available`. For a weighted layout, give less accessible keys higher costs. The result contains the entries, the distinct keys they use in availability order and the total cost. Repeating a key in the input does not increase its cost. A missing choice, an invalid lock or a conflict that prevents filling all slots gives `none`.

`compact_spec` proves minimum cost under the supplied locks. With unit costs, `compact_fewest` proves minimum key count. The search ignores keys outside the slot choices and can take exponential time in the remaining keys and slots.

`compact_resolves` proves that each slot has one allowed key that works across all its contexts. `compact_covers` extends this guarantee to every enabled action if the slots cover all reachable game states. The check treats each key as a single input. It does not measure the effort of repeated presses or simultaneous holds.

## Replay the same actions after rebinding
%%%
tag := "controls-replay-the-same-actions-after-rebinding"
%%%

Use `Binding.remap` to migrate a recorded input sequence between devices or control layouts. Supply a function that reads the current input context from the game state. The converter checks the source input and the game step, then chooses the first target key that triggers the same action. The context can change after every input.

Here the controller uses A to open and close a menu. The keyboard uses separate keys. The game state also serves as the input context, so the context function is `id`.

Import `Gamelib.Interaction.Remap`.

```lean
namespace ControlsExamples.ReplayTheSameActionsAfterRebinding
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

private def checkResult1 : Bool :=
  match pad.remap keyboard menu id ["Tab"] ["A", "A"] with
    | .error (.unavailable 2 true "close") => true
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match (keyboard.controller menu id).replay ["Tab", "Esc"] with
    | some out => !out.state && out.signals == ["open", "close"]
    | none => false
#guard checkResult2
end ControlsExamples.ReplayTheSameActionsAfterRebinding
```

Import `Gamelib.Interaction.Keymap` to combine the converter with `Keymap.binding` and `Keymap.rebind_covers`. For a recorded action sequence, use `Binding.direct` as the source. Each input must represent one action. Represent a chord as a single input if the game resolves it in one step.

Failures include the one-based input index and the state before that input. `.unmapped` identifies an unresolved source key. `.disabled` means the game rejected the source action. `.unavailable` means no listed target key triggers that action in the current context.

`Binding.remap_iff` proves that conversion succeeds exactly when a sequence over the supplied keys can replay the same actions. `Binding.remap_replay` proves that both controllers produce the same final state and ordered signals. If every enabled action at every reachable state has a declared slot in its context, `Keymap.rebind_covers` and `Binding.remap_of_covers` guarantee conversion of every accepted recording after a successful rebind. Supply `entries.map Keymap.Entry.key` as the target keys.

## Minimize effort across a replay
%%%
tag := "controls-minimize-effort-across-a-replay"
%%%

A player can advance dialogue with B or C and confirm only with A. Repeated presses of the same button are forbidden. Choose the cheaper sequence for the entire recording.

Import `Gamelib.Interaction.Remap`.

```lean
namespace ControlsExamples.MinimizeEffortAcrossAReplay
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
end ControlsExamples.MinimizeEffortAcrossAReplay
```

The first press costs 1 on B and 2 on C. Moving to A costs 5 from B and 1 from C. The minimum total is 3. A previous key of `none` marks the first press. Returning `none` from the cost function forbids that press. Here the player cannot confirm twice in a row.

`remapCheapest_spec` proves minimum cost among recordings over the supplied keys that execute the same actions in the same states. `remapCheapest_replay` proves equal final states and ordered signals. When translation fails, run `remap` to check for a rejected action or missing key. If ordinary translation succeeds, the cost function has ruled out every translation.

The cost function sees only the previous and current target keys. It cannot measure hold duration or cumulative fatigue. For a recording of length `n` and `k` target keys, the algorithm compares at most `k²` adjacent choices per step. It stores the best continuation for each choice and favors earlier keys on ties. `Assignment.cheapestPath` applies the same search to arbitrary rows of choices.

## Find actions blocked by input restrictions
%%%
tag := "controls-find-actions-blocked-by-input-restrictions"
%%%

Two buttons advance dialogue, but only one confirms. A player who cannot press the same button twice in a row can keep advancing by alternating buttons. Two consecutive confirmations expose a gap.

Import `Gamelib.Interaction.Policy`.

```lean
namespace ControlsExamples.FindActionsBlockedByInputRestrictions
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
end ControlsExamples.FindActionsBlockedByInputRestrictions
```

`transitionPolicy` checks whether each press is allowed. `effortPolicy` also charges the first press and every transition against an inclusive total budget. `canFollow_transitions` and `canFollow_effort` connect these checks to {ref "controls-minimize-effort-across-a-replay"}[minimum-cost conversion].

For other restrictions, supply a `System` whose state records the necessary input history and whose step rejects a forbidden key. Policy signals do not affect the game. The search tracks every policy state reachable by translating the prefix. It discards a source input if the game rejects it. Many possible policy states can make this search expensive.

`findPolicyGap_sound` proves that a found path is a shortest accepted source recording with no permitted translation. A cutoff rules out gaps through the supplied depth. An invalid certificate leaves the question open. With `.unreachable`, `replay_of_no_policy_gap` guarantees a translation for every accepted recording over the supplied inputs. Different recordings may need different translations of a shared prefix. This guarantee assumes the full recording is available when choosing keys.

# Live input and counterexamples
%%%
tag := "controls-live-input-and-counterexamples"
%%%

## Choose controls during live play
%%%
tag := "controls-choose-controls-during-live-play"
%%%

A recording can have several translations. During live play the controller must choose a key before it sees the next action. Use `Binding.live` to build a response game over pairs of game and input policy states.

Here A and B both advance a line. A leaves the switch interface locked, so a later confirmation could fail. B leaves both actions available.

Import `Gamelib.Interaction.Policy`.

```lean
namespace ControlsExamples.ChooseControlsDuringLivePlay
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

private def checkResult1 : Bool :=
  match live.synthesize start 0 with
    | .ready region =>
      live.reply region start "advance" == some ("B",start) &&
      live.respond region start ["advance","confirm"] == some (["B","C"],start)
    | _ => false
#guard checkResult1

-- You can also supply a state list directly.
def states := [((),false),((),true)]
def safe := live.region states

#guard live.closed states
#guard safe == [((),false)]
#guard live.reply safe ((),false) "advance" == some ("B",((),false))
#guard live.respond safe ((),false) ["advance","confirm"] == some (["B","C"],((),false))
end ControlsExamples.ChooseControlsDuringLivePlay
```

Run `synthesize` once from the initial state pair. Its limit counts input and response rounds. At depth zero this example already has a solution. Both B and C return to the initial state, so the controller can avoid the unexplored locked state indefinitely.

:::table +header
*
  * Result
  * What the search established
*
  * `.ready region`
  * Every listed, enabled input has a response that stays inside the region. The guarantee holds for recordings of any length.
*
  * `.impossible`
  * No safe invariant contains the initial state, even allowing every valid transition to an unexplored state.
*
  * `.cutoff`
  * Success depends on whether responses can continue outside the explored states. Increase the limit to investigate.
:::

`ResponseGame.synthesize_spec` proves these cases. `cutoff_not_closed` proves that a cutoff requires a transition outside the explored states. `Binding.synthesized_replay` connects a ready region to the original game and policy. Each search round considers every listed input and target key, so a large control set can be expensive.

For a ready result, pass the region, current pair and current input to `reply`. Use the returned key and retain the returned pair for the next call. The first key in list order that keeps the pair in the region wins. An unlisted input, a disabled action or a state outside the region gives `none`.

If you already have a list of states, compute `region` directly and check that the initial pair belongs to it. `ResponseGame.region_safe` proves that each listed, enabled input has a response in the region. States with no enabled inputs qualify automatically. `mem_region_iff` proves that the region contains every safe subset of the supplied states. If the initial pair is absent from the region, check that it was included in the supplied states and that `closed` passes on that list. Under those conditions `closed_region_iff` rules out any safe invariant containing the initial pair. With an incomplete list, a missing successor can hide a valid response.

`Binding.live_replay` proves that the responses preserve the source actions, final game state and ordered signals while obeying the policy. `ResponseGame.respond_append` proves that appending inputs cannot change the keys already chosen. These guarantees cover the listed source inputs. They assume the controller knows the current game and policy states.

## Explain why live controls fail
%%%
tag := "controls-explain-why-live-controls-fail"
%%%

A player must choose the left or right branch before seeing the next prompt. Each choice prepares only one follow-up. A fixed recording tells the player which branch to prepare. A live controller must handle either prompt.

Import `Gamelib.Verification.Response`.

```lean
namespace ControlsExamples.ExplainWhyLiveControlsFail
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
end ControlsExamples.ExplainWhyLiveControlsFail
```

Read the row for the initial state and supply its input. After a legal response, look up the row for the successor state. Preparing left leaves the controller unable to answer right. Preparing right leaves it unable to answer left. The failing input sequence depends on the response.

`challenges_spec` proves that every row names an enabled input and every legal response leads to a row with a strictly smaller positive round count. A row with count one has no legal response. The count bounds the rounds through the unanswered input. It can exceed the exploration depth, which counts successful transitions.

Use the same initial state and depth for `synthesize` and `explored`. By `impossible_iff`, the initial state appears in this table exactly when synthesis reports `.impossible`. An unexamined successor never counts as a failure. For a game built with `Binding.live`, use the game and policy state pair as the lookup key.

## Find an action lost after rebinding
%%%
tag := "controls-find-an-action-lost-after-rebinding"
%%%

Use `Binding.findGap` to find a shortest accepted recording that a second control layout cannot reproduce. Supply the target keys first, then the source inputs and a limit that includes the failing input.

This keyboard can open a menu with Tab. The target key list omits Esc, so the player can enter the menu and lose the ability to close it.

Import `Gamelib.Interaction.Keymap`.

```lean
namespace ControlsExamples.FindAnActionLostAfterRebinding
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
private def checkResult1 : Bool :=
  match pad.findGap keyboard menu id ["Tab"] ["A"] 2 with
    | .found path =>
      match pad.remap keyboard menu id ["Tab"] path with
      | .error (.unavailable 2 true "close") => path == ["A", "A"]
      | _ => false
    | _ => false
#guard checkResult1

#guard Binding.direct.findGap keyboard menu id ["Tab", "Esc"] ["open", "close"] 2 ==
  .unreachable
end ControlsExamples.FindAnActionLostAfterRebinding
```

`findGap_sound` proves that a found path is shortest among accepted source recordings that fail conversion. `findGap_found` proves that the entire setup converts successfully and the last input produces `.unavailable`. The search ignores inputs the source controller rejects.

A `.cutoff` rules out failures through the limit. An `.unreachable` result rules them out at every length over the supplied source inputs. An `.invalidCertificate` gives no guarantee. A source device can already lack a required action. To check the game itself, use `Binding.direct` with all enabled actions. Under that coverage assumption, `findGap_covers` turns `.unreachable` into a proof of `Binding.Covers` for the target keys.

## Find a button that stops working
%%%
tag := "controls-find-a-button-that-stops-working"
%%%

This menu has a purchase button and a lock button. Locking the store leaves the purchase button active, but the game rejects the purchase. The probe requires a 24 by 24 area that sends the purchase action, keeps the store unlocked and emits a receipt.

Import `Gamelib.Interaction.Access.Search`.

```lean
namespace ControlsExamples.FindAButtonThatStopsWorking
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
private def checkResult1 : Bool :=
  menu.checkAction store false buy matches .ok (_,⟨false,["receipt"]⟩)
#guard checkResult1
private def checkResult2 : Bool :=
  menu.findActionIssue store (fun _ => [buy]) [lock] 1 matches .found [_]
#guard checkResult2
private def checkResult3 : Bool :=
  menu.firstActionIssue store true (fun _ => [buy])
    matches some (_, .rejected ⟨0,0,24,24⟩)
#guard checkResult3
end ControlsExamples.FindAButtonThatStopsWorking
```

`checkAction` first searches for an {ref "modeling-find-a-region-that-triggers-one-action"}[action area]. It evaluates the game step once because every point sends the same action. `checkAction_spec` proves that every point in the returned area produces the reported result through the panel controller.

:::table +header
*
  * Result
  * Meaning
*
  * `.ok (area, out)`
  * The game accepts the action and the change passes the probe.
*
  * `.error .noArea`
  * No qualifying area exists. Check panel validity, target availability, size and routing.
*
  * `.error (.rejected area)`
  * The widget sends the action and the game rejects it.
*
  * `.error (.unexpected area out)`
  * The game accepts the action but the state or events fail the probe.
:::

`firstActionIssue` checks the probes for the current state in list order. An empty list imposes no requirements. Use a state-dependent list when a button should work only on certain screens. Omitting the `accepts` field in a structure literal allows any successful game step.

`findActionIssue` searches accepted pointer inputs through the panel binding. Its shortest path ends at the failing state, before the probe. The initial state can fail with an empty path. The supplied inputs restrict navigation. The probe can test points outside that list. `Input` supports decidable equality when its fields do.

`findActionIssue_sound` proves shortestness for `.found`. A `.cutoff` rules out failures through the inclusive input limit. An `.unreachable` result rules them out at every depth for those inputs. An `.invalidCertificate` gives no guarantee.

## Drag an item onto a slot
%%%
tag := "controls-drag-an-item-onto-a-slot"
%%%

Pointer 1 grabs a tile, moves beyond the panel and releases over the slot. Pointer 2 cannot take over the drag. The release coordinate determines the destination even if the last move landed elsewhere.

Import `Gamelib.Interaction.DragDrop`.

```lean
namespace ControlsExamples.DragAnItemOntoASlot
open Gamelib Gamelib.DragDrop

def widget (name : String) (x : Nat) : Widget String Bool Unit Unit :=
  { id := name, frame := ⟨x,0,20,20⟩, handle := fun _ _ => none }

def panel : Panel String Bool Unit Unit :=
  ⟨⟨0,0,40,20⟩,[widget "tile" 0,widget "slot" 20]⟩

def rules : Policy String Bool String where
  draggable _ id := id == "tile"
  drop _ _ target _ := if target == "slot" then some "place" else none

def game : System Bool String String :=
  ⟨false,fun filled action => if filled then none else some ⟨true,[action]⟩⟩

def drag : List (Nat × Phase) :=
  [(1,.press (4,6)),(1,.move (50,8)),(2,.cancel),(1,.release (20,8))]

#guard actions panel rules game false none drag == ["place"]
#guard actions panel rules game true none drag == []
#guard ((controller panel rules game).replay (drag ++ drag)).map
  (fun r => (r.state,r.signals)) == some ((true,none),["place"])
end ControlsExamples.DragAnItemOntoASlot
```

Use distinct widget IDs. The top visible widget intercepts the pointer even when disabled. The drag policy supplies its own handlers. Draw the preview outside the hit-test layers. `Capture.preview` translates the original anchor by the pointer displacement and returns signed coordinates.

Use `step` to inspect individual outcomes. The owner's release clears capture even if the source disappeared, the target refused the drop (`.invalid`), or the game rejected the action (`.rejected`). Send `.cancel` for the owner when capture is lost. If the screen changes mid-drag, pass the updated panel and state to the next step. The source must still be visible, enabled and draggable.

`commit_iff` checks both the release rule and the game transition. `actions_spec` proves that replaying the accepted actions yields the same game state and ordered signals as the pointer recording.

## Check the usable area of a drag
%%%
tag := "controls-check-the-usable-area-of-a-drag"
%%%

A disabled badge covers the leftmost eight pixels of a 32-pixel slot. A player can release the tile anywhere in the remaining 24 columns. Requiring one more column makes the drop impossible.

Import `Gamelib.Interaction.DragArea`.

```lean
namespace ControlsExamples.CheckTheUsableAreaOfADrag
open Gamelib Gamelib.DragDrop

def box (name : String) (x width : Nat) : Widget String Bool Unit Unit :=
  { id := name, frame := ⟨x,0,width,32⟩, handle := fun _ _ => none }

def panel : Panel String Bool Unit Unit :=
  ⟨⟨0,0,64,32⟩,[box "tile" 0 32,box "slot" 32 32,
    { box "badge" 32 8 with enabled := fun _ => false }]⟩

def grab (_ : Bool) (id : String) := id == "tile"
def drop (_ : Bool) (_ target : String) :=
  if target == "slot" then some "place" else none
def game : System Bool String Unit :=
  ⟨false,fun full _ => if full then none else some ⟨true,[]⟩⟩

def audit (full : Bool) (width : Nat) :=
  findAreas panel (Policy.byTarget grab drop) game full "tile" "place"
    (32,32) (width,32) (some (Cuts.byTarget grab drop))

private def checkResult1 : Bool :=
  audit false 24 matches .ok ⟨⟨0,0,32,32⟩,⟨40,0,24,32⟩⟩
#guard checkResult1
private def checkResult2 : Bool :=
  audit false 25 matches .error .noDrop
#guard checkResult2
private def checkResult3 : Bool :=
  audit true 24 matches .error .rejected
#guard checkResult3
end ControlsExamples.CheckTheUsableAreaOfADrag
```

`findAreas` checks one state with no existing capture. It tests the game action first, then searches for a press rectangle on the named source and a release rectangle that produces the action. Several targets can share that action. Sizes must be positive. `findAreas_spec` proves that `.noGrab` and `.noDrop` rule out every placement of the corresponding rectangle. `findAreas_actions` covers every pair of points in a successful result.

The press search uses widget edges. For a coordinate-dependent drop handler, omit the final argument to scan pixels. To use edges for releases too, pass `Cuts` with a proof that the handler gives the same answer whenever two points belong to exactly the same supplied regions. `Cuts.byTarget` supplies this proof for handlers that ignore coordinates.

## Find the shortest drag sequence that blocks a target
%%%
tag := "controls-find-the-shortest-drag-sequence-that-blocks-a-target"
%%%

After two placements, a badge covers half the return slot. Returning a tile still works at one point, but the slot no longer offers an 8 × 8 release area. Search for the first screen where the return gesture fails this requirement.

Import `Gamelib.Interaction.DragRoute`.

```lean
namespace ControlsExamples.FindTheShortestDragSequenceThatBlocksATarget
open Gamelib Gamelib.DragDrop

def box (id x : Nat) : Widget Nat Nat Unit Unit :=
  { id := id, frame := ⟨x,0,8,8⟩, handle := fun _ _ => none }

def panel : Panel Nat Nat Unit Unit :=
  ⟨⟨0,0,28,8⟩,[box 0 0,box 1 8,box 2 16,
    { box 3 20 with visible := fun n => n == 2, enabled := fun _ => false }]⟩
def grab (_ : Nat) (id : Nat) := id == 0
def drop (_ : Nat) (_ target : Nat) := some target
def rules := Policy.byTarget grab drop
def edges := some (Cuts.byTarget grab drop)
def game : System Nat Nat Nat :=
  ⟨0,fun n a => some ⟨if a == 1 then min 2 (n+1) else 0,[a]⟩⟩

def place : Request Nat Nat := ⟨0,1,(8,8),(8,8)⟩
def reset : Request Nat Nat := ⟨0,2,(8,8),(8,8)⟩
def required (_ : Nat) := some reset
def search := findIssue panel rules game edges [place,reset] required

#guard search 1 == .cutoff
#guard search 2 == .found [place,place]
#guard issue panel rules game edges required 2 == some .noDrop
def recorded := (gestures panel rules game edges).replay [place,place]
#guard recorded.map (·.signals) == some
  [((),.press (4,4)),((),.release (12,4)),((),.press (4,4)),((),.release (12,4))]
#guard (recorded.bind fun r => (controller panel rules game).replay r.signals).map
  (fun c => (c.state,c.signals)) == some ((2,none),[1,1])
end ControlsExamples.FindTheShortestDragSequenceThatBlocksATarget
```

Each step checks both rectangles in the current state. Use `none` for the edges argument when the release rule needs a pixel scan. Return `none` from `required` on screens where the requirement does not apply.

`findIssue_sound` measures length in completed drags from the supplied choices. The failing requirement is excluded from that count. A cutoff rules out failures through the limit. An unreachable result excludes failures at every depth for those choices. An invalid certificate gives no guarantee.

`gestures` records the centers of the two rectangles at each step. `gestures_replay` proves that replaying this recording through the controller clears capture and reproduces the game state and events of the requested actions.

## Search every pointer position
%%%
tag := "controls-search-every-pointer-position"
%%%

A sampled click list can miss a one-pixel target. Here the overlay handles every click at first. After it closes, only the bottom-right pixel opens a tray. The tray then requires a close action that the panel never sends.

Import `Gamelib.Interaction.Pointer.Sampling`.

```lean
namespace ControlsExamples.SearchEveryPointerPosition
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

private def checkResult1 : Bool :=
  panel.findActionIssue game probes [⟨(),(),(12,21)⟩] 2 matches .unreachable
#guard checkResult1
#guard (panel.pointerInputs [()]).map Input.value == [(10,20),(13,21)]
private def checkResult2 : Bool :=
  panel.findPointerIssue game [()] probes 2 matches
    .found [⟨(),(),(10,20)⟩,⟨(),(),(13,21)⟩]
#guard checkResult2
end ControlsExamples.SearchEveryPointerPosition
```

`pointerInputs` visits controls in list order, then rows from top to bottom and columns from left to right. It keeps the first input for each distinct combination of widget coverage and handler results. Hidden and disabled widgets participate because they can become active in a later state. An unbound widget still intercepts input. Two different controls can share a representative when every widget handles them identically.

`pointerInputs_replay` proves that every trace using the supplied controls inside the viewport has an equally long representative trace with the same result from every starting state. This covers rejection, final state and emitted events. Use the representatives with the panel binding. A separate input system that reads raw coordinates can distinguish them.

`findPointerIssue_sound` proves the {ref "controls-find-a-button-that-stops-working"}[same search guarantees] for all integer positions in the viewport. The scan checks each widget at each coordinate for each control before searching states. Compiled code iterates over rows and columns with integer counters. It requires hashable actions and can retain every input when every coordinate has a distinct response. For a fixed list of recorded inputs, use `findActionIssue`.

## Sample rectangular controls at their edges
%%%
tag := "controls-sample-rectangular-controls-at-their-edges"
%%%

Use `RegionPanel` for buttons whose actions depend on rectangular regions. This panel sends a different action at the bottom-right pixel. A temporary overlay covers both actions.

Import `Gamelib.Interaction.Pointer.Areas`.

```lean
namespace ControlsExamples.SampleRectangularControlsAtTheirEdges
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
end ControlsExamples.SampleRectangularControlsAtTheirEdges
```

Each `RegionWidget` uses absolute viewport coordinates. The first region containing the point handles the control. Returning `none` there blocks later regions and the fallback. The fallback applies only outside all listed regions and defaults to `none`. The widget frame clips every region. Later visible widgets still cover earlier ones. Use `layout.panel` for ordinary panel operations.

`Rect.samplePoints` takes the viewport origin and the horizontal and vertical boundaries of all frames and regions. It samples each in-bounds intersection once. `samplePoints_cover` proves that every viewport point belongs to exactly the same rectangles as some sample. `RegionPanel.pointerInputs` then merges equivalent responses. Use `view.sampleCount regions` to budget the scan before building the list. `sampleCount_eq` proves the count equals the length of `samplePoints`. For N rectangles, `sampleCount_bound` limits the scan to `min(height, 2N + 1) × min(width, 2N + 1)` points per control. Each axis uses the viewport origin and distinct in-bounds edges. A region outside the viewport on one axis can still contribute edges on the other.

Compiled `RegionPanel.pointerInputs` reuses the {ref "modeling-find-the-first-failing-pixel"}[sample axes] for every control. It processes one candidate at a time and retains the first input and response pattern for each distinct pattern. Memory use still grows with the number of distinct responses and the number of widgets.

Use `layout.findPointerIssue game controls probes limit` for a shortest replay. `RegionPanel.pointerInputs_complete` and `RegionPanel.findPointerIssue_sound` cover all integer viewport positions, including positions under changing overlays. The search uses `RegionPanel.actionWorks` to check the game step and target area at each state. Use the {ref "controls-search-every-pointer-position"}[full scan] for arbitrary coordinate-dependent handlers.

`RegionPanel.actionArea` tests one point per cell and keeps the failing points. It tries rectangle origins at the cell corners and rejects any candidate containing a failing point. A target can span several regions if the same widget sends the expected action throughout. With M sample points, the search evaluates at most M point tests and can make up to M² containment checks.

`RegionPanel.actionArea_spec` proves that the result meets the same requirements as {ref "modeling-find-a-region-that-triggers-one-action"}[`Panel.actionArea`]. A missing result rules out every qualifying rectangle. The underlying `Rect.findRegionPatch` requires a test that depends only on membership in the supplied rectangles. `Rect.findRegionPatch_spec` takes a proof of this condition, which the region panel supplies automatically.

## Match clickable actions to game rules
%%%
tag := "controls-pointer-availability"
%%%

A chest opens on the left. Its reward becomes available on the right. A disabled overlay can intercept every click on the reward. A stale button can send the collect action before the chest opens.

Import `Gamelib.Interaction.Pointer.Bindings`, `Gamelib.Interaction.Pointer.Click`, `Gamelib.Interaction.Pointer.Sampling`, `Gamelib.Verification.Observation.Coverage`.

```lean
namespace ControlsExamples.ChestPanel
open Gamelib

inductive Action where
  | unlock | collect
  deriving DecidableEq, Hashable

def game : Gamelib.System Bool Action Unit where
  initial := false
  step
    | false, .unlock => some ⟨true,[]⟩
    | true, .collect => some ⟨false,[]⟩
    | _, _ => none

def layout (blocked stale : Bool) : RegionPanel Nat Bool Unit Action :=
  ⟨⟨0,0,200,50⟩,[
    {id := 0, frame := ⟨0,0,100,50⟩, enabled := (!·), fallback := fun _ => some .unlock},
    {id := 1, frame := ⟨100,0,100,50⟩, enabled := fun s => stale || s,
      fallback := fun _ => some .collect},
    {id := 2, frame := ⟨100,0,100,50⟩, visible := fun _ => blocked,
      enabled := fun _ => false, fallback := fun _ => none}]⟩

def check (p : RegionPanel Nat Bool Unit Action) :=
  p.panel.pointerMismatch (E := Unit) (p.pointerInputs [()])

def actions : List Action := [.unlock,.collect]
#guard game.findInputIssue (check (layout true false)) actions 2 == .found [.unlock,.collect]
#guard game.firstInputIssue (check (layout true false)) false [.unlock,.collect] ==
  some (.unbound .collect)
#guard game.firstInputIssue (check (layout false true)) false [.collect] ==
  some (.rejected .collect ⟨(),(),(100,0)⟩)

def fixed := layout false false

example {s : Bool} (seen : game.Reachable s) (a : Action) :
    fixed.panel.HasPointer [()] s a ↔ (game.step s a).isSome := by
  apply ((fixed.pointerInputs_complete [()]).pointerMismatch_eq_none s a _).mp
  refine game.findInputIssue_clear (check fixed) (actions := actions) (limit := 2) ?_ ?_ seen ?_
  · native_decide
  · intro _ _ key _ _
    cases key <;> simp [actions]
  · cases a <;> simp [actions]

def blocked := layout true false
def clicks := blocked.pointerInputs [()]
def required (_ : Bool) := actions

#guard blocked.panel.findPointerMismatch game required clicks 0 == .cutoff
#guard blocked.panel.findPointerMismatch game required clicks 1 == .found [⟨(),(),(0,0)⟩]
#guard blocked.panel.diagnosePointerMismatch game required clicks 1 ==
  .found [⟨(),(),(0,0)⟩] true (.unbound .collect)

def stale := layout false true
#guard stale.panel.findPointerMismatch game (fun _ => []) (stale.pointerInputs [()]) 0 ==
  .found []
#guard fixed.panel.findPointerMismatch game required (fixed.pointerInputs [()]) 2 ==
  .unreachable

-- Check the center of the reward button after the chest opens.
def center : Input Unit Unit Point2 := ⟨(),(),(150,25)⟩
def checks (opened : Bool) :
    List (Input Unit Unit Point2 × Panel.ClickOutcome Nat Action Bool) :=
  if opened then [(center,.activate 1 .collect false)] else []

def audit (view : RegionPanel Nat Bool Unit Action) :=
  view.panel.diagnoseClickMismatch game Change.state checks (view.pointerInputs [()]) 1

#guard (audit blocked) == .found [⟨(),(),(0,0)⟩] true
  ⟨center,.activate 1 .collect false,.disabled 2⟩
#guard (audit fixed) == .unreachable

end ControlsExamples.ChestPanel
```

Compute the representative inputs once per layout and control list. {name Gamelib.Panel.pointerFor}`Panel.pointerFor` returns the first representative that sends the requested action. {name Gamelib.Panel.pointerMismatch}`Panel.pointerMismatch` checks the binding before the game responds. The disabled overlay blocks the lower widget even though the overlay has no action of its own.

{name Gamelib.System.findInputIssue}`System.findInputIssue` counts game actions, including the final attempt. It can reach screens by any listed game action, even if a particular control cannot send it.

{name Gamelib.Panel.findPointerMismatch}`Panel.findPointerMismatch` counts only the accepted clicks needed to reach the screen. The blocked layout takes one click to unlock the chest. The stale button already sends a rejected action on the opening screen, so the shortest setup is empty.

{name Gamelib.Panel.diagnosePointerMismatch}`Panel.diagnosePointerMismatch` returns the clicks, the reached screen and the issue together. Here the state is `true` because the chest is open. Collection is unavailable under the overlay.

For a custom input, use {name Gamelib.Probe.firstMismatch}`Probe.firstMismatch` from `Gamelib.Interaction.Probe`. Pass an observer, a report constructor and a list of input and response pairs. The observer reads the same screen for each pair. If two entries disagree about the same input, the first failing entry determines the report. The constructor receives the input, expected response and actual response in that order.

{name Gamelib.Panel.diagnoseClickMismatch}`Panel.diagnoseClickMismatch` checks the reward button at (150, 25). The expected click reaches widget 1, collects the reward and closes the chest. The report identifies disabled widget 2 as the blocker. Pass `Change.signals` to compare ordered cues, or use `fun out => (out.state,out.signals)` to compare both.

{name Gamelib.Panel.clickOutcome}`Panel.clickOutcome` distinguishes a miss, a disabled widget, an enabled widget with no binding, a rejected action and a successful activation. The search uses representative clicks for setup. It checks each listed coordinate on the reached screen, even when that coordinate has no representative in the setup list. Unlisted coordinates carry no response requirement.

On a known screen, {name Gamelib.Panel.firstPointerMismatch}`Panel.firstPointerMismatch` reports rejected bindings in representative input order, even with an empty requirement list. If all bindings work, it checks required actions in list order and reports the first accepted action with no binding. Omit keyboard-only actions from the requirements.

With a {ref "controls-sample-rectangular-controls-at-their-edges"}[representative input cover], {name Gamelib.Panel.PointerCover.findPointerMismatch_sound}`Panel.PointerCover.findPointerMismatch_sound` proves the shortest setup length or exclusion bound across all viewport coordinates for the listed controls.

{name Gamelib.Panel.PointerCover.pointerMismatch_sound}`Panel.PointerCover.pointerMismatch_sound` proves that an unbound action has no matching point for any listed control and that a rejected input really sends the action. One pixel suffices. Use {name Gamelib.RegionPanel.actionArea}`RegionPanel.actionArea` to require a larger target.

## Measure the largest usable button
%%%
tag := "controls-measure-the-largest-usable-button"
%%%

A 96 by 48 button passes a frame-size check. A disabled overlay across its center leaves two strips, each 36 pixels wide. The largest square that still sends the action measures 36 by 36. A two-to-one target fits at 36 by 18.

Import `Gamelib.Core.Threshold.Candidates`, `Gamelib.Core.Threshold.Witness`, `Gamelib.Interaction.Pointer.Areas`.

```lean
namespace ControlsExamples.MeasureTheLargestUsableButton
open Gamelib

def layout : RegionPanel Nat Bool Unit String := ⟨⟨0,0,96,48⟩,[
  {id := 0, frame := ⟨0,0,96,48⟩, fallback := fun _ => some "confirm"},
  {id := 1, frame := ⟨36,0,24,48⟩, visible := id, enabled := fun _ => false}]⟩

#guard (layout.actionArea true 0 () "confirm" (40,40)).isNone
#guard layout.largestActionArea true 0 () "confirm" (1,1) == some (36,⟨0,0,36,36⟩)
#guard layout.largestActionArea true 0 () "confirm" (2,1) == some (18,⟨0,0,36,18⟩)
#guard layout.largestActionArea false 0 () "confirm" (2,1) == some (48,⟨0,0,96,48⟩)

def fits (side : Nat) :=
  (layout.actionArea true 0 () "confirm" (side,side)).isSome
#guard Threshold.greatestAmong? fits [48,24,40,32,24] == some 32

def square (n : Nat) :=
  layout.actionArea true 0 () "confirm" (n+1,n+1)
#guard Threshold.greatestWith? square 47 == some (35,⟨0,0,36,36⟩)
end ControlsExamples.MeasureTheLargestUsableButton
```

If the art team supplies only 24, 32, 40 and 48 pixel squares, the largest usable asset measures 32 pixels. `Threshold.greatestAmong?` sorts the sizes and binary searches the list. Each smaller candidate must pass whenever a larger one passes. The test can behave arbitrarily outside the list. An empty list or a list with no passing candidate yields `none`.

`largestActionArea` returns the greatest positive integer scale and a rectangle at that scale. The base dimensions set the step size. Use `(2,1)` to allow every integer two-to-one size. With `(4,2)`, widths must be multiples of four. Zero dimensions, an invalid panel, an inactive or missing widget, or no usable area at the base size yield `none`.

Both `Panel.largestActionArea_spec` and `RegionPanel.largestActionArea_spec` prove that every point in the returned rectangle sends the requested action through the named widget and that no larger multiple works anywhere in its frame. This measures input dispatch. Use {ref "controls-find-a-button-that-stops-working"}[action probes] to check the resulting game step.

For point tests outside the UI, use `Rect.largestPatch` or `Rect.largestRegionPatch`. The latter assumes the test depends only on region membership and reuses the sampled results across scales. Both use `Threshold.greatestWith?` to keep the winning rectangle without repeating the search at that size. A passing rectangle contains a rectangle at every smaller positive scale. In the example, `square` adds one to skip zero-sized targets, so input 35 gives a side of 36 pixels. Use `Threshold.greatest?` when you only need the input.

## Keep a button usable at the same position
%%%
tag := "controls-keep-a-button-usable-at-the-same-position"
%%%

A notification covers 32 pixels on the left of a 96 by 48 button. In the next state it moves to the right edge. Each state leaves room for a 48 by 48 square, but the shared strip is only 32 pixels wide.

Import `Gamelib.Interaction.Pointer.Areas`.

```lean
namespace ControlsExamples.KeepAButtonUsableAtTheSamePosition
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
end ControlsExamples.KeepAButtonUsableAtTheSamePosition
```

Supply one required target and a list of additional targets. Each target can specify a different layout, state, widget, control and action. Use the same coordinate system for every layout. The search rectangle limits where the common area can lie. Pass a smaller rectangle to exclude a screen inset.

The search samples boundaries from every viewport, widget and input region. `sharedArea_spec` proves that every pixel reaches the named widget and sends the expected action for each target, or that no rectangle of the requested size works. Invalid panels fail the check. `largestSharedArea_spec` proves maximality among positive integer multiples of the base size. Both checks cover only the supplied targets. Use {ref "controls-find-a-button-that-stops-working"}[action probes] to check what the game does with the action.

## Measure a button across reachable screens
%%%
tag := "controls-measure-a-button-across-reachable-screens"
%%%

Each press opens another tray over a 96 by 48 button. The first tray covers the left 32 pixels and the second covers the right 32. A third tray would cover the entire button, but the game caps the number of trays at two.

Import `Gamelib.Interaction.Pointer.Areas`.

```lean
namespace ControlsExamples.MeasureAButtonAcrossReachableScreens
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
end ControlsExamples.MeasureAButtonAcrossReachableScreens
```

At depth one, a 48-pixel square works after every sequence of at most one press. At depth two the search closes. A 32-pixel square works for every finite replay, and no larger square works across all those states.

`largestReachableArea_spec` covers the initial screen and every successful pointer replay within the {ref "planning-list-reachable-states"}[reported range]. It covers all viewport coordinates for the listed controls by replacing each input with an equivalent boundary sample. The target control can differ from the controls used to explore. The check measures dispatch through the named widget, including states where the game rejects the dispatched action.

`none` inside a report means no positive multiple fits. `.invalidCertificate` gives no conclusion. Use {ref "controls-keep-a-button-usable-at-the-same-position"}[explicit targets] for different layouts or for requirements that apply only to selected screens.

## Find unreachable handler regions
%%%
tag := "controls-find-unreachable-handler-regions"
%%%

A toolbar reserves its left edge for a disabled control. The next region opens a menu. Together they cover the third region, so its shortcut never runs. A fourth region lies outside the frame.

Import `Gamelib.Interaction.PointerArea`.

```lean
namespace ControlsExamples.FindUnreachableHandlerRegions
open Gamelib

def toolbar : RegionWidget Nat Unit Unit String :=
  {id := 0, frame := ⟨10,20,120,40⟩, regions := [
    (⟨10,20,40,40⟩,fun _ => none),
    (⟨50,20,40,40⟩,fun _ => some "open"),
    (⟨10,20,80,40⟩,fun _ => some "shortcut"),
    (⟨130,20,40,40⟩,fun _ => some "outside")],
    fallback := fun _ => some "help"}

#guard toolbar.branchPoints ==
  [some (10,20),some (50,20),none,none,some (90,20)]
#guard toolbar.prune.regions.length == 2
#guard toolbar.sourceBranches == [0,1,4]
#guard toolbar.sourceBranches[toolbar.prune.branch (90,20)]? == some 4
example : toolbar.prune.prune = toolbar.prune := by simp
#guard toolbar.prune.toWidget.handle () (10,20) == none
#guard toolbar.prune.toWidget.handle () (90,20) == some "help"
end ControlsExamples.FindUnreachableHandlerRegions
```

`branchPoints` returns one entry per region in order, then one for the fallback. Each coordinate selects that branch. A missing coordinate means no pixel inside the frame selects it. An unbound handler still claims its pixels. `branchPoints_spec` proves both outcomes and `handle_branch` relates the zero-based index to the handler.

The scan subtracts each region from the remaining frame. It ignores other widgets, visibility, enablement and viewport clipping. For a complete screen, {ref "controls-reproduce-a-blocked-button-at-a-fixed-position"}[check the actual target].

Use `layout.prune` before sampling a `RegionPanel` with redundant regions. `RegionPanel.prune_binding` proves that every state and pointer input resolves to the same action or rejection. The scan costs more when many cuts split the frame into small pieces.

Save `toolbar.sourceBranches` before pruning to translate a diagnostic back to the original rule. At `(90,20)`, the fallback moves from index 4 to index 2. Looking up entry 2 recovers index 4. The last entry always records the fallback, even if it has no pixels.

`sourceBranches_branch` proves this lookup for every point inside the widget frame. `mem_sourceBranches` proves that the other entries are exactly the original regions that some pixel can select. Pruning twice leaves both widgets and panels unchanged.

## Find the first screen with an undersized target
%%%
tag := "controls-find-the-first-screen-with-an-undersized-target"
%%%

Two disabled overlays appear on successive presses. Each covers 24 pixels of a 96-pixel button. A 56 by 48 target still fits after one press. After two presses the remaining strip is only 48 pixels wide.

Import `Gamelib.Interaction.Pointer.Areas`.

```lean
namespace ControlsExamples.FindTheFirstScreenWithAnUndersizedTarget
open Gamelib

def button : Rect := ⟨0,0,96,48⟩
def banner (id x : Nat) : RegionWidget Nat Nat Unit Unit :=
  {id, frame := ⟨x,0,24,48⟩, visible := (· ≥ id), enabled := fun _ => false}
def layout : RegionPanel Nat Nat Unit Unit := ⟨button,[
  {id := 0, frame := button, fallback := fun _ => some ()},
  banner 1 0, banner 2 72]⟩
def menu : Gamelib.System Nat Unit Unit :=
  ⟨0,fun s _ => some ⟨min 2 (s+1),[]⟩⟩

#guard layout.findPointerGap menu [()] (56,48) 1 == some .cutoff
#guard layout.findPointerGap menu [()] (56,48) 2 ==
  some (.found [⟨(),(),(0,0)⟩,⟨(),(),(24,0)⟩])
#guard layout.findPointerGap menu [()] (48,48) 2 == some .unreachable
#guard (layout.panel.pointerGapTest (56,48)).any fun test =>
  test 0 == none && test 1 == none && test 2 == some 0
end ControlsExamples.FindTheFirstScreenWithAnUndersizedTarget
```

`findPointerGap_sound` covers every in-bounds pointer position for the supplied controls. A found path has the fewest presses to any screen with a gap, including the opening screen. A cutoff excludes failures through the limit. An unreachable result excludes them at every depth. An invalid certificate gives no guarantee. An invalid panel or a zero dimension returns `none` before search.

`Panel.pointerGapTest` validates once and returns a function for repeated checks. On each screen it stops at the first gap in focus order. Use {ref "modeling-find-an-exposed-input-area"}[`pointerGaps`] for all affected IDs. A target can move between screens and still pass. To require a particular position and action, check a fixed rectangle.

## Reproduce a blocked button at a fixed position
%%%
tag := "controls-reproduce-a-blocked-button-at-a-fixed-position"
%%%

A notification opens after the first press. The button still has a usable 48 by 48 square on the left. A player who keeps pressing the right side now hits the notification. Check the original rectangle to catch this change.

Import `Gamelib.Interaction.PointerArea`.

```lean
namespace ControlsExamples.ReproduceABlockedButtonAtAFixedPosition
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
end ControlsExamples.ReproduceABlockedButtonAtAFixedPosition
```

The replay presses at `(0,0)` to open the notification. The separate coordinate `(64,0)` identifies a failing pixel on that screen. The search stops before pressing that pixel. It considers every viewport position for the listed controls, including the empty replay.

`areaIssue` checks for an empty rectangle first, then an invalid panel. On a valid panel, it samples the proposed rectangle in row order, including portions outside the viewport. A pixel issue identifies an outside or uncovered point, an intercepting widget, a disabled widget, an unbound input or a different action. `areaIssue_none_iff` covers every pixel. `areaIssue_first` proves that the reported pixel has the stated diagnosis and that every earlier pixel works, including {ref "modeling-find-the-first-failing-pixel"}[unsampled points].

`findAreaIssue_sound` proves that a reported replay is shortest and reaches the reported state. `.cutoff` excludes failures through the given input count. `.unreachable` excludes failures at every depth. `.invalidCertificate` gives no conclusion. Use {ref "controls-find-a-button-that-stops-working"}[action probes] to check game responses after dispatch.

# Focus and dialogs
%%%
tag := "controls-focus-and-dialogs"
%%%

## Apply or discard edits across tabs
%%%
tag := "controls-apply-or-discard-edits-across-tabs"
%%%

Keep a saved value and a draft while the player switches tabs. This menu edits the volume and caption preference together. A failed request leaves the draft intact. The player can retry without reentering either setting.

Import `Gamelib.Interaction.EditSession`.

```lean
namespace ControlsExamples.ApplyOrDiscardEditsAcrossTabs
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
end ControlsExamples.ApplyOrDiscardEditsAcrossTabs
```

Use `edit` to reject unsupported input. Use `valid` for checks on the complete draft. `canApply` requires an open editor, a change and a valid draft. `revert` restores the last saved value without closing the menu.

:::table +header
*
  * Phase
  * Accepted inputs
*
  * `editing`
  * Edit, switch tabs, revert, submit a valid change or go back. Back opens confirmation for a dirty draft unless `confirmDiscard` is false. Otherwise it closes the editor and discards the draft.
*
  * `confirming`
  * `keepEditing` retains the draft. `discard` restores the saved value and closes the editor.
*
  * `pending`
  * Only `complete` with the active ticket. Success replaces the entire saved value. Both outcomes return to editing.
*
  * `closed`
  * None. Use a new session to reopen the editor.
:::

Handle the `request` event in the storage adapter. Send `complete` with the same ticket and the write outcome. If responses can outlive a session, pass the last issued ticket to `system` and `audit` when reopening. Reusing a ticket can let an old response match a new write.

`saved_valid` proves that a valid starting value stays valid across all reachable states. `audit_replay` proves that replaying the emitted events reconstructs the saved value, ticket, outstanding request and closed flag. The audit accepts a log ending mid-request. Check `pending.isNone` when the write must have finished. The audit checks event consistency. It cannot establish whether a storage device wrote the data or whether a particular tab allowed the edit.

## Restore a setting after changing slider steps
%%%
tag := "controls-restore-a-setting-after-changing-slider-steps"
%%%

A save records position 3 on a ten-step sensitivity slider. Its value is `3/10`. On an eight-step slider, position 3 means `3/8`. Position 2 gives `1/4`, the closest available value.

Import `Gamelib.Core.Slider`.

```lean
namespace ControlsExamples.RestoreASettingAfterChangingSliderSteps
open Gamelib

def saved := (Slider.unit 10).value 3
def revised := Slider.unit 8
def allowed : Interval Rat := ⟨0,1,by decide⟩

#guard revised.nearest allowed saved .down == some 2
#guard revised.within allowed saved (1/20) .down == some 2
#guard revised.within allowed saved (1/21) .down == none
#guard revised.nearest allowed (5/16) .down == some 2
#guard revised.nearest allowed (5/16) .up == some 3
end ControlsExamples.RestoreASettingAfterChangingSliderSteps
```

Use `nearest` for a saved value and {ref "audio-map-a-safe-range-to-slider-positions"}[`closest`] for a position on the current slider. The old slider's `value` clamps indices above its last position. Validate the saved index first if your format rejects out-of-range data.

`nearest_spec` proves minimum absolute error among allowed settings. The rounding direction breaks ties only. `nearest_exact` proves that reading a valid position back on the same slider preserves it. `within` measures tolerance in the slider's units and accepts equality. If it returns `none`, no allowed position meets the tolerance. Check `positions` to distinguish an empty menu from excessive error.

## Recover a previous slider position
%%%
tag := "controls-recover-a-previous-slider-position"
%%%

A game replaces an eight-step slider with a four-step slider. When ties round down, old positions 4 and 5 both become position 2. Converting the new value back to the old scale gives 4, losing the distinction. Keep the original index in the save if the player must be able to roll back exactly.

Import `Gamelib.Core.Slider`.

```lean
namespace ControlsExamples.RecoverAPreviousSliderPosition
open Gamelib

def oldMenu := Slider.unit 8
def newMenu := Slider.unit 4
def allowed : Interval Rat := ⟨0,1,by decide⟩

#guard newMenu.nearest allowed (oldMenu.value 5) .down == some 2
#guard oldMenu.nearest allowed (newMenu.value 2) .down == some 4
#guard newMenu.sources allowed oldMenu .down 2 == some (4,5)
#guard newMenu.recover? allowed oldMenu .down 2 == none
#guard newMenu.recover? allowed oldMenu .down 4 == some 8
#guard newMenu.sourcesWithin allowed oldMenu .down 2 (1/9) == some (4,4)
end ControlsExamples.RecoverAPreviousSliderPosition
```

Use the destination menu, allowed value range and tie direction from the original conversion. `sources` returns the inclusive range of old indices that could have produced the saved index. It returns `none` if the saved index was unreachable. `recover_iff` proves that `recover?` succeeds exactly when the source is unique.

For conversions that used `within`, use `sourcesWithin` with the original tolerance. A pair of equal bounds identifies the unique source. These checks assume every index on the old menu was available and the player has not edited the setting since conversion.

`nearest_mono` proves that increasing the input value cannot lower the selected index. `Threshold.equalRange?` uses two binary searches to find the endpoints, so the check scales logarithmically with the number of old positions.

## Preview settings with a confirmation deadline
%%%
tag := "controls-preview-settings-with-a-confirmation-deadline"
%%%

Use `EditSession.Preview.system` to try a display mode before saving it. In
this example the player has 15 ticks to keep the new width. The first 10
ticks pass without a response. A click four ticks later requests a save.
A click five ticks later restores the saved width.

Import `Gamelib.Interaction.EditPreview`.

```lean
namespace ControlsExamples.PreviewSettingsWithAConfirmationDeadline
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
end ControlsExamples.PreviewSettingsWithAConfirmationDeadline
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

## Ignore replies from an earlier preview
%%%
tag := "controls-ignore-replies-from-an-earlier-preview"
%%%

Use `Preview.Queued.system` when a callback can outlive its dialog. Capture
`state.dialog` when the preview opens and include that number in the reply.
In this trace the first dialog expires at tick 15. The player immediately
opens a second one. A delayed confirmation for dialog 1 arrives at tick 16.

Import `Gamelib.Interaction.EditPreview`.

```lean
namespace ControlsExamples.IgnoreRepliesFromAnEarlierPreview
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
end ControlsExamples.IgnoreRepliesFromAnEarlierPreview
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

## Diagnose a rejected save event
%%%
tag := "controls-diagnose-a-rejected-save-event"
%%%

Use `inspect` to find the first invalid event. Here the first write fails and the
player retries with a new value. A late acknowledgement for ticket 1 arrives
while ticket 2 is pending.

Import `Gamelib.Interaction.EditSession`.

```lean
namespace ControlsExamples.DiagnoseARejectedSaveEvent
open Gamelib

def menu : EditSession Nat Unit Nat where
  edit := fun _ _ n => some n
  valid := fun n => n ≤ 10

def first : List (EditSession.Event Nat) := [.request 1 8, .failed 1, .request 2 9]
def later : List (EditSession.Event Nat) := [.committed 1 8, .closed]

private def checkResult1 : Bool :=
  match (menu.inspect 5 first).bind (fun r => menu.inspectFrom r first.length later) with
    | .error issue => issue.index == 3 && issue.reason == EditSession.LogIssue.wrongTicket 2 1 &&
        issue.before.pending == some 9 && issue.before.saved == 5
    | .ok _ => false
#guard checkResult1
end ControlsExamples.DiagnoseARejectedSaveEvent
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

## Derive focus moves from button positions
%%%
tag := "controls-derive-focus-moves-from-button-positions"
%%%

Three buttons share a row. When the middle button is disabled, pressing right on button 0 skips to button 2. Enabling the middle button changes the same key press to a move to button 1.

Import `Gamelib.Interaction.SpatialFocus`, `Gamelib.Verification.Focus`.

```lean
namespace ControlsExamples.DeriveFocusMovesFromButtonPositions
open Gamelib

def row : Panel Nat Bool Unit Nat where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    { id := i, frame := ⟨40*i,0,40,40⟩
      enabled := fun unlocked => i != 1 || unlocked
      handle := fun _ _ => some i }

def pad := row.spatialPlan (fun _ _ => true) [("left",.west),("right",.east)]
  fun _ i key => if key == "confirm" then some i else none

#guard (pad.moves false).step 0 "right" == some 2
#guard (pad.moves true).step 0 "right" == some 1
#guard (pad.moves true).step 2 "right" == none
#guard (row.focusPaths pad false 0 ["left","right"] [0]).toOption == some [
  ⟨0,.found [],.found []⟩,⟨2,.found ["right"],.found ["left"]⟩]
end ControlsExamples.DeriveFocusMovesFromButtonPositions
```

The first argument to `spatialPlan` sets the focus scope. For a dialog, restrict it to the dialog's widget IDs. Both endpoints must be visible, enabled and in scope. For scrolling menus, use the content panel before clipping. Pass a restore function after the activation function if an action changes the focused ID.

Each key points along one of the eight `Analog.Heading` directions. North means decreasing screen y. The search includes centers up to 45 degrees on either side of the heading and excludes coincident centers. It minimizes squared center distance, preserving half-pixel differences. The first declared widget wins a tie. At a corner, two directions can reach the same button.

Use one heading per key for deterministic edges. With repeated bindings, the first direction with a destination wins. Without a destination, the key falls through to activation. For custom routes, supply explicit moves in a `FocusPlan`.

`spatialTarget_spec` proves minimum distance or absence of a candidate. `spatialTarget_first` proves that the first eligible widget at that distance wins. `spatialMoves_step` proves that a generated move advances along its heading. A reverse key can choose a different neighbor. Check return paths with {ref "controls-find-focus-traps-on-one-screen"}[the focus trap audit].

## Keep rightward focus in the same row
%%%
tag := "controls-beam-focus"
%%%

Press right from the bag in an inventory. The potion is closer to the bag's center than the map is, but the potion sits one row down. The {ref "controls-derive-focus-moves-from-button-positions"}[center cone] includes the potion. Use `beamPlan` to require vertical overlap and move to the map.

Import `Gamelib.Interaction.BeamFocus`, `Gamelib.Interaction.SpatialFocus`.

```lean
namespace ControlsExamples.BeamFocus
open Gamelib

def bag : Rect := ⟨0, 0, 20, 20⟩
def potion : Rect := ⟨24, 20, 20, 20⟩
def mapSlot : Rect := ⟨60, 0, 40, 20⟩
def inventory : Panel String Unit Unit String where
  viewport := ⟨0, 0, 100, 40⟩
  widgets := [("bag", bag), ("potion", potion), ("map", mapSlot)].map fun (id, frame) =>
    { id, frame, handle := fun _ _ => some id }

def scope (_ : Unit) (_ : String) := true
def pad := inventory.beamPlan scope [("right", .east)]
  fun _ id key => if key == "confirm" then some id else none

#guard inventory.spatialTarget scope () bag .east == some ("potion", potion)
#guard !Analog.Heading.east.inBeam bag potion
#guard Analog.Heading.east.beamGap bag mapSlot == 80
#guard inventory.beamTarget scope () bag .east == some ("map", mapSlot)
#guard (inventory.beamTarget (fun _ id => id != "map") () bag .east).isNone
#guard (pad.moves ()).step "bag" "right" == some "map"
#guard ((pad.moves ()).step "map" "right").isNone
#guard (pad.activate () "map" "right").isNone
#guard pad.activate () "map" "confirm" == some "map"

end ControlsExamples.BeamFocus
```

The potion's top edge meets the bag's bottom edge, so their vertical spans share no height. The map starts 40 pixels beyond the bag's right edge. `beamGap` doubles that projected gap to 80.

For each of the eight headings, both rectangles need positive area. The destination must start at or beyond the source's far edge along the heading. Their projections on the perpendicular axis must overlap by a positive amount. `beamTarget_spec` proves that the selected widget minimizes the projected gap, then center distance. `beamTarget_first` proves that declaration order breaks a tie on both values.

Removing the map from scope leaves no rightward move. The search skips candidates outside the beam and never wraps. A key without a move can still activate the focused item. Here only `confirm` can do that.

## Give a quick slot priority over the nearest item
%%%
tag := "controls-preferred-moves"
%%%

Slot 0 holds the bag. Pressing right normally moves to slot 1. Add a shortcut to quick slot 3, with slot 2 as a backup. If slot 3 is disabled and the dialog excludes slot 2, use the original {ref "controls-beam-focus"}[row navigation].

Import `Gamelib.Interaction.BeamFocus`, `Gamelib.Interaction.Focus.Indexed`, `Gamelib.Interaction.Focus.Priority`.

```lean
namespace ControlsExamples.PreferredMoves
open Gamelib

structure Screen where
  quickEnabled : Bool
  backupInScope : Bool

def bar : Panel Nat Screen Unit Nat where
  viewport := ⟨0, 0, 160, 40⟩
  widgets := (List.range 4).map fun i =>
    { id := i, frame := ⟨40*i, 0, 40, 40⟩
      enabled := fun s => i != 3 || s.quickEnabled
      handle := fun _ _ => some i }

def game : System Screen Nat Nat := ⟨⟨true, true⟩, fun s i => some ⟨s, [i]⟩⟩
def base := bar.beamPlan (fun s i => i != 2 || s.backupInScope) [("right", .east)]
  fun _ i key => if key == "confirm" then some i else none
def shortcuts (_ : Screen) : Transitions Nat String := [⟨0, "right", 3⟩, ⟨0, "right", 2⟩]
def pad := bar.preferFocusMoves base shortcuts
example : bar.preferFocusMovesIndexed base shortcuts = pad :=
  bar.preferFocusMovesIndexed_eq base shortcuts

#guard bar.keyOutcome game base (game.initial, 0) "right" == .move 1
#guard bar.keyOutcome game pad (game.initial, 0) "right" == .move 3
#guard bar.keyOutcome game pad (⟨false, true⟩, 0) "right" == .move 2
#guard (bar.preferredFocusTarget base shortcuts ⟨false, false⟩ 0 "right").isNone
#guard bar.keyOutcome game pad (⟨false, false⟩, 0) "right" == .move 1
#guard bar.keyOutcome game pad (game.initial, 0) "confirm" == .activate 0 0
#guard (pad.moves game.initial).deterministic

def fixed := { base with moves := fun _ => [⟨0, "right", 3⟩] }
def fallback := bar.preferFocusMoves fixed shortcuts
#guard bar.keyOutcome game fallback (⟨false, false⟩, 0) "right" == .error (.blockedMove 3)

def screen := bar.prepareFocus game pad game.initial
#guard screen.keyOutcome 0 "right" == .move 3
#guard screen.keyOutcome 0 "confirm" == .activate 0 0
example (id : Nat) (key : String) :
    screen.step id key = bar.focusStep game pad (game.initial,id) key :=
  bar.prepareFocus_step game pad game.initial id key

def recording := ["right","confirm","unknown","right"]

def stopsAtUnknown : Bool :=
  match bar.replayFocusIndexed game pad (game.initial,0) recording with
  | .error failure =>
    failure.index == 2 && failure.key == "unknown" && failure.issue == .unbound &&
    failure.before.state.2 == 3 && failure.before.signals == [3]
  | .ok _ => false

#guard stopsAtUnknown

example (keys : List String) :
    bar.replayFocusIndexed game pad (game.initial,0) keys =
      bar.replayFocus game pad (game.initial,0) keys :=
  bar.replayFocusIndexed_eq game pad (game.initial,0) keys

end ControlsExamples.PreferredMoves
```

To test several keys on the same screen, bind {name Gamelib.Panel.prepareFocus}`prepareFocus`
once. Both probes above start at slot 0. {name Gamelib.Panel.FocusIndex.keyOutcome}`keyOutcome`
distinguishes moves from activations. {name Gamelib.Panel.FocusIndex.step}`step` also
returns the new state and signals on success. {name Gamelib.Panel.prepareFocus_step}`prepareFocus_step`
proves agreement with the original controller step. Prepare a fresh index
when the game state, panel or bindings change.

To follow a sequence, use {name Gamelib.Panel.replayFocus}`replayFocus` or
{name Gamelib.Panel.replayFocusIndexed}`replayFocusIndexed`. The first key moves
to slot 3. Confirming emits signal 3. The unknown key stops replay at index 2
and the last key never runs. The {name Gamelib.FocusFailure}`FocusFailure`
report includes the state, focus and signals just before rejection.
{name Gamelib.Panel.replayFocus_error_iff}`replayFocus_error_iff` characterizes that prefix.

The indexed replay reuses the movement table until activation. The next key
then builds an index for the resulting state, even if the action emitted no
signals. {name Gamelib.Panel.replayFocusIndexed_eq}`replayFocusIndexed_eq` proves
that both methods return the same result. An empty recording leaves the start
untouched. Use {name Gamelib.Panel.controller}`controller` to validate the setup.

For large shortcut tables, {name Gamelib.Panel.preferFocusMovesIndexed}`preferFocusMovesIndexed`
builds a set of live widget IDs and uses {name Gamelib.Transitions.prioritizeIndexed}`prioritizeIndexed`
to merge shortcuts with fallback moves. It rebuilds the sets each time the plan
computes the moves for a screen. {name Gamelib.Panel.preferFocusMovesIndexed_eq}`preferFocusMovesIndexed_eq`
proves equality of the entire plans.

For each source and key, {name Gamelib.Panel.preferredFocusTarget}`preferredFocusTarget` returns the first shortcut whose endpoints both belong to the original focus scope. That shortcut takes priority over the original move or activation. If the lookup returns `none`, {name Gamelib.Panel.preferFocusMoves_step}`preferFocusMoves_step` guarantees the original key outcome, including a blocked move.

{name Gamelib.Panel.preferFocusMoves_deterministic}`preferFocusMoves_deterministic` proves that a deterministic movement table stays deterministic even when shortcuts compete.

The player prefers slot 2 over the designer's first choice, slot 3. Apply the player's shortcut last. If the dialog excludes slot 2, right moves to slot 3. If slot 3 is also disabled, right moves to slot 1.

Continue in the same file.

```lean
namespace ControlsExamples.PreferredMoves
open Gamelib

def player (_ : Screen) : Transitions Nat String := [⟨0, "right", 2⟩]
def custom := bar.preferFocusMoves pad player

#guard bar.keyOutcome game custom (game.initial, 0) "right" == .move 2
#guard bar.keyOutcome game custom (⟨true, false⟩, 0) "right" == .move 3
#guard bar.keyOutcome game custom (⟨false, false⟩, 0) "right" == .move 1

example : bar.preferFocusMoves base (fun s => player s ++ shortcuts s) = custom :=
  bar.preferFocusMoves_append base player shortcuts

end ControlsExamples.PreferredMoves
```

To combine the lists in one call, put the player's shortcuts first. {name Gamelib.Panel.preferFocusMoves_append}`preferFocusMoves_append` proves that applying `player s ++ shortcuts s` to the base plan produces the same plan as applying the two layers above.

## Keep direction keys from activating a button
%%%
tag := "controls-reserve-navigation"
%%%

A menu accepts any key to confirm a choice. Pressing right twice moves to the last button and then confirms it. Reserve right to let the player hold the key at the edge without making a choice.

Import `Gamelib.Interaction.SpatialFocus`, `Gamelib.Interaction.Focus.Navigation`.

```lean
namespace ControlsExamples.ReserveNavigation
open Gamelib

def row : Panel Nat Unit Unit Nat where
  viewport := ⟨0,0,80,40⟩
  widgets := [0,1].map fun i =>
    { id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => some i }

def game : System Unit Nat Nat := ⟨(),fun _ i => some ⟨(),[i]⟩⟩
def pad := row.spatialPlan (fun _ _ => true) [("right",.east)] fun _ i _ => some i
def safe := row.reserveNavigation pad (fun _ => ["right"])

def play (plan : FocusPlan Nat Unit String Nat) (keys : List String) := do
  let ui ← (row.controller game plan 0).toOption
  let out ← ui.runFrom ui.initial keys
  return (out.state.2,out.signals)

#guard play pad ["right","right"] == some (1,[1])
#guard play safe ["right","right"] == some (1,[])
#guard play safe ["right","right","confirm"] == some (1,[1])
end ControlsExamples.ReserveNavigation
```

{name Gamelib.Panel.reserveNavigation}`Panel.reserveNavigation` takes a function from screen state to reserved keys. It adds a self-loop for each missing key at each live widget. The controller accepts the key, so a required-key check can pass even when focus stays put. An existing move to a disabled widget still reports `blockedMove`.

{name Gamelib.Panel.reserveNavigation_run}`Panel.reserveNavigation_run` proves that any successful recording made entirely of keys reserved on the starting screen preserves game state and emits no signals. Use {ref "controls-find-focus-traps-on-one-screen"}[the focus path check] to test whether those keys reach a particular widget.

For a custom transition table, append self-loops after the movement bindings. The first matching row wins. A duplicate key still fails the determinism check, even if replay always takes the first row.

Import `Gamelib.Space.Transitions`.

```lean
namespace ControlsExamples.NavigationFallback
open Gamelib

def moves : Transitions Nat String := [⟨0,"right",1⟩]
def fallback := Transitions.selfLoops [(0,"right"),(1,"right")]
def table : Transitions Nat String := moves ++ fallback

#guard table.step 0 "right" == some 1
#guard table.step 1 "right" == some 1
#guard table.step 1 "confirm" == none
#guard !table.deterministic
end ControlsExamples.NavigationFallback
```

Use `Panel.reserveNavigation` to add only missing moves and avoid introducing duplicate keys.

## Replay a recording without boundary presses
%%%
tag := "controls-strip-boundary"
%%%

A player presses Back on the main screen, clicks Settings and presses Back twice more. The main screen reserves Back. The dialog uses it to close. To replay the recording on the original controller, keep only the second of the three Back presses.

Import `Gamelib.Interaction.Focus.Boundary`.

```lean
namespace ControlsExamples.StripBoundary
open Gamelib

def panel : Panel Nat Bool Unit Bool where
  viewport := ⟨0,0,40,30⟩
  widgets := [{id := 0, frame := ⟨0,0,40,30⟩, handle := fun _ _ => some true}]

def game : System Bool Bool String :=
  ⟨false,fun _ showDialog => some ⟨showDialog,[if showDialog then "open" else "close"]⟩⟩

def plan : FocusPlan Nat Bool String Bool where
  moves _ := []
  activate _ _ key := if key == "back" then some false else none

def keys (dialog : Bool) := if dialog then [] else ["back"]
abbrev Event := PanelInput String Unit
def settings : Event := .click ⟨(),(),(10,10)⟩
def recording : List Event := [.key "back",settings,.key "back",.key "back"]
def trim := panel.stripBoundary game plan keys (false,0)

#guard trim recording == [settings,.key "back"]
#guard trim [.key "back",.key "unknown",.key "back"] == [.key "unknown",.key "back"]

def play (pad : FocusPlan Nat Bool String Bool) (path : List Event) := do
  let ui ← (panel.mixedController game pad 0).toOption
  let out ← ui.replay path
  return (out.state,out.signals)

#guard play (panel.reserveNavigation plan keys) recording == some ((false,0),["open","close"])
#guard play plan (trim recording) == some ((false,0),["open","close"])
end ControlsExamples.StripBoundary
```

Pass the original plan and the same key policy used by {ref "controls-reserve-navigation"}[the guarded controller]. {name Gamelib.Panel.stripBoundary}`Panel.stripBoundary` keeps clicks and explicit self-loops. It stops filtering at the first rejected input and keeps the rest of the recording for diagnosis. Input indices can shift.

{name Gamelib.Panel.stripBoundary_replay}`Panel.stripBoundary_replay` proves that both runs reject or return the same game state, focus and ordered signals from the same starting pair. {name Gamelib.Panel.stripBoundary_idempotent}`Panel.stripBoundary_idempotent` proves that a second pass removes nothing further.

## Wrap focus at the end of a row
%%%
tag := "controls-wrap-focus"
%%%

A single button cycles through three tabs. When the middle tab is locked, two presses take the player from tab 0 to tab 2 and back.

Import `Gamelib.Interaction.SpatialFocus`, `Gamelib.Verification.Focus`.

```lean
namespace ControlsExamples.WrapFocus
open Gamelib

def tabs : Panel Nat Bool Unit Nat where
  viewport := ⟨0,0,120,40⟩
  widgets := [2,0,1].map fun i =>
    { id := i, frame := ⟨40*i,0,40,40⟩
      enabled := fun unlocked => i != 1 || unlocked
      handle := fun _ _ => some i }

def cycle := tabs.wrappedPlan (fun _ _ => true) [("next",.east)]
  fun _ _ _ => none

#guard (cycle.moves true).step 0 "next" == some 1
#guard (cycle.moves false).step 0 "next" == some 2
#guard (cycle.moves false).step 2 "next" == some 0
#guard (tabs.focusPaths cycle false 0 ["next"] [0]).toOption.map List.length == some 2

def directions : List (String × Analog.Heading) := [("next",.east),("prev",.west)]
def pad := tabs.wrappedPlan (fun _ _ => true) directions fun _ i _ => some i

example {E : Type} (game : System Bool Nat E) (ui : System (Bool × Nat) String E)
    (built : tabs.controller game pad 0 = .ok ui) :
    ui.runFrom (false,2) ["next","prev"] = some ⟨(false,2),[]⟩ := by
  apply tabs.wrappedPlan_roundTrip (fun _ _ => true) false game directions
    (fun _ i _ => some i) (fun _ i _ _ => i) built
    (d := .east) (j := 0) (src := ⟨80,0,40,40⟩) (dst := ⟨0,0,40,40⟩)
  all_goals decide
end ControlsExamples.WrapFocus
```

{name Gamelib.Panel.wrappedPlan}`Panel.wrappedPlan` follows exact center lines along rows, columns or 45-degree diagonals. Even a half-pixel offset moves a button off the line. Hidden, disabled and out-of-scope buttons drop out of the cycle. If only one center remains, the binding contributes no edge and the key can still activate the widget.

The first declared widget wins a tie at the destination. {name Gamelib.Panel.wrappedTarget_reverse}`Panel.wrappedTarget_reverse` proves that the opposite heading returns to the source on the same screen when the source has a unique eligible center. The controller rejects duplicate widget IDs when it builds the input system.

The second example binds both direction keys to activation as a fallback. {name Gamelib.Panel.wrappedPlan_step}`Panel.wrappedPlan_step` proves that a move with a destination takes priority. {name Gamelib.Panel.wrappedPlan_roundTrip}`Panel.wrappedPlan_roundTrip` proves that replaying both keys restores the original state and focus with no signals. The proof requires unique keys. If two headings share a key, an earlier binding can redirect the return move.

## Check opposite direction keys
%%%
tag := "controls-check-opposite-direction-keys"
%%%

Pressing right on button 0 reaches button 1. Opening a details section reveals button 2 below the row. Button 2 lies outside the rightward cone from 0, but it lies closer than 0 in the leftward cone from 1. Pressing left now lands on 2. The player can still return to 0 by pressing up, so an exit path check alone misses the change.

Import `Gamelib.Interaction.SpatialFocus`, `Gamelib.Verification.Focus`.

```lean
namespace ControlsExamples.CheckOppositeDirectionKeys
open Gamelib

def details : Panel Nat Bool Unit Unit where
  viewport := ⟨0,0,16,10⟩
  widgets := [(0,0,0),(1,12,0),(2,4,6)].map fun (i,x,y) =>
    { id := i, frame := ⟨x,y,4,4⟩
      visible := fun expanded => i != 2 || expanded
      handle := fun _ _ => none }

def arrows := details.spatialPlan (fun _ _ => true)
  [("right",.east),("left",.west),("up",.north)]
  fun _ _ key => if key == "expand" then some () else none

def game : System Bool Unit Unit := ⟨false,fun _ _ => some ⟨true,[]⟩⟩
def pairs := [("right","left")]

#guard details.focusReturnIssue arrows false 0 pairs == none
#guard details.focusReturnIssue arrows true 0 pairs ==
  some ⟨"right","left",1,.redirected 2⟩
#guard (arrows.moves true).step 2 "up" == some 0
private def checkResult1 : Bool :=
  match details.controller game arrows 0 with
    | .error _ => false
    | .ok ui =>
      let keys := ["expand","right","left","up"]
      details.findFocusReturnIssue arrows ui keys pairs 0 == .cutoff &&
      details.findFocusReturnIssue arrows ui keys pairs 1 == .found ["expand"]
#guard checkResult1
end ControlsExamples.CheckOppositeDirectionKeys
```

Use the controller built from the same panel and plan. The result gives the shortest setup sequence. Replay it and call `focusReturnIssue` at the resulting screen and widget to get the first failing pair, the outward destination and the reason. The depth limit and available keys apply to the setup only. Supply the key pairs separately, in both orders if both matter.

The check skips forward keys that fail to move focus. A reverse key can be unbound, request an activation, target a blocked widget or move to another widget. An activation request counts even if the game rejects the action. A missing movement at the edge of a menu can cause this fallback.

If the check passes and the first key moves focus away, `focusReturn_replay` proves that pressing both keys restores the original widget and game state without emitting signals. `findFocusReturnIssue_spec` proves shortest setup length for a hit. An unreachable result excludes failures after any setup using the supplied keys. A cutoff excludes them only through the limit. An invalid certificate leaves the check undecided.

## Find focus traps on one screen
%%%
tag := "controls-find-focus-traps-on-one-screen"
%%%

Widget 0 closes a menu. A player can move right from 0 to 1, but needs a second key to move back. Check both directions with the keys available on each device.

Import `Gamelib.Verification.Focus`.

```lean
namespace ControlsExamples.FindFocusTrapsOnOneScreen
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
end ControlsExamples.FindFocusTrapsOnOneScreen
```

`Panel.focusPaths` returns one row per visible, enabled widget in scope. Each row gives the widget ID, the shortest path from the start (`enter`) and the shortest path from the widget to any exit (`leave`). A reachable widget with `leave = .unreachable` traps focus. An empty path means the widget already meets the goal. An invalid panel or unavailable start returns an error.

The search follows the first matching move for each key. A move outside the scope fails even when a later entry for that key would succeed. Only listed keys can move focus. Exit IDs outside the scope cannot count as destinations. Reaching an exit does not activate it. Use `Panel.controller` to check actions that change screens. Call {ref "planning-check-for-a-way-back-without-a-purchase"}[`System.recoveryWith`] on that controller to require a return without purchases or other forbidden effects.

`focusPaths_spec` proves coverage of the scope and the route guarantees in both directions. A cutoff excludes paths through the scope size. An invalid certificate leaves the result undecided. `movement_replay` proves that movement paths replay on the matching controller with unchanged game state and no emitted events.

## Check focus inside a dialog
%%%
tag := "controls-dialog-focus-audit"
%%%

A dialog covers widget 1. The player starts on widget 0 and must reach the close button at widget 2. The first binding for right points to the covered widget. A second binding for right points to the close button.

Import `Gamelib.Verification.Focus.Audit`.

```lean
namespace ControlsExamples.DialogFocusAudit
open Gamelib

def menu : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

def dialog : FocusPlan Nat Unit String Unit where
  moves _ := [⟨0,"right",1⟩,⟨0,"right",2⟩,⟨0,"tab",2⟩]
  activate _ _ _ := none
  inScope _ i := i != 1

def inspectKeys (keys : List String) :=
  (menu.focusPlanAudit dialog () 0 keys [2]).toOption.map fun report =>
    (report.unreachable, report.stranded)

#guard inspectKeys ["right"] == some ([2],[0])
#guard inspectKeys ["right","tab"] == some ([],[])
def blockedStart := menu.focusPlanAudit dialog () 1 ["tab"] [2] matches .error (.unavailable 1)
#guard blockedStart
end ControlsExamples.DialogFocusAudit
```

The blocked binding consumes right. With that key alone, widget 2 is unreachable and widget 0 has no route to an exit. Tab supplies the missing route. The audit checks movement only. Reaching the close button does not press it.

`focusPlanAudit_spec` relates both lists to finite movement replays of any length. The collision list counts duplicate bindings among the retained rows. Use `Transitions.deterministic` on the original table to detect duplicates even when the first destination lies outside the dialog. For shortest key sequences, use {ref "controls-find-focus-traps-on-one-screen"}[`focusPaths`].

## Reproduce a focus trap
%%%
tag := "controls-reproduce-focus-trap"
%%%

Widget 0 closes the menu. Right moves into a pair of tabs and then cycles between them. A keyboard can return with Back. A controller with only Right cannot.

Import `Gamelib.Verification.Focus.Trap`.

```lean
namespace ControlsExamples.TabTrap
open Gamelib

def tabs : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

def plan : FocusPlan Nat Unit String Unit where
  moves _ := [⟨0,"right",1⟩,⟨1,"right",2⟩,⟨2,"right",1⟩,⟨2,"back",0⟩]
  activate _ _ _ := none

def trap (start : Nat) (keys : List String) (limit : Nat) :=
  (tabs.diagnoseFocusTrap plan () start keys [0] limit).toOption

#guard trap 0 ["right"] 0 == some .cutoff
#guard trap 0 ["right"] 1 == some (.found ["right"] 1 [1,2])
#guard trap 1 ["right"] 0 == some (.found [] 1 [1,2])
#guard trap 0 ["right","back"] 0 == some .unreachable
end ControlsExamples.TabTrap
```

The input limit applies to entering a trap. Escape checks cover all finite continuations. The controller needs one press to enter widget 1. From there, only widgets 1 and 2 remain reachable. Starting inside the trap gives an empty recording.

`diagnoseFocusTrap_spec` proves that a reported recording is shortest. Ties follow movement table order. A cutoff excludes traps through the inclusive limit. An unreachable result excludes them at every depth. An invalid certificate leaves the question open. `diagnoseFocusTrap_found` identifies the replay endpoint and the remaining widgets. For traps on other branches, see the {ref "controls-dialog-focus-audit"}[full audit].

## Repair a focus trap within a budget
%%%
tag := "controls-repair-focus"
%%%

Right cycles between two tabs. Confirm activates tab 1. Assigning Confirm to a return move would hide that action, so the only eligible proposal uses Back on tab 2.

Import `Gamelib.Verification.Focus.Repair`.

```lean
namespace ControlsExamples.TabRepair
open Gamelib

def tabs : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

def plan : FocusPlan Nat Unit String Unit where
  moves _ := [⟨0,"right",1⟩,⟨1,"right",2⟩,⟨2,"right",1⟩]
  activate _ i key := if i == 1 && key == "confirm" then some () else none

def keys := ["right","confirm","back"]
def proposals : Transitions Nat String := [⟨1,"confirm",0⟩,⟨2,"back",0⟩]
def repair := tabs.repairFocus? plan () 0 keys [0] proposals
  (fun e => if e.action == "back" then 3 else 1)

def overBudget := repair 2 matches .ok none
def addsBack := repair 3 matches .ok (some [⟨2,"back",0⟩])
#guard overBudget
#guard addsBack

def returnsToExit := match repair 3 with
  | .ok (some rows) =>
    let fixed := tabs.addFocusMoves plan () keys rows
    (fixed.moves ()).follow 1 ["right","back"] == some 0
  | _ => false
#guard returnsToExit
end ControlsExamples.TabRepair
```

Supply a short list of candidate moves. Search can take exponential time. Each move needs two live widgets and a device key free at the source. A blocked move still reserves its key. Selected moves cannot compete for a key at the same source.

An invalid panel or unavailable start returns an error. Expect `.ok (some [])` when every reachable widget already has a route to an exit. A result of `.ok none` rules out every affordable subsequence. Ties favor skipping the earliest differing proposal.

After validating the panel and start, the search skips enumeration if neither the start nor any original or eligible destination appears in the exit list. Use `repairFocus_empty_iff` to relate an empty result to the original audit. With a valid starting table, `repairFocus_none_iff` rules out all repairs within budget when the result is `.ok none`.

`repairFocus_spec` proves minimal cost. `IsFocusRepair.escape` covers every widget reachable after the change, including newly reachable widgets. `addFocusMoves_replay` preserves the final screen, focus and ordered events of every successful keyboard recording.

## Check whether a device can perform every action
%%%
tag := "controls-check-whether-a-device-can-perform-every-action"
%%%

A player can reach both buttons from the opening focus. A controller without a left key strands the player on button 1. The action on button 0 still works from the opening focus, so checking the opening alone misses the problem.

Import `Gamelib.Verification.Activation.Path`.

```lean
namespace ControlsExamples.CheckWhetherADeviceCanPerformEveryAction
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
end ControlsExamples.CheckWhetherADeviceCanPerformEveryAction
```

Build the controller with the same panel, game and plan used for the audit. Handle any controller setup error first. The example maps setup errors to `none`. Supply the actions the player needs at each game state. For a {ref "text-check-branching-dialogue"}[dialogue menu], map each visible reply ID to `.choose`, request `.advance` on lines and return an empty list at endings. Keep a live focus target on the ending screen so the last activation can restore focus.

- `activationPath` searches for a shortest sequence of moves followed by one activation. The last key counts toward the length. Movement takes precedence over activation. The game must accept the action and the restored focus must be in scope.
- `auditActions` searches for a shortest sequence of device keys that reaches a focus position with an unresolved action. Its depth limit counts the keys before the access check. Replay the path on the controller and pass the resulting state to `activationGap?` to inspect the first unresolved action.
- An inner `.unreachable` proves that the action cannot be performed by navigation and a single activation. An outer `.unreachable` proves that every required action has a route from every focus position reachable with the supplied keys. A cutoff or invalid certificate on the inner search leaves that action undecided.

`activationPath_spec` proves minimality. `Activates.replay` links a route to the matching controller and preserves the game step's events. `auditActions_replay` applies that guarantee after any successful device prefix. When the required list covers every legal action, `auditActions_trace` proves that each game trace has a device trace with the same final game state and event sequence.

## Limit key presses to resume play
%%%
tag := "controls-activation-budget"
%%%

Players must be able to resume from any position in the pause menu in at most two presses. The menu opens on Resume at position 0. Move right twice and the return trip takes two Left presses plus Enter. Add Escape as a shortcut and check the same budget again.

Import `Gamelib.Verification.Activation.Budget`.

```lean
namespace ControlsExamples.ResumeBudget
open Gamelib

def menu : Panel Nat Unit Unit String where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

def game : System Unit String String where
  initial := ()
  step _ action := if action == "resume" then some ⟨(),["unpause"]⟩ else none

def plan (shortcut : Bool) : FocusPlan Nat Unit String String where
  moves _ := [⟨0,"Right",1⟩,⟨1,"Right",2⟩,⟨1,"Left",0⟩,⟨2,"Left",1⟩]
  activate _ i key :=
    if (i == 0 && key == "Enter") || (shortcut && key == "Escape") then some "resume" else none

def check (shortcut : Bool) (depth : Nat) :=
  let keys := ["Right","Left","Enter","Escape"]
  (menu.diagnoseActivationBudget game (plan shortcut) 0 keys (fun _ => [("resume",2)]) depth).toOption

#guard check false 1 == some .cutoff
#guard check false 2 ==
  some (.found ["Right","Right"] ((),2) ⟨"resume",2,.found ["Left","Left","Enter"]⟩)
#guard check true 3 == some .unreachable
end ControlsExamples.ResumeBudget
```

The outer route counts setup presses from the opening position. The inner route starts at the reported position and includes the final activation. {name Gamelib.Panel.activationBudgetIssue_over}`activationBudgetIssue_over` proves that no shorter alternative fits the budget when the inner route exceeds it.

An inner `.unreachable` means the player cannot activate that action by moving focus and pressing one activation key. An outer `.unreachable` means all required actions fit their budgets after every reachable setup with these keys. A cutoff at depth 1 leaves position 2 unchecked.

Use {name Gamelib.Panel.activationBudgetIssue?}`activationBudgetIssue?` for one focus position. {name Gamelib.Panel.diagnoseActivationBudget}`diagnoseActivationBudget` checks requirements in list order at each position. It reports a setup error before searching if the panel or opening focus is invalid. The example converts that error to `none`. The game here models only the pause menu and its unpause signal.

## Minimize presses for a sequence of actions
%%%
tag := "controls-minimize-presses-for-a-sequence-of-actions"
%%%

A shortcut can leave focus far from the next action. Here “open” at widget 0 restores focus to widget 2. Moving right first keeps focus on widget 1, where “run” works.

Import `Gamelib.Verification.Activation.Path`, `Gamelib.Verification.Activation.Sequence`.

```lean
namespace ControlsExamples.MinimizePressesForASequenceOfActions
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
end ControlsExamples.MinimizePressesForASequenceOfActions
```

`actionSequence` validates the panel and initial focus before searching. The limit counts all key presses. `actionLog` records accepted actions in order and omits focus moves. Two actions can have identical game effects and still count as different inputs.

`actionSequence_spec` proves the {ref "verification-reproduce-an-exact-event-sequence"}[exact sequence search] minimizes the total number of presses. `actionLog_endpoint` proves that recording preserves rejected inputs and the final focus and game state. `actionSequence_replay` proves that the matching controller reproduces the requested game trace's final state and events. Use {ref "controls-check-whether-a-device-can-perform-every-action"}[the device audit] to check access from every reachable focus position.

To {ref "verification-diagnose-a-recording-that-fails-to-replay"}[diagnose a failed sequence], validate the controller and call `(bar.actionLog game pad 0).diagnoseSignals ["open","run"] ["open","run"] 4 (fun _ => true)`. Without the right key, this returns `.blocked 1 ["open"]`. The count refers to game actions. The path contains device keys.

## Follow controller focus across screens
%%%
tag := "controls-follow-controller-focus-across-screens"
%%%

This menu keeps the background button visible while a dialog is open. The confirm key toggles the dialog. Opening it must move focus from widget 0 to widget 1. Closing it must restore focus to widget 0.

Import `Gamelib.Verification.Activation.Keys`, `Gamelib.Interaction.Focus.Replay`.

```lean
namespace ControlsExamples.FollowControllerFocusAcrossScreens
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

private def checkResult1 : Bool :=
  match menu.controller dialog keys 0 with
    | .ok ui => (ui.replay [(),()]).any fun out =>
        out.state == (false,0) && out.signals == [true,false]
    | .error _ => false
#guard checkResult1

def stale := {keys with restore := fun _ i _ _ => i}
private def checkResult2 : Bool :=
  match menu.focusStep dialog stale (false,0) () with
    | .error (.lostFocus 0) => true
    | _ => false
#guard checkResult2

def confirm (_ : Bool) (_ : Nat) : List Unit := [()]
def badClose := {keys with restore := fun _ _ _ _ => 1}

#guard (menu.diagnoseRequiredKeys dialog stale 0 [] confirm 0).toOption ==
  some (.found [] (false,0) ((),.lostFocus 0))
#guard (menu.diagnoseRequiredKeys dialog badClose 0 [()] confirm 0).toOption == some .cutoff
#guard (menu.diagnoseRequiredKeys dialog badClose 0 [()] confirm 1).toOption ==
  some (.found [()] (true,1) ((),.lostFocus 1))
#guard (menu.diagnoseRequiredKeys dialog keys 0 [()] confirm 2).toOption == some .unreachable
def blockedStart := menu.diagnoseRequiredKeys dialog keys 1 [()] confirm 2 matches .error (.unavailable 1)
#guard blockedStart
end ControlsExamples.FollowControllerFocusAcrossScreens
```

Choose the key type independently of the pointer control type. The controller checks panel validity and initial focus. Each key follows the first matching movement edge. A blocked move prevents fallback to later edges or activation. Without a move, the key can trigger a game action. By default focus stays on the same widget. Use `restore` to choose a new target in the resulting state.

`Panel.controller_reachable` proves that each reachable controller state pairs a reachable game state with a visible, enabled widget inside the focus scope. `Panel.controller_replay` relates successful key sequences to game actions with the same final game state and ordered events.

{name Gamelib.Panel.diagnoseRequiredKeys}`Panel.diagnoseRequiredKeys` returns a shortest setup, the screen and focused widget it reaches, the failing key and the reason. The stale plan fails on the first press, so the setup is empty. The second plan opens the dialog correctly but leaves focus on hidden widget 1 when closing it. One setup press reaches that fault.

The limit counts successful setup presses. The required keys are checked independently from the same position and may include keys outside the setup list. {name Gamelib.Panel.firstKeyIssue}`Panel.firstKeyIssue` checks a known position and returns the first failure in requirement order. Invalid panels and unavailable starting widgets return an outer error before the search runs.

{name Gamelib.Panel.diagnoseRequiredKeys_clear}`Panel.diagnoseRequiredKeys_clear` proves that every required press succeeds after any accepted setup covered by the search result. A successful press can still trigger the wrong action. Use {name Gamelib.Panel.actionSequence}`Panel.actionSequence` to check a specific sequence of game actions.

## Detect a key that succeeds with the wrong action
%%%
tag := "controls-key-outcomes"
%%%

A sound preview panel has two buttons. Pressing right moves focus to the second button. Confirm should preview the music there, but the binding still selects the first button's chime. Both previews leave the same screen open. The game model emits no events, so comparing final states and event lists would miss the swap.

Import `Gamelib.Verification.Activation.Keys`.

```lean
namespace ControlsExamples.PreviewKeys
open Gamelib

def preview : Gamelib.System Unit String Unit :=
  ⟨(),fun _ _ => some ⟨(),[]⟩⟩

def panel : Panel Nat Unit Unit String where
  viewport := ⟨0,0,100,30⟩
  widgets := [0,1].map fun i =>
    {id := i, frame := ⟨50*i,0,50,30⟩, handle := fun _ _ => none}

def plan (fixed : Bool) : FocusPlan Nat Unit String String where
  moves _ := [⟨0,"right",1⟩]
  activate _ i key :=
    if key == "confirm" then some (if fixed && i == 1 then "music" else "chime")
    else none

def expected (_ : Unit) (i : Nat) : List (String × KeyOutcome Nat String) :=
  if i == 0 then [("right",.move 1),("confirm",.activate "chime" 0)]
  else [("right",.error .unbound),("confirm",.activate "music" 1)]

def audit (fixed : Bool) (limit : Nat) :=
  panel.diagnoseKeyMismatch preview (plan fixed) expected 0 ["right"] limit

#guard (audit false 0).toOption == some .cutoff
#guard (audit false 1).toOption ==
  some (.found ["right"] ((),1) ⟨"confirm",.activate "music" 1,.activate "chime" 1⟩)
#guard (audit true 2).toOption == some .unreachable

-- The binding now selects music. Check which cues the game requests.
def sound (silent : Bool) : Gamelib.System Unit String String :=
  ⟨(),fun _ a => some ⟨(),if silent && a == "music" then [] else [a]⟩⟩

def cues (_ : Unit) (i : Nat) : List (String × KeyOutcome Nat (String × List String)) :=
  let a := if i == 0 then "chime" else "music"
  [("confirm",.activate (a,[a]) i)]

def checkSound (silent : Bool) :=
  panel.diagnoseKeyMismatchBy (sound silent) (plan true)
    (fun a out => (a,out.signals)) cues 0 ["right"] 1

#guard (checkSound true).toOption == some (.found ["right"] ((),1)
  ⟨"confirm",.activate ("music",["music"]) 1,.activate ("music",[]) 1⟩)
#guard (checkSound false).toOption == some .unreachable
end ControlsExamples.PreviewKeys
```

{name Gamelib.Panel.diagnoseKeyMismatch}`Panel.diagnoseKeyMismatch` counts the right press as setup. It checks confirm at the destination even though confirm is absent from the setup list. The report gives the key, expected response and actual response in that order. Invalid layouts and unavailable starting widgets return a controller error before search.

{name Gamelib.Panel.firstKeyMismatch}`Panel.firstKeyMismatch` checks expectations in order from the same focus position. Use `.move` for a focus destination, `.activate` for an action and its restored focus, and `.error` when a specific rejection is intentional. A movement binding takes priority over activation.

{name Gamelib.Panel.keyOutcome_sound}`Panel.keyOutcome_sound` relates each response to the game and focus steps. {name Gamelib.Panel.diagnoseKeyMismatch_clear}`Panel.diagnoseKeyMismatch_clear` covers listed expectations after accepted setups within the certified bound.

With the binding fixed, the silent game accepts the music action but emits no cue. {name Gamelib.Panel.diagnoseKeyMismatchBy}`Panel.diagnoseKeyMismatchBy` compares the action and its ordered signals together. The callback sees only the final press. Include `out.state` to check a setting change, or select one field to ignore unrelated changes.

The model checks cue requests. To check playback, supply a recording to a {ref "audio-check-feedback-on-accepted-and-rejected-inputs"}[feedback check].

## Compare a confirm key with a click on the focused button
%%%
tag := "controls-input-parity"
%%%

The ticket kiosk sells day and weekend passes. After moving right, confirm buys a weekend pass but a click on the same button buys a day pass. Both actions end the sale and request the same chime.

Import `Gamelib.Verification.InputParity`.

```lean
namespace ControlsExamples.Kiosk
open Gamelib

def kiosk : Gamelib.System Bool String String :=
  ⟨false,fun closed _ => if closed then none else some ⟨true,["chime"]⟩⟩

def buttons (fixed : Bool) : Panel Nat Bool Unit String where
  viewport := ⟨0,0,100,30⟩
  widgets := [0,1].map fun i =>
    {id := i, frame := ⟨50*i,0,50,30⟩,
     handle := fun _ _ => some (if fixed && i == 1 then "weekend" else "day")}

def keys : FocusPlan Nat Bool String String where
  moves _ := [⟨0,"right",1⟩]
  activate _ i k :=
    if k == "confirm" then some (if i == 1 then "weekend" else "day") else none
  restore _ _ _ _ := 0

def center (i : Nat) : Input Unit Unit Point2 := ⟨(),(),(50*i+25,15)⟩
def pairs (closed : Bool) (i : Nat) := if closed then [] else [("confirm",center i)]

#guard (buttons false).compareInputs kiosk keys (false,1) "confirm" (center 1) ==
  some ⟨"confirm",center 1,.activate "weekend" 0,.activate 1 "day" ()⟩
#guard (buttons true).compareInputs kiosk keys (false,1) "confirm" (center 1) == none

def audit (fixed : Bool) (depth : Nat) :=
  ((buttons fixed).diagnoseInputMismatch kiosk keys pairs 0 ["right"] depth).toOption

#guard audit false 0 == some .cutoff
#guard audit false 1 == some (.found ["right"] (false,1)
  ⟨"confirm",center 1,.activate "weekend" 0,.activate 1 "day" ()⟩)
#guard audit true 1 == some .unreachable
end ControlsExamples.Kiosk
```

If you know the state and focus, use {name Gamelib.Panel.compareInputs}`Panel.compareInputs` from `Gamelib.Verification.InputParity.Basic`. It returns both responses on a mismatch. Two rejected inputs count as a mismatch. The check at button 1 alone says nothing about whether a player can reach it.

{name Gamelib.Panel.diagnoseInputMismatch}`Panel.diagnoseInputMismatch` finds a shortest setup using the supplied keys. The report gives the setup, game state and focus, then the paired inputs and their outcomes. Here the key restores focus to button 0. The click hits button 1.

{name Gamelib.Panel.InputParity}`Panel.InputParity` requires two successful activations from the same starting position. The click must hit the focused widget and send the same action as the key. {name Gamelib.Panel.InputParity.sameChange}`Panel.InputParity.sameChange` proves that the game state and ordered signals agree. If both bindings send the same wrong action, use an {ref "controls-key-outcomes"}[explicit action expectation] to catch it.

Only the listed pairs count. Skip closed screens and controls that intentionally reject both inputs. To cover an entire button, check {ref "controls-exposed-pixels"}[every exposed pixel].

## Check every exposed pixel of a focused button
%%%
tag := "controls-exposed-pixels"
%%%

A settings menu has two buttons. The last column of the second button still sends the first button's action. Checking the center misses this error. Both actions leave the menu open.

Import `Gamelib.Verification.InputParity`, `Gamelib.Interaction.Pointer.Sampling`.

```lean
namespace ControlsExamples.ButtonEdge
open Gamelib

def view (fixed : Bool) : RegionPanel Nat Unit Unit String :=
  ⟨⟨0,0,100,30⟩,[
    {id := 0,frame := ⟨0,0,50,30⟩,fallback := fun _ => some "audio"},
    {id := 1,frame := ⟨50,0,50,30⟩,fallback := fun _ => some "video",
     regions := if fixed then [] else [(⟨99,0,1,30⟩,fun _ => some "audio")]}]⟩

def game : Gamelib.System Unit String Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
def plan : FocusPlan Nat Unit String String where
  moves _ := [⟨0,"right",1⟩]
  activate _ i k :=
    if k == "ok" then some (if i == 0 then "audio" else "video") else none

def confirm (_ : Unit) (_ : Nat) := ["ok"]

def audit (fixed : Bool) :=
  let layout := view fixed
  let clicks := layout.pointerInputs [()]
  let check := layout.panel.firstHitIssue game plan confirm clicks
  (layout.panel.mixedController game plan 0).toOption.map fun ui =>
    ui.findStateIssue check (PanelInput.choices ["right"] clicks) 1

#guard (view false).panel.firstInputMismatch game plan
  (fun _ _ => [("ok",⟨(),(),(75,15)⟩)]) ((),1) == none
#guard audit false == some (.found [.key "right"] ((),1)
  (.mismatch ⟨"ok",⟨(),(),(99,0)⟩,.activate "video" 1,.activate 1 "audio" ()⟩))
#guard audit true == some .unreachable
end ControlsExamples.ButtonEdge
```

{name Gamelib.Panel.firstHitIssue}`Panel.firstHitIssue` checks required keys in order. For each key it compares all representative clicks that hit the focused widget. The first mismatch reports both responses and a concrete click. Here the bad column starts at (99, 0).

For several required keys, the checker tries the first key against each hit in probe order. If all agree, it compares each remaining key with the first hit. For `k` keys and `h` hits, both nonzero, this takes at most `h + k - 1` pair comparisons. {name Gamelib.Panel.firstHitIssue_eq}`Panel.firstHitIssue_eq` proves that the first failure matches a full scan in key order, then probe order.

An overlay removes covered pixels from the check. If no click hits the widget, the first required key gets a `.noHit` report. An exposed pixel with no binding counts as a mismatch. Return an empty key list for a widget that needs no confirmation check. Use {ref "controls-input-parity"}[explicit pairs] for buttons with intentionally different actions across regions.

{name Gamelib.Panel.HitCover.findHitIssue_sound}`Panel.HitCover.findHitIssue_sound` covers every allowed setup and every exposed destination pixel within the search guarantee. To open a menu with a secondary click and verify only primary clicks, supply the secondary representatives to `PanelInput.choices` and the primary representatives to `Panel.firstHitIssue`. Use {name Gamelib.RegionPanel.pointerInputs_hitCover}`RegionPanel.pointerInputs_hitCover` for each list.

## Open a dialog by click and close it by key
%%%
tag := "controls-mixed-dialog"
%%%

A click opens a settings dialog. The close key should return focus to the settings button. A background button stays visible and enabled while the dialog is open. Only the dialog can receive input.

Import `Gamelib.Interaction.Focus.MixedReplay`, `Gamelib.Verification.InputParity`, `Gamelib.Interaction.Pointer.Sampling`.

```lean
namespace ControlsExamples.MixedDialog
open Gamelib

def panel : Panel Nat Bool Unit Bool where
  viewport := ⟨0,0,120,30⟩
  widgets := [0,1,2].map fun i =>
    {id := i, frame := ⟨40*i,0,40,30⟩, visible := fun s => i != 2 || s,
     handle := fun _ _ => some (i == 1)}

def game : Gamelib.System Bool Bool String :=
  ⟨false,fun s a => if s == a then none else some ⟨a,[if a then "open" else "close"]⟩⟩

def plan (fixed : Bool) : FocusPlan Nat Bool String Bool where
  moves _ := []
  activate s _ k := if s && k == "back" then some (!fixed) else none
  inScope s i := !s || i == 2
  restore _ _ _ after := if after then 2 else 1

abbrev Event := PanelInput String Unit
def click (x : Nat) : Input Unit Unit Point2 := ⟨(),(),(x,15)⟩
def settings : Event := .click (click 60)
def ui (fixed : Bool) := (panel.mixedController game (plan fixed) 0).toOption

def play (inputs : List Event) := do
  let controller ← ui true
  let out ← controller.replay inputs
  return (out.state,out.signals)

#guard play [settings,.key "back"] == some ((false,1),["open","close"])
#guard play [settings,.click (click 20)] == none

def blocked := [settings,.click (click 20),.key "back"]
def backgroundBlocked : Bool :=
  match panel.replayMixedIndexed game (plan true) (false,0) blocked with
  | .ok _ => false
  | .error f =>
    f.index == 1 && f.input == .click (click 20) && f.issue == .outsideScope 0 &&
    f.before.state == (true,2) && f.before.signals == ["open"]

#guard backgroundBlocked
example (inputs : List Event) :
    panel.replayMixedIndexed game (plan true) (false,0) inputs =
      panel.replayMixed game (plan true) (false,0) inputs :=
  panel.replayMixedIndexed_eq game (plan true) (false,0) inputs

def replaceClick : Bool :=
  let initial := panel.beginMixed game (plan true) (false,0)
  match initial.feedUntil [settings,.click (click 20)] with
  | .ok _ => false
  | .error (opened,f) =>
    match opened.feed [.key "back"] with
    | .error _ => false
    | .ok closed =>
      f.index == 1 && f.issue == .outsideScope 0 &&
        opened.position == 1 && opened.current == (true,2) &&
        closed.position == 2 && closed.current == (false,1) &&
        closed.finish.signals == ["open","close"]

#guard replaceClick

example (first rest : List Event) :
    (((panel.beginMixed game (plan true) (false,0)).feed first).bind
      (fun next => next.feed rest)).map Panel.MixedCursor.finish =
    panel.replayMixed game (plan true) (false,0) (first ++ rest) := by
  rw [← Panel.MixedCursor.feed_append, Panel.beginMixed_feed]

def pairs (opened : Bool) (_ : Nat) := if opened then [("back",click 100)] else []
def audit (fixed : Bool) (inputs : List Event) :=
  (ui fixed).map fun controller =>
    controller.findStateIssue (panel.firstInputMismatch game (plan fixed) pairs) inputs 2

#guard audit false [.key "back"] == some .unreachable
#guard audit false [settings,.key "back"] == some (.found [settings] (true,2)
  ⟨"back",click 100,.error .rejected,.activate 2 false ()⟩)
#guard audit true [settings,.key "back"] == some .unreachable

-- Include all in-bounds click positions, with one representative per response.
def full (fixed : Bool) :=
  (panel.diagnoseMixedMismatch game (plan fixed) pairs 0 ["back"]
    (panel.pointerInputs [()]) 2).toOption

#guard full false == some (.found [.click ⟨(),(),(40,0)⟩] (true,2)
  ⟨"back",click 100,.error .rejected,.activate 2 false ()⟩)
#guard full true == some .unreachable
example {controller : System (Bool × Nat) (PanelInput String Unit) String}
    (built : panel.mixedController game (plan true) 0 = .ok controller)
    {x : Bool × Nat} (seen : controller.Reachable x) :
    game.Reachable x.1 ∧ x.2 ∈ panel.focusScope (plan true) x.1 :=
  panel.mixedController_reachable game (plan true) built seen
end ControlsExamples.MixedDialog
```

Use {name Gamelib.Panel.replayMixed}`Panel.replayMixed` to find the first rejected input.
Opening settings emits `"open"` and moves focus to widget 2. The next click hits
widget 0 behind the dialog. The {name Gamelib.MixedFailure}`MixedFailure` at
index 1 records `.outsideScope 0` and the opening signal. Replay stops before
the back key. {name Gamelib.Panel.replayMixed_error_iff}`replayMixed_error_iff`
relates the report to the accepted prefix.

For long runs of movement keys, {name Gamelib.Panel.replayMixedIndexed}`Panel.replayMixedIndexed`
reuses key bindings until a click or activation succeeds.
{name Gamelib.Panel.replayMixedIndexed_eq}`replayMixedIndexed_eq` proves agreement
on the entire result. To diagnose one input at a known state, use
{name Gamelib.Panel.mixedStepChecked}`Panel.mixedStepChecked`.

Start a recording with {name Gamelib.Panel.beginMixed}`Panel.beginMixed`.
Use {name Gamelib.Panel.MixedCursor.feedUntil}`MixedCursor.feedUntil` when
you want to replace a rejected input. The two-click batch stops at the
background click and returns the cursor just before it. The dialog is
still open with focus on widget 2. Pass the back key to
{name Gamelib.Panel.MixedCursor.feed}`MixedCursor.feed` on that cursor.
This closes the dialog without replaying the settings click.
{name Gamelib.Panel.MixedCursor.finish}`MixedCursor.finish` returns the
final state and both signals in order.

{name Gamelib.Panel.MixedCursor.feedUntil_error}`MixedCursor.feedUntil_error`
shows that the cursor position is the rejected input's index in the full
recording. The cursor retains the state and signals from all accepted inputs.
{name Gamelib.Panel.MixedCursor.feed_append}`MixedCursor.feed_append` shows
that splitting a batch preserves the result.
{name Gamelib.Panel.beginMixed_feed}`Panel.beginMixed_feed` relates the
finished recording to {name Gamelib.Panel.replayMixed}`Panel.replayMixed`.

{name Gamelib.Panel.mixedController}`Panel.mixedController` checks the layout and starting focus. A click must reach an enabled top widget in the current scope. The restore function receives the clicked widget, which can differ from the previous focus. A blocked click, rejected action or unavailable restore target rejects the recording.

The broken key tries to open the dialog again. The key alone cannot reach the dialog, so the first search reports `.unreachable`. Adding the settings click exposes the failure after one input. This search covers the listed inputs.

To search the entire viewport, pass `panel.pointerInputs` to {name Gamelib.Panel.diagnoseMixedMismatch}`Panel.diagnoseMixedMismatch`. The first representative for settings is (40, 0). The final comparison still uses the exact point (100, 15) from `pairs`. The search tries keys first, then representative clicks. Each setup input costs one step.

Two widgets that send the same action can restore different focus targets. {name Gamelib.Panel.pointerInputs_hitCover}`Panel.pointerInputs_hitCover` guarantees that representatives preserve both the hit widget and the binding on every screen. For rectangular regions, use {name Gamelib.RegionPanel.pointerInputs_hitCover}`RegionPanel.pointerInputs_hitCover` with the {ref "controls-sample-rectangular-controls-at-their-edges"}[boundary samples]. {name Gamelib.Panel.HitCover.diagnoseMixedMismatch_sound}`Panel.HitCover.diagnoseMixedMismatch_sound` extends shortest paths and exclusion bounds to every allowed combination of keys and viewport clicks.

{name Gamelib.Panel.mixedController_replay}`Panel.mixedController_replay` relates each accepted recording to a game replay with the same final game state and ordered signals. For a {ref "controls-input-parity"}[matching key and click], {name Gamelib.Panel.InputParity.replaceKey}`Panel.InputParity.replaceKey` also preserves the outcome of every subsequent input sequence.

## Keep focus after deleting a row
%%%
tag := "controls-keep-focus-after-deleting-a-row"
%%%

Deleting the middle row moves focus to the row that takes its place. Deleting the last row moves focus up one position. The default plan tries to keep the deleted ID and reports `.lostFocus`. Apply `keepFocusIndex` to opt into a fallback.

Import `Gamelib.Interaction.Focus.Restore`.

```lean
namespace ControlsExamples.KeepFocusAfterDeletingARow
open Gamelib

def files : Panel Nat (List Nat) Unit Nat where
  viewport := ⟨0,0,80,60⟩
  widgets := [10,20,30].zipIdx.map fun (i,n) =>
    { id := i, frame := ⟨0,20*n,80,20⟩
      visible := fun ids => ids.contains i
      handle := fun _ _ => some i }

def removeFile : System (List Nat) Nat Nat :=
  ⟨[10,20,30],fun ids i => some ⟨ids.erase i,[i]⟩⟩

def delete : FocusPlan Nat (List Nat) Unit Nat where
  moves _ := []
  activate _ i _ := some i

def followRow := files.keepFocusIndex delete

private def checkResult1 : Bool :=
  match files.controller removeFile followRow 20 with
    | .ok ui =>
      (ui.replay [()]).any (·.state == ([10,30],30)) &&
      (ui.replay [(),()]).any fun out => out.state == ([10],10) && out.signals == [20,30]
    | .error _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match files.focusStep removeFile followRow ([10],10) () with
    | .error (.lostFocus 10) => true
    | _ => false
#guard checkResult2
end ControlsExamples.KeepFocusAfterDeletingARow
```

The plan first tries its own `restore` target. If that fails, the fallback uses the previous zero-based position in `focusScope`. Both lists follow widget declaration order and skip hidden, disabled and out-of-scope controls. The selected position can change its screen coordinates. Keep unrelated controls outside this scope if they should never receive focus after deletion.

An empty scope still rejects the input. To allow deleting the final row, provide a live control such as a close button and set `restore` to its ID when the list becomes empty.

`keepFocusIndex_activation` proves the outcome for an accepted game action. `keepFocusIndex_replay` uses `System.runFrom_of_step` to show that every previously successful controller recording keeps its final state, focused ID and ordered signals. Previously rejected recordings can now succeed.

## Restore focus through nested dialogs
%%%
tag := "controls-restore-focus-through-nested-dialogs"
%%%

A player opens settings from button 1 and then opens a confirmation dialog from button 3. Closing the dialogs should return to 3 and then 1. The screen alone cannot distinguish which button opened it.

Import `Gamelib.Interaction.Focus.Modal`.

```lean
namespace ControlsExamples.RestoreFocusThroughNestedDialogs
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

private def checkResult1 : Bool :=
  match menu.modalController dialogs keys history 0 with
    | .error _ => false
    | .ok ui =>
      let openBoth := [next,enter,next,enter]
      (ui.replay openBoth).any (fun c => c.state == (⟨2,[3,1]⟩,4)) &&
      (ui.replay (openBoth ++ [back])).any (fun c => c.state == (⟨1,[1]⟩,3)) &&
      (ui.replay (openBoth ++ [back,back])).any (fun c =>
        c.state == (⟨0,[]⟩,1) && c.signals == [1,2,1,0])
#guard checkResult1
end ControlsExamples.RestoreFocusThroughNestedDialogs
```

Choose a `FocusEffect` from the previous screen, accepted action and resulting screen. Use `.push` to save the current widget, `.pop` to restore the most recent caller, `.stay` to preserve history and `.clear` to discard it when leaving the menu. Navigation moves leave the stack untouched.

On a pop, the saved widget must be visible, enabled and in scope on the destination screen. If it fails any check, the controller tries `FocusPlan.restore`. Other effects use `restore` directly. Use `Panel.modalStep` to inspect a failed key. A pop with no caller returns `.rejected`. An unavailable fallback returns `.lostFocus`. A failed step commits no state or events.

`modalStep_push` and `modalStep_pop` prove how successful opens and returns affect the stack when their targets are available. `modalController_replay` proves that successful key sequences end on a live widget and preserve the underlying game state and event order. The controller starts with an empty stack. Repeated pushes can produce infinitely many states even with a finite set of screens. Limit nesting in the game rules or use bounded search.

## Detect unbounded dialog nesting
%%%
tag := "controls-detect-unbounded-dialog-nesting"
%%%

A help button opens another copy of the same screen. Focus returns to the same button, so repeated presses can grow the caller stack without changing anything visible.

Import `Gamelib.Verification.Modal`.

```lean
namespace ControlsExamples.DetectUnboundedDialogNesting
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

private def checkResult1 : Bool :=
  match help.modalController game nav push 0 with
    | .error _ => false
    | .ok ui =>
      ui.focusOverflow [()] 2 2 == .cutoff &&
      ui.focusOverflow [()] 3 2 == .found [(),(),()] &&
      help.findFocusGrowth game nav push ui [()] 0 1 == some ([],[()]) &&
      help.nesting game nav push ui [()] 0 1 == .unbounded [] [()] &&
      help.nesting game nav push ui [()] 2 0 == .throughLimit 2 [(),()] &&
      help.nesting game nav push ui [] 0 0 == .bounded 0 []
#guard checkResult1
end ControlsExamples.DetectUnboundedDialogNesting
```

Use `Panel.nesting` with the matching controller for a combined check. Supply the permitted keys, a search limit and a loop limit. The search limit also bounds the setup for a loop. The theorem `nesting_sound` requires the controller construction as evidence.

:::table +header
*
  * Result
  * Guarantee for the supplied keys
*
  * `.bounded depth path`
  * The depth is the exact maximum over all finite replays. The path is a shortest witness.
*
  * `.unbounded setup loop`
  * Repeating the loop after the setup reaches arbitrarily large depths.
*
  * `.throughLimit depth path`
  * The depth is the maximum through the inclusive search limit. Longer paths remain undecided.
*
  * `.invalidCertificate`
  * Verification failed. The result gives no bound.
:::

Use `ui.focusOverflow keys limit depth` to find the shortest sequence that leaves *more than* `depth` saved callers. The initial screen has zero callers. The key limit is inclusive. A cutoff excludes overflow through that limit, while `.unreachable` excludes overflow at every depth for the supplied keys. Treat `.invalidCertificate` as inconclusive. See `System.focusOverflow_spec`.

Use `findFocusGrowth` with the controller from the same panel, game, plan and effect. The last two arguments bound the setup and loop lengths separately. A successful result contains both key lists. The setup reaches a screen and widget. Starting there with an empty stack, the loop must return to that screen and widget with at least one saved caller. It can close dialogs it opened, but cannot clear the stack or pop an earlier caller.

`findFocusGrowth_sound` proves that returned sequences meet both limits and pass `checkFocusGrowth`. Given the matching controller construction, `checkFocusGrowth_unbounded` proves that the setup followed by any number of loop repetitions succeeds. After `n` repetitions the stack holds at least `n` callers. A search that returns `none` leaves unbounded growth open. The search can explore a separate loop from each candidate entry point.
