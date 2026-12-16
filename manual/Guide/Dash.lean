import VersoManual
import Gamelib.Simulation.ClockCues
import Gamelib.Presentation.Feedback

open Verso.Genre Manual InlineLean
open Gamelib

#doc (Manual) "Show a dash recharge on the HUD" =>
%%%
tag := "dash"
%%%

A player spends two dash charges at tick 0.
Each charge takes three ticks to return.
The HUD should flash once when both return, even if the player immediately spends them again.

All times use the same tick unit.

# Record the inputs

Each accepted input emits the number of charges spent.
The player can spend both charges again at tick 3.
An attempt at tick 2 fails.

Import `Gamelib.Simulation.ClockCues`, `Gamelib.Presentation.Feedback`.

```lean
open Gamelib

def dash : Recharge := ⟨2,3,by decide⟩
def game :
    Gamelib.System (Recharge.Parallel dash) Nat Nat :=
  ⟨dash.parallelFull,fun s n =>
    (s.spend? n).map fun after => ⟨after,[n]⟩⟩

def attempt (tick : Nat) :=
  let start :=
    game.clockedRecording (.parallelRecharge dash)
  start.resume [⟨0,1⟩,⟨0,1⟩,⟨tick,2⟩]

#guard (attempt 2).toOption.isNone
#guard (attempt 3).toOption.isSome
```

# Find the return ticks

The clock emits a single restoration signal before the input at tick 3.
Reading the charge count only after that input would miss the return.
The second batch returns at tick 6.

Continue in the same file.

```lean
def returns := (attempt 3).toOption.map fun record =>
  let events := record.readCues (.parallelRestored dash) 0 7
  events.filterMap fun event =>
    match event.event with
    | .inl _ => some event.atTime
    | .inr _ => none

#guard returns == some [3,6]
```

The read window includes tick 0 and excludes tick 7.
The check above covers one recording.
For a guarantee about arbitrary states, use the forecast theorem.

{docstring Gamelib.System.Clock.Cues.parallelRestored_due}

# Check the flashes

Use the restoration tick as the occurrence ID because the clock emits at most one return signal per tick.
The HUD may flash immediately or one tick later.
Each rule requires exactly one flash.

Continue in the same file.

```lean
def flashRule (tick : Nat) : CueRule Nat String String :=
  ⟨⟨tick,tick⟩,"hud",["ready"],
    ⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩

def flashes (ticks : List Nat) :
    CuePlan Nat String String :=
  ⟨⟨[("ready",["hud"])]⟩,ticks.map flashRule⟩

def flash (cause tick : Nat) :
    Timed Nat (Cue Nat String String) :=
  ⟨tick,⟨cause,"hud","ready"⟩⟩

#guard returns.any fun ticks =>
  (flashes ticks).accepts 7 [flash 3 4,flash 6 6]

#guard returns.any fun ticks =>
  !(flashes ticks).accepts 7 [flash 3 3,flash 3 4,flash 6 6]
```

The first trace passes at the latest allowed tick for the first flash.
The second fails because two flashes refer to the same return.
The check covers cue timing, count and asset binding.
It does not measure the visibility of the rendered icon.


{docstring Gamelib.CuePlan.accepts}

{docstring Gamelib.CuePlan.bound}
