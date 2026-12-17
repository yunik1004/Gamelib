import VersoManual
import Gamelib.Core.Grouping
import Gamelib.Core.Memo
import Gamelib.Interaction.Contrast.Shared
import Gamelib.Interaction.Labels
import Gamelib.Interaction.Palette.Basic
import Gamelib.Interaction.Palette.Reachability
import Gamelib.Presentation.CaptionAlpha
import Gamelib.Presentation.CaptionDucking
import Gamelib.Presentation.CaptionFade
import Gamelib.Presentation.CaptionGain
import Gamelib.Presentation.CaptionLayers
import Gamelib.Presentation.CaptionLocale
import Gamelib.Presentation.CaptionLocale.Translation
import Gamelib.Presentation.CaptionLocaleRepair
import Gamelib.Presentation.CaptionMotion
import Gamelib.Presentation.CaptionPanel
import Gamelib.Presentation.CaptionRepair
import Gamelib.Presentation.CaptionSchedule
import Gamelib.Presentation.CaptionSync
import Gamelib.Presentation.CaptionTiming
import Gamelib.Presentation.Captions
import Gamelib.Time.Runs.Bookings
import Gamelib.Time.Runs.Duration
import Gamelib.Time.Runs.Enclosure
import Gamelib.Time.Capacity.Overload
import Gamelib.Presentation.Counter
import Gamelib.Presentation.LiveTimer
import Gamelib.Presentation.Localization
import Gamelib.Presentation.ProbabilityText
import Gamelib.Presentation.Timer
import Gamelib.Presentation.TimerCue
import Gamelib.Presentation.Wrapping
import Gamelib.Time.VoiceStealing.Playback
import Gamelib.Verification.Dialogue
import Gamelib.Verification.DialogueEndings
import Gamelib.Verification.DialogueText
import Gamelib.Verification.DialogueReward

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Dialogue, localization and captions" =>
%%%
tag := "text"
%%%

# Check branching dialogue
%%%
tag := "text-check-branching-dialogue"
%%%

A script maps each node to a spoken line, a menu or an ending. Use a finite node type and an exhaustive pattern match to give every destination a page. The script below tracks whether the player has a pass. The clerk offers the pass once. A second visit to the same menu lets the player return it and leave.

Import `Gamelib.Verification.Dialogue`.

```lean
namespace TextExamples.CheckBranchingDialogue
open Gamelib Gamelib.Dialogue

inductive Scene where
  | greeting | desk | departure
  deriving DecidableEq, Hashable

inductive Answer where
  | request | returnPass
  deriving DecidableEq

inductive Speaker where
  | clerk

inductive Message where
  | welcome | prompt | ask | giveBack | farewell
  deriving DecidableEq

inductive Signal where
  | issued | returned
  deriving DecidableEq

def request : Reply Scene Bool Answer Message Signal :=
  ⟨.request, .ask, .desk,
    [Effect.require (!·), Effect.update (fun _ => true), Effect.emit .issued]⟩

def giveBack : Reply Scene Bool Answer Message Signal :=
  ⟨.returnPass, .giveBack, .departure,
    [Effect.require id, Effect.update (fun _ => false), Effect.emit .returned]⟩

def visit (rows : List (Reply Scene Bool Answer Message Signal)) :
    Script Scene Bool Answer Speaker Message Unit Signal where
  start := .greeting
  initial := false
  page
    | .greeting => .line .clerk .welcome .desk
    | .desk => .menu .clerk .prompt rows
    | .departure => .ending .clerk .farewell ()

def script := visit [request, giveBack]
def answers := [Answer.request, .returnPass]
def path := [Input.advance, .choose Answer.request, .choose .returnPass]

#guard script.keys .desk == [.prompt, .ask, .giveBack]
#guard script.choices (.desk, false) == [(.request, .ask)]
#guard script.choices (.desk, true) == [(.returnPass, .giveBack)]
#guard (script.system.replay path).map (·.signals) == some [.issued, .returned]
#guard script.audit answers 4 == .unreachable
#guard (visit [request]).audit answers 2 == .found [.advance, .choose .request]
#guard (visit [request]).problem? answers (.desk, true) == some .empty
#guard script.audit [.request] 4 == .found [.advance, .choose .request]
end TextExamples.CheckBranchingDialogue
```

Use `script.line` for the speaker and message key. `keys` includes every reply label on that page, even if its guard fails. Collect the keys across pages and remove duplicates before checking {ref "text-check-translations-and-display-budgets"}[translation coverage]. `choices` returns only the visible input and label pairs in declaration order. A failed effect hides the reply and discards all state changes and signals from its batch. Replaying the selection applies the same effects to the current state.

`audit` counts each advance or choice as one input. The search distinguishes visits by node and game state. The last two searches reach the same menu with the pass in hand. Removing the return reply leaves the menu empty. Omitting its input from the audit list gives `.unlisted .returnPass`. A menu with multiple visible replies for one input gives `.duplicate` and rejects that input. Mutually exclusive replies may share an input.

- `.found path` gives a shortest playable path to a problem. Replay it and call `problem?` on the resulting state.
- `.cutoff` excludes problems through the supplied depth. Depth zero includes the opening page.
- `.unreachable` excludes menu problems in every reachable state. A valid menu can still lead into a loop. Check a specific ending with {ref "planning-find-a-reachable-goal"}[route search].
- `.invalidCertificate` gives no guarantee.

`Script.audit_spec` covers all playable inputs. If the supplied list misses an input, the search can report the menu where that input first becomes available. `Script.audit_unreachable` gives the corresponding guarantee for a reachable state.

# Find a missing or repeated quest reward
%%%
tag := "text-audit-grant"
%%%

When enabled, both replies lead to the same ending with identical game state. The clerk hands out a pass on the first branch. Change the effects on the second branch to test a missing grant, a duplicate and a corrected script.

Import `Gamelib.Verification.DialogueReward`.

```lean
namespace TextExamples.Grant
open Gamelib Gamelib.Dialogue

def script (other : List (Effect Unit String)) :
    Script Bool Unit Bool Unit String Unit String where
  start := false
  initial := ()
  page
    | false => .menu () "desk"
        [⟨false,"collect",true,[.emit "pass"]⟩,⟨true,"express",true,other⟩]
    | true => .ending () "exit" ()

def actions := [false,true]
def grant (event : String) := event == "pass"
def required (_ _ : Unit) := true
def audit ops := (script ops).auditReward actions grant required 2
def inspect ops := (script ops).inspectReward actions grant required [.choose true]

#guard audit [] == .found [.choose true]
#guard (inspect []).diagnostic == some .missing
#guard (inspect [.emit "pass",.emit "pass"]).diagnostic == some .duplicate
#guard audit [.emit "pass"] == .unreachable
#guard inspect [.emit "pass"] == .passed ((true,()),1)
#guard inspect [.require (fun _ => false)] == .rejected 0 ((false,()),0) (.choose true)
end TextExamples.Grant
```

Use `inspectReward` to check a recorded path. It stops on an opening fault, a rejected input or the first accepted input that causes a fault. Input indices start at zero. Match the report to distinguish rejection from success. Both give `none` through `diagnostic`. The state includes the grant count capped at two. Use `rewardIssue?` on a successful replay if only its final page and accumulated signals matter.

The search keeps separate counts for zero, one and multiple grants at each page and state. A second grant fails even before an ending. Only endings selected by `required` need a grant. Menu errors take priority. A cutoff covers the supplied input depth. Check {ref "text-check-whether-every-conversation-ends"}[termination] separately.

# Check whether every conversation ends
%%%
tag := "text-check-whether-every-conversation-ends"
%%%

A dialogue can offer an exit from every state and still let the player repeat a question forever. Use `Script.completion` to distinguish that case from a branch that loses all access to an ending.

Import `Gamelib.Verification.DialogueEndings`.

```lean
namespace TextExamples.CheckWhetherEveryConversationEnds
open Gamelib.Dialogue

inductive Place where
  | lobby | desk | outside
  deriving DecidableEq, Hashable

inductive ReplyId where
  | ask | leave
  deriving DecidableEq

def visit (afterQuestion exit : Place) :
    Script Place Unit ReplyId Unit Nat Unit Unit where
  start := .lobby
  initial := ()
  page
    | .lobby => .line () 0 .desk
    | .desk => .menu () 1 [
        ⟨.ask, 2, afterQuestion, []⟩, ⟨.leave, 3, exit, []⟩]
    | .outside => .ending () 4 ()

def answers := [ReplyId.ask, .leave]
#guard (visit .desk .outside).completion answers 3 ==
  .loop [.advance] [.choose .ask] [.choose .leave]
#guard (visit .desk .desk).completion answers 3 == .trapped []
#guard (visit .outside .outside).completion answers 3 ==
  .bounded [.advance, .choose .ask] [.advance, .choose .ask]
end TextExamples.CheckWhetherEveryConversationEnds
```

In the first script the player can ask any number of times, then leave. In the second, even the opening page has no route to an ending. The empty path identifies that starting state. The third script always ends after two inputs.

:::table +header
*
  * Result
  * What the check establishes
*
  * `.menu path`
  * Replay the path and call `problem?` to diagnose the menu before checking endings.
*
  * `.trapped path`
  * After this path, no playable continuation reaches an ending.
*
  * `.loop setup cycle escape`
  * Every reachable state has an exit. After setup the nonempty cycle returns to the same page and game state. Repeat it any number of times before taking the escape.
*
  * `.bounded shortest longest`
  * Both paths reach endings. Every playable prefix can finish. No path exceeds the longest length, and every path of that length ends.
*
  * `.cutoff`
  * The search needs more depth to classify the conversation.
*
  * `.invalidCertificate`
  * The result failed validation. Draw no conclusion about termination.
:::

The limit bounds the depth needed to discover states. A shortcut can make this smaller than the longest playable conversation. The check counts successful inputs, including line advances. It assumes the player continues to supply inputs. It treats all declared endings as goals.

`Script.completion_spec` proves the result guarantees. `Script.loop_ends` proves that replaying the setup, any finite number of cycles and then the escape reaches an ending. Returning to the same page with different game state does not by itself form a cycle.

# Find the choice that closes a route
%%%
tag := "text-find-the-choice-that-closes-a-route"
%%%

Use `Script.endingAccess` to select endings by result and final state. Here the player can leave the archive with or without a copy. Both replies lead to the same page.

Import `Gamelib.Verification.DialogueEndings`.

```lean
namespace TextExamples.FindTheChoiceThatClosesARoute
open Gamelib Gamelib.Dialogue

inductive ReplyId where
  | leave | copy
  deriving DecidableEq

def archive : Script Nat Bool ReplyId Unit Nat Nat Unit where
  start := 0
  initial := false
  page
    | 0 => .line () 10 1
    | 1 => .menu () 11 [
        ⟨.leave, 12, 2, []⟩,
        ⟨.copy, 13, 2, [Effect.update (fun _ => true)]⟩]
    | _ => .ending () 14 7

def replies := [ReplyId.leave, .copy]
#guard archive.endingAccess replies (fun r copied => r == 7 && copied) 2 ==
  .lost [.advance, .choose .leave] [.choose .copy]
#guard archive.endingAccess replies (fun r _ => r == 7) 2 ==
  .available [.advance, .choose .leave]
#guard archive.endingAccess replies (fun r _ => r == 8) 2 == .impossible
end TextExamples.FindTheChoiceThatClosesARoute
```

For `.lost path alternative`, replay `path.dropLast` and then `alternative`. This gives a shortest way to reach an accepted ending from the last decision. Taking the final input of `path` instead rules out every accepted ending, even if another ending remains possible.

`.available shortest` gives a shortest route from the opening and guarantees a route from every reachable state. The player can still loop. `.impossible` rules out every route from the opening. As with `completion`, handle `.menu`, `.cutoff` and `.invalidCertificate` before drawing conclusions about endings.

`Script.endingAccess_spec` proves these guarantees for every playable input sequence. `Script.lost_alternative` proves that replaying the replacement from the opening succeeds and that no extension of the original path succeeds. The depth limit applies to discovery from the opening. A route from the last decision can take more inputs if a shortcut reaches later pages from the opening.

# Find a missing translation during play
%%%
tag := "text-find-a-missing-translation-during-play"
%%%

Use `Script.auditText` to find the shortest input sequence that exposes a menu or text error. This script has a French prompt and ending, but the French label for the only reply is missing.

Import `Gamelib.Verification.DialogueText`.

```lean
namespace TextExamples.FindAMissingTranslationDuringPlay
open Gamelib Gamelib.Dialogue

def tour : Script Nat Unit Unit Unit Nat Unit Unit where
  start := 0
  initial := ()
  page
    | 0 => .line () 0 1
    | 1 => .menu () 1 [⟨(),2,2,[]⟩]
    | _ => .ending () 3 ()

def messages : Localization String Nat Unit where
  locales := ["en","fr"]
  keys := [0,1,2,3]
  parameters _ := []
  entries := [
    (("en",0),[.literal "Welcome"]), (("fr",0),[.literal "Bienvenue"]),
    (("en",1),[.literal "Ready?"]), (("fr",1),[.literal "Prêt ?"]),
    (("en",2),[.literal "Go"]),
    (("en",3),[.literal "Done"]), (("fr",3),[.literal "Terminé"])]

def screen : TextPlan Nat Unit Unit String Nat Unit where
  catalog := messages.prepare
  locales := messages.locales
  value _ _ _ _ := none
  measure _ _ _ := String.length
  limit _ _ row := if row.action.isSome then 8 else 16

#guard tour.auditText [()] screen 2 == .found [.advance]
#guard ((tour.system.replay [.advance]).bind fun out =>
  tour.textIssue? [()] screen out.state) ==
    some (.display "fr" ⟨some (),2⟩ .missing)

def fixed := {messages with entries := (("fr",2),[.literal "Aller"]) :: messages.entries}
#guard tour.auditText [()] {screen with catalog := fixed.prepare} 2 == .unreachable
end TextExamples.FindAMissingTranslationDuringPlay
```

`TextPlan` supplies slot values, a metric and a limit for each state, locale and row. The example counts characters. Supply a font measurement for pixel limits. The line uses `action := none`. Reply labels use the state before the player chooses a reply. The audit checks menu errors first at each state, then checks each requested locale in list order, starting with the line. An empty locale list gives `.noLocales`.

`auditText_spec` proves that a found path is shortest. A cutoff excludes errors through the given depth. An invalid certificate gives no guarantee. After an exhaustive search returns `.unreachable`, `auditText_render` proves that each visible row renders nonblank and fits its budget on every playable visit. `textIssue_display` ties each reported error to a visible row and its render result.

Use `Localization.issues` separately for undeclared entries and missing translations on hidden or unreachable branches. For other state checks, `Script.auditWhere_spec` extends the same shortest-path guarantee to a predicate that flags every menu error.

# Check for indistinguishable replies
%%%
tag := "text-check-for-indistinguishable-replies"
%%%

Two replies can fit the display and still look alike. Use `auditLabels` when players rely on the text to distinguish choices. Supply a comparison function for each locale. Here the menu draws every label in uppercase, so the player sees two buttons marked “READ”.

Import `Gamelib.Verification.DialogueText`.

```lean
namespace TextExamples.CheckForIndistinguishableReplies
open Gamelib Gamelib.Dialogue

def library : Script Bool Unit Bool Unit Nat Unit Unit where
  start := false
  initial := ()
  page
    | false => .menu () 0 [⟨false,1,true,[]⟩, ⟨true,2,true,[]⟩]
    | true => .ending () 3 ()

def copy : Localization String Nat Unit where
  locales := ["en"]
  keys := [0,1,2,3]
  parameters _ := []
  entries := [
    (("en",0),[.literal "Choose a book"]),
    (("en",1),[.literal "Read"]),
    (("en",2),[.literal "READ"]),
    (("en",3),[.literal "Opening book"])]

def screen : TextPlan Bool Unit Bool String Nat Unit where
  catalog := copy.prepare
  locales := copy.locales
  value _ _ _ _ := none
  measure _ _ _ := String.length
  limit _ _ _ := 20

def upper (_ : String) := String.toUpper
#guard library.auditText [false,true] screen 1 == .unreachable
#guard library.auditLabels [false,true] screen upper 1 == .found []
#guard library.labelIssue? [false,true] screen upper (false,()) ==
  some (.conflict "en" ⟨false,1,"Read"⟩ ⟨true,2,"READ"⟩)
end TextExamples.CheckForIndistinguishableReplies
```

The check compares visible replies after slot substitution. It excludes the prompt and compares each locale separately. Pass `fun _ text => text` for exact equality. The comparison function affects equality alone. If capitalization changes the width, apply it inside `TextPlan.measure` too.

At each state, menu and rendering errors take priority. `labelIssue_conflict` proves that the two reported labels belong to different inputs and compare equal. `auditLabels_spec` gives the shortest path guarantee. After `.unreachable`, `auditLabels_visible` proves every visible reply has a label in each requested locale. `auditLabels_unique` proves that equal labels identify the same input on every playable visit.

`labelIssue_conflict_iff` gives the priority rule. All text checks must pass. The first locale with an ambiguous reply takes priority, even if another locale has a conflict earlier in the menu. Within that locale, the check stops at the first reply whose normalized label already identifies a different action.

The label check uses `keyConflictIndexed?` with the normalized text as the key and the action as the value. It keeps the first original label for each key.

## Apply scene labels before menu defaults
%%%
tag := "text-first-label-per-key"
%%%

The shop changes the confirm prompt to “Buy” and hides the help prompt. Put the scene overrides before the default rows. Keep an explicit omission distinct from an unknown key.

Import `Gamelib.Core.Grouping.Memo`.

```lean
namespace TextExamples.SceneLabels
open Gamelib

def shop : List (String × Option String) :=
  [("confirm",some "Buy"),("help",none)]

def defaults : List (String × Option String) :=
  [("confirm",some "Select"),("help",some "Help"),("back",some "Back")]

def labels := firstByKey Prod.fst Prod.snd (shop ++ defaults)

#guard labels["confirm"]? == some (some "Buy")
#guard labels["help"]? == some none
#guard labels["back"]? == some (some "Back")
#guard labels["exit"]? == none
end TextExamples.SceneLabels
```

Build the table once and reuse it for each prompt. With lawful key equality, `firstByKey_eq` proves that each lookup returns the value of the first matching row. Use {ref "text-first-key-conflict"}[a conflict check] when different values for the same key indicate an error.

## Group subtitle lines by speaker
%%%
tag := "text-group-lines-by-speaker"
%%%

A dialogue log alternates between speakers. Keep every line in delivery order for each speaker, including repeated lines.

Import `Gamelib.Core.Grouping.Hashed`.

```lean
namespace TextExamples.SpeakerLines
open Gamelib

def dialogue := [("Ada","Wait."),("Pip","Here?"),("Ada","Now."),("Ada","Wait.")]
def lines := groupValuesByKey Prod.fst Prod.snd dialogue

#guard lines.getD "Ada" [] == ["Wait.","Now.","Wait."]
#guard lines.getD "Pip" [] == ["Here?"]
#guard lines["Sol"]? == none
end TextExamples.SpeakerLines
```

The first function chooses the key. The second chooses what to store. Pass `id` to keep complete rows. With lawful key equality, `groupValuesByKey_lookup` proves that each lookup with an empty default gives the same list as filtering the input by key and mapping the second function over the matches.

The hash table preserves order within each group. To visit speakers in order of first appearance, keep a separate list of distinct keys. For keys in sorted order, use `groupByKey` from `Gamelib.Core.Grouping.Ordered`. Hash collisions can slow down lookups.

## Find the first conflicting value for a key
%%%
tag := "text-first-key-conflict"
%%%

Suppose a controls menu assigns two actions to each of two buttons. The first conflict appears when row 2 changes the action for B. Row 3 later changes the action for A. Indices start at zero.

Import `Gamelib.Core.Grouping`.

```lean
namespace TextExamples.FirstConflict
open Gamelib

def bindings : List (String × String) :=
  [("A","Jump"), ("B","Run"), ("B","Back"), ("A","Select")]

#guard keyConflictIndexed? Prod.fst Prod.snd bindings ==
  some (("B","Run"), ("B","Back"))
#guard conflictingPairsBy Prod.fst Prod.snd bindings == [(0,3),(1,2)]
#guard !consistentBy Prod.fst Prod.snd bindings

example (extra : List (String × String)) :
    keyConflictIndexed? Prod.fst Prod.snd (bindings ++ extra) =
      some (("B","Run"), ("B","Back")) := by
  have hit : keyConflictIndexed? Prod.fst Prod.snd bindings =
      some (("B","Run"), ("B","Back")) := by
    rw [keyConflictIndexed?_spec]
    decide
  rw [keyConflictIndexed?_eq_some_iff] at hit ⊢
  exact hit.append extra

end TextExamples.FirstConflict
```

Use `keyConflictIndexed?` to stop at the first disagreement. It stores one row per distinct key. Use `conflictingPairsBy` to list every pair of positions, ordered by the first index and then the second. The first pair in that list can refer to a later disagreement.

`keyConflictIndexed?_eq_some_iff` identifies the two rows. Before the second row, every key has a single value. The first row is the earliest occurrence of the second row’s key. Appending bindings preserves this pair. Inserting a row before the disagreement can change it.

For ordered keys, `keyConflict?` uses a tree map. When both searches apply and the order is lawful, `keyConflictIndexed?_eq` proves they return the same pair. For hashable keys, `keyConflictIndexed?_eq_none_iff` proves the search returns `none` exactly when `consistentBy` succeeds.

# Translations and layout
%%%
tag := "text-translations-and-layout"
%%%

## Display a countdown across pauses
%%%
tag := "text-display-a-countdown-across-pauses"
%%%

A timer runs at 60 ticks per second and displays tenths. Elapsed time rounds down. Remaining time rounds up so that the last active tick still shows time left.

Import `Gamelib.Presentation.Timer`.

```lean
namespace TextExamples.DisplayACountdownAcrossPauses
open Gamelib

def timer : TimerFormat := { ticksPerSecond := 60, places := 1, layout := .minutes }
#guard timer.render (timer.elapsed 3599) == "0:59.9"
#guard timer.render (timer.remaining 3600 3599) == "0:00.1"
#guard timer.render (timer.remaining 3600 3600) == "0:00.0"

def pauses := PausePlan.prepare [⟨2,12,by decide⟩,⟨5,15,by decide⟩]
def idx := pauses.index
def label (wall : Nat) := timer.render (timer.countdown idx 60 wall)

#guard label 0 == "0:01.0"
#guard timer.nextChange idx 60 0 == some 19
#guard label 18 == "0:01.0"
#guard label 19 == "0:00.9"
#guard label 73 == "0:00.0"
#guard timer.nextChange idx 60 73 == none

example (wall : Nat) : (label wall).length ≤ (label 0).length :=
  timer.render_length_mono (timer.countdown_anti idx 60 (Nat.zero_le wall))
end TextExamples.DisplayACountdownAcrossPauses
```

The deadline is an absolute tick on the active clock. For a duration starting at wall tick `start`, use `idx.elapsed start + duration`. The two pauses cover 13 wall ticks in total. The first change needs six active ticks and occurs at wall tick 19. `nextChange_spec` proves the displayed count stays constant until the returned tick, then decreases. A result of `none` means the countdown stays at zero.

Use `.seconds`, `.minutes` or `.hours` for the leading field. Hours can exceed 24 and leading minutes can exceed 59. Set `separator` and `decimalMark` for the locale. `render_length_mono` lets the initial countdown label set a character budget for later labels. It measures Unicode code points.

## Trigger countdown warnings across skipped frames
%%%
tag := "text-trigger-countdown-warnings-across-skipped-frames"
%%%

A warning flashes and a chime plays when a timer reaches one second. The game pauses from wall tick 2 through tick 6. A frame that jumps from tick 1 to tick 14 still receives both warnings at tick 9 and the expiry event at tick 13.

Import `Gamelib.Presentation.TimerCue`.

```lean
namespace TextExamples.TriggerCountdownWarningsAcrossSkippedFrames
open Gamelib

def timer : TimerFormat := { ticksPerSecond := 4 }
def idx := (PausePlan.prepare [⟨2,7,by decide⟩]).index
def cues : List (TimerFormat.Cue String) :=
  [⟨0,"expire"⟩,⟨1,"flash"⟩,⟨2,"ready"⟩,⟨1,"chime"⟩]
def events := timer.scheduleCues idx 0 8 cues
def first := Timed.drain events 1
def nextFrame := Timed.drain first.2 14

#guard first.1 == [⟨0,"ready"⟩]
#guard nextFrame.1 == [⟨9,"flash"⟩,⟨9,"chime"⟩,⟨13,"expire"⟩]
#guard nextFrame.2 == []
#guard Timed.between events 9 14 == [⟨13,"expire"⟩]
end TextExamples.TriggerCountdownWarningsAcrossSkippedFrames
```

Pass a wall start tick and a duration in active ticks to `scheduleCues`. Thresholds use displayed units, so one second corresponds to 10 units when `places` is 1. A cue fires at the first tick at or below its threshold, including the start tick. Events at the same tick retain declaration order, including duplicates.

Schedule once for a fixed pause plan. On each frame, pass the remaining queue to `Timed.drain` with the current wall tick. It stops at the first future event. On a chronological queue, the first list contains all due events and the second contains only future events. For an unsorted queue, an earlier event can remain behind a later one. `Timed.drain_append` proves that joining both lists always recovers the input. `Timed.drain_next` proves that consecutive calls with nondecreasing timestamps deliver exactly the events after the previous timestamp through the new one. `scheduleCues_between` relates that batch to every threshold crossed by the displayed count.

## Handle pauses during live play
%%%
tag := "text-handle-pauses-during-live-play"
%%%

When the player can pause at any moment, initialize the timer with a wall timestamp and an active duration. Each update takes a wall-time delta and the pause status for that interval. Split the interval at each pause or resume.

Import `Gamelib.Presentation.LiveTimer`.

```lean
namespace TextExamples.HandlePausesDuringLivePlay
open Gamelib

def timer : TimerFormat := { ticksPerSecond := 4 }
def cues : List (TimerFormat.Cue String) :=
  [⟨2,"ready"⟩,⟨1,"warning"⟩,⟨0,"expire"⟩]
def initial := timer.beginLive 10 8 cues
def playing := initial.1.advance 2 false
def paused := playing.1.advance 5 true
def resumed := paused.1.advance 7 false

#guard initial.2 == [⟨10,"ready"⟩]
#guard paused.2 == []
#guard timer.render (timer.remaining 8 paused.1.active) == "2"
#guard resumed.2 == [⟨19,"warning"⟩,⟨23,"expire"⟩]

def idx := (PausePlan.prepare [⟨12,17,by decide⟩]).index
#guard timer.liveAt 10 8 cues idx 17 == paused.1
#guard timer.scheduleCues idx 10 8 cues == initial.2 ++ playing.2 ++ paused.2 ++ resumed.2
end TextExamples.HandlePausesDuringLivePlay
```

Keep the first result as the next state and deliver the second result as wall-timestamped events. The pending queue uses active ticks relative to the start. Pausing advances only the wall clock. When restoring a session, `liveAt` assumes all cues through the requested timestamp have already fired. A timestamp before the start returns the state just after initialization.

`beginLive_spec` and `advance_spec` prove agreement with a pause plan that matches the recording. This covers event order, timestamps and the remaining queue, including a frame that crosses several thresholds.

## Show an exact fraction
%%%
tag := "text-show-an-exact-fraction"
%%%

Use `Rat` for rates and probabilities. Its default string representation reduces fractions and omits the denominator for integers.

Import `Gamelib.Presentation.Localization`.

```lean
namespace TextExamples.ShowAnExactFraction
open Gamelib

def chance (rate : Rat) :=
  TextPart.format [.literal "Chance ", .slot ()] (fun _ => toString rate)

#guard chance (2/6) == "Chance 1/3"
#guard chance (7/8) == "Chance 7/8"
#guard chance (3/3) == "Chance 1"
end TextExamples.ShowAnExactFraction
```

For a list of rewards, {ref "finite-check-displayed-reward-probabilities"}[check the displayed probabilities] against the weighted draw table.

## Size a translated probability label
%%%
tag := "text-size-a-translated-probability-label"
%%%

Reserve six characters for any probability with a reduced denominator up to 100. The fraction `99/100` fills that slot. Raising the limit to 101 adds a character because `100/101` has three numerator digits.

Import `Gamelib.Presentation.ProbabilityText`.

```lean
namespace TextExamples.SizeATranslatedProbabilityLabel
open Gamelib

def rewards : Distribution String :=
  ⟨[("gem",2),("coin",4)],by decide⟩

#guard toString (rewards.probability (· == "gem")) == "1/3"

example (event : String → Bool) :
    (toString (rewards.probability event)).length ≤ 3 :=
  ProbabilityText.distribution_length_le rewards event

def chanceLabel : List (TextPart Unit) := [.literal "Chance ",.slot ()]

#guard TextPart.extent chanceLabel String.length (fun _ => ProbabilityText.budget 100) == 13
#guard TextPart.format chanceLabel (fun _ => toString (99/100 : Rat)) == "Chance 99/100"

example (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) (bound : p.den ≤ 100) :
    (TextPart.format chanceLabel (fun _ => toString p)).length ≤ 13 :=
  (ProbabilityText.extent_iff chanceLabel (fun _ => 100) (by decide) 13).mp
    (by decide) (fun _ => p) (fun _ _ => ⟨lo,hi,bound⟩)
end TextExamples.SizeATranslatedProbabilityLabel
```

Use each translation's parts with `TextPart.extent`. It counts literal characters and every occurrence of a slot. `ProbabilityText.extent_iff` proves the size is exact when different slots vary independently over all probabilities within their positive denominator limits. Linked values such as complementary outcomes may need less space. For proportional fonts, measure the rendered text separately.

For a weighted table, the sum of the weights bounds every event's reduced denominator. A particular table may never produce the longest fraction. A limit of zero admits no probability, so `budget 0` returns zero. The probability zero itself displays as `0` and has denominator one.

## Format a balance and size its text slot
%%%
tag := "text-format-a-balance-and-size-its-text-slot"
%%%

Show up to 12 integer digits in the wallet. For larger balances, keep four significant digits on the HUD and show the exact amount in the details panel. The widest label can occur before the maximum balance.

Import `Gamelib.Presentation.Counter`, `Gamelib.Presentation.Localization`.

```lean
namespace TextExamples.FormatABalanceAndSizeItsTextSlot
open Gamelib

def wallet : CounterFormat := { fullDigits := 12, places := 3 }
def label : List (TextPart Unit) := [.literal "Coins ", .slot ()]

#guard wallet.render 999999999999 == "999,999,999,999"
#guard (wallet.scientific? 999999999999).isNone
#guard wallet.scientific? 1000000000000 == some ⟨1000,12⟩
#guard wallet.render 1000000000000 == "1.000e+12"
#guard CounterFormat.nearest? 125 10 == some 13
#guard (CounterFormat.nearest? 125 0).isNone
#guard wallet.render 9999500000000 == "1.000e+13"
#guard wallet.detail 9999500000000 == "9,999,500,000,000"
#guard TextPart.format label (fun _ => wallet.render 1234500000000) == "Coins 1.235e+12"
#guard TextPart.extent label String.length (fun _ => wallet.budget (10^13)) == 21

example (balance : Nat) (h : balance ≤ 10^13) :
    (wallet.render balance).length ≤ wallet.budget (10^13) :=
  wallet.render_le_budget h
end TextExamples.FormatABalanceAndSizeItsTextSlot
```

`render` uses scientific notation when a positive balance has more digits than both `fullDigits` and `places`.
{name Gamelib.CounterFormat.scientific?}`scientific?` returns `none` for every balance that `render` shows in full, including zero.
At one trillion it returns coefficient 1000 and exponent 12. With three places after the decimal mark, the HUD shows `1.000e+12`.

{name Gamelib.CounterFormat.nearest?}`nearest?` returns the rounded number of units. With units of ten, 125 rounds up to 13 units. A unit of zero gives `none`.
`scientific_spec` proves the coefficient has the requested precision, including a carry into the next exponent. `error_bound` limits the error in `represented` to half the original rounding unit. Use the original balance for purchases and saves.

Set `groupMark` to the empty string to disable grouping. Customize `decimalMark` and `exponentMark` for each locale. `detail_value` proves that the decimal digits recover the original balance if the grouping mark contains no digits. `budget` bounds the HUD string in Unicode code points for a given maximum. Measure the rendered text separately for proportional fonts.

## Check translations and display budgets
%%%
tag := "text-check-translations-and-display-budgets"
%%%

Declare each message key and the slots it needs. The translation can reorder those slots. In this score display, the second translation puts the score before the name.

Import `Gamelib.Presentation.Localization`.

```lean
namespace TextExamples.CheckTranslationsAndDisplayBudgets
open Gamelib

inductive Field where
  | player | score
  deriving DecidableEq

def scores : Localization String Nat Field where
  locales := ["en","fr"]
  keys := [1]
  parameters := fun _ => [.player,.score]
  entries := [
    (("en",1),[.slot .player,.literal ": ",.slot .score]),
    (("fr",1),[.slot .score,.literal " / ",.slot .player])]

def values : Field → Option String
  | .player => some "Lee"
  | .score => some "42"

#guard scores.issues == []
#guard (scores.prepare.render "en" 1 values String.length 7).toOption == some "Lee: 42"
#guard scores.audit (fun _ _ => [values]) (fun _ _ => String.length) (fun _ _ => 7) ==
  [.sample "fr" 1 0 (.overflow 8 7)]
end TextExamples.CheckTranslationsAndDisplayBudgets
```

`Localization.issues` checks that both declaration lists are nonempty and contain no duplicates. Each declared pair needs one translation, and every translation needs a declared pair. `lookup_iff` requires a permutation of the slot list, so repeating a slot changes the required count. Use separate keys for plural forms or other variants that need different slots.

Keep `scores.prepare` for repeated lookups. `Localizer.render` reports the first unbound slot, rejects strings empty after trimming ASCII whitespace and measures the substituted text. Supply the metric for the target display. `String.length` counts Unicode code points and `String.utf8ByteSize` counts bytes. Neither measures the width of rendered glyphs.

`Localization.audit` reports table errors first. Once the table passes, it requires at least one set of values for each locale and key. Indices start at zero within each pair. `audit_iff` and `render_iff` describe exactly what the supplied samples establish.

For a bound on every possible substitution, give each slot a maximum length. Here the score display fits in 14 code points whenever the name uses at most eight and the score at most four.

Import `Gamelib.Presentation.Localization`.

```lean
namespace TextExamples.CheckTranslationsAndDisplayBudgets2
open Gamelib

def line : List (TextPart Bool) := [.slot false,.literal ": ",.slot true]
def cap (isScore : Bool) := if isScore then 4 else 8

example (value : Bool → String) (h : ∀ k, (value k).length ≤ cap k) :
    (TextPart.format line value).length ≤ 14 := by
  exact Nat.le_trans (TextPart.format_length_le line value cap (fun k _ => h k)) (by decide)
end TextExamples.CheckTranslationsAndDisplayBudgets2
```

`TextPart.extent` charges each slot occurrence. Use `format_bytes_le` for byte budgets. For a custom metric, `format_le` requires proof that the empty string measures zero and joining two strings costs at most the sum of their measurements.

## Fit translated dialogue into a text box
%%%
tag := "text-fit-translated-dialogue-into-a-text-box"
%%%

Use `Localizer.substitute` to validate the translation and fill its slots before choosing line breaks. Give `LineWrap.fit` an ordered list of tokens, a test for one complete line and a maximum line count. Each token stays intact.

This example uses single spaces between words and counts code points. The substituted name fits on the first line. A longer name may need its own line.

Import `Gamelib.Presentation.Localization`, `Gamelib.Presentation.Wrapping`.

```lean
namespace TextExamples.FitTranslatedDialogueIntoATextBox
open Gamelib

def prompts : Localization String Nat Unit where
  locales := ["en"]
  keys := [0]
  parameters := fun _ => [()]
  entries := [(("en", 0), [.literal "Welcome ", .slot (), .literal " to camp"])]

def fits (words : List String) := decide ((String.intercalate " " words).length ≤ 12)

private def checkResult1 : Bool :=
  match prompts.prepare.substitute "en" 0 (fun _ => some "Mira") with
    | .error _ => false
    | .ok text =>
      (LineWrap.fit fits (text.splitOn " ") 2).toOption ==
        some [["Welcome", "Mira"], ["to", "camp"]]
#guard checkResult1

private def checkResult2 : Bool :=
  match LineWrap.fit fits ["Welcome", "Alexandra", "to", "camp"] 2 with
    | .error (.overflow 3 2) => true
    | _ => false
#guard checkResult2
end TextExamples.FitTranslatedDialogueIntoATextBox
```

Choose token boundaries for the language and content. For example, keep an icon together with its caption or reject a candidate line that starts with closing punctuation. Supply a font measurement function if the box uses pixel widths. The library does not infer word boundaries or glyph widths.

`LineWrap.wrap` minimizes the line count and prefers longer first lines on ties. It considers every possible contiguous line, including cases where a short line fails but a longer one passes. It tests at most one candidate per contiguous interval. The cost of measuring each candidate depends on the supplied test. Use separate calls for paragraphs with mandatory breaks.

`wrap_sound` proves that every line passes, concatenation restores the input tokens and no valid layout uses fewer lines. `wrap_none_iff` explains `.noLayout` when no partition works. `.overflow needed limit` reports the minimum required count when a layout exists but the box is too short. `fit_iff` proves that fitting succeeds exactly when a valid layout meets the limit. Empty input needs zero lines.

## Size one dialogue box for several translations
%%%
tag := "text-size-one-dialogue-box-for-several-translations"
%%%

Use `LineWrap.Box.minimumWidth` when the line count is fixed and the width is still open. Use `LineWrap.sharedWidth` to size a box for several samples. Each sample can use its own line limit, break rules and measurement function.

In this example, the English label needs four code points per line. The French label needs nine because the second line contains both “la” and “partie”.

Import `Gamelib.Presentation.Wrapping`.

```lean
namespace TextExamples.SizeOneDialogueBoxForSeveralTranslations
open Gamelib.LineWrap

def label (locale : String) : Box String where
  tokens := if locale == "fr" then ["Charger", "la", "partie"] else ["Load", "game"]
  limit := 2
  measure := fun words => (String.intercalate " " words).length

#guard (label "en").minimumWidth.toOption == some 4
#guard sharedWidth label ["en", "fr"] == .sized "fr" 9
#guard ((label "fr").layout 9).toOption == some [["Charger"], ["la", "partie"]]
#guard ((label "fr").layout 8).toOption == none
end TextExamples.SizeOneDialogueBoxForSeveralTranslations
```

`Box.allowed` defaults to accepting any line. Use it to restrict breaks independently of width. For example, reject a line beginning with closing punctuation. `Box.measure` receives the complete candidate line, so it can account for kerning or spacing. The search first finds a layout without a width limit. Its widest line supplies an upper bound for binary search. The measured width of a longer string can be smaller than that of a shorter one.

- `.sized sample width` names the first sample requiring that width. `sharedWidth_iff` proves that all supplied samples fit exactly at widths greater than or equal to the result.
- `.blocked sample issue` identifies the first sample that cannot fit at any width. Check its break rules for `.noLayout` or its line limit for `.overflow`.
- `.empty` means there were no samples. A sample with no tokens needs zero lines and zero width.

For variable text, include the substitutions you want to cover in the sample IDs. The bound applies only to those samples and their supplied metrics.

## Find ambiguous controls after translation
%%%
tag := "text-find-ambiguous-controls-after-translation"
%%%

A translation table can pass its own checks while two controls acquire the same name after substitution. Use `LabelPlan.audit` on the controls a player needs to distinguish together. Use `findFailure` to search a panel's visible, enabled widgets in focus order.

Here two save slots have distinct names until the second slot displays the first slot's number. Only the French labels collide.

Import `Gamelib.Interaction.Labels`, `Gamelib.Presentation.Localization`.

```lean
namespace TextExamples.FindAmbiguousControlsAfterTranslation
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
#guard labels.firstIssue? true (panel.focusOrder true) == some (.collision "fr" 0 1 "Charger 1")
#guard labels.firstIssue? false (panel.focusOrder false) == none
end TextExamples.FindAmbiguousControlsAfterTranslation
```

{name Gamelib.LabelPlan.firstIssue?}`LabelPlan.firstIssue?` checks all controls in each visited locale
and stops at the first affected locale. It returns the head of the audit without enumerating
every pair of controls with equal labels.

The default comparison trims ASCII whitespace and preserves case. Supply `normalize` for locale-specific comparisons. A blank normalized name gives `.blank`. A rendering failure gives `.invalid` with the original error. An empty locale list gives `.noLocales`. Repeated IDs count as separate occurrences. `collision_iff` proves that both controls in each reported pair have the same nonblank normalized name.

`passes` stops at the first error. `audit_iff` and `passes_iff` prove that both checks accept the same screens. `findFailure_sound` gives a shortest failing path over the supplied actions. A cutoff excludes failures only through the input limit. With complete action coverage, `valid_reachable` extends an unreachable result to every reachable screen.

The comparison uses the supplied strings and metric. It cannot detect similar pronunciation or visual overlap. For controls in separate groups where repeated names are intentional, call `audit` once per group.

# Caption timing and space
%%%
tag := "text-caption-timing-and-space"
%%%

## Check captions against measured durations
%%%
tag := "text-measured-caption-durations"
%%%

A line starts at tick 2. Its scheduled slot ends at tick 12, but the recording stops after six ticks. The caption disappears at tick 4, returns at tick 5 and stays until tick 10.

Import `Gamelib.Presentation.Captions.Durations`.

```lean
namespace TextExamples.MeasuredCaptionDurations
open Gamelib

def playback : List (VoicePool.Voice Unit × Nat) :=
  [(⟨7,(),Window.mk 2 12⟩,6)]
def rows : List (Caption String) :=
  [⟨7,"Wait.",Window.mk 2 4⟩,⟨7,"Here.",Window.mk 5 10⟩]

def report := Caption.auditDurations rows playback (·.slot.start) (fun _ => true) 0 1
#guard report.gaps == [(7,4)]
#guard report.outside.map Caption.content == ["Here."]
#guard Caption.slots rows 7 == [Window.mk 2 4,Window.mk 5 10]
end TextExamples.MeasuredCaptionDurations
```

The duration counts ticks from the supplied start. Playback covers ticks 2 through 7. One tick of linger allows display through tick 8. The report identifies the first missing tick and returns the whole row that stays too long. `Caption.slots` preserves input order and duplicates. Changing only the text leaves those windows unchanged by `Caption.slots_map`.

To measure the affected parts of each row, pass the same durations and margins to `Caption.timingRuns`. The final arguments select the booking and the review window.

Import `Gamelib.Presentation.Captions.Intervals`.

```lean
namespace TextExamples.MeasuredCaptionIntervals
open Gamelib

def playback : List (VoicePool.Voice Unit × Nat) :=
  [(⟨7,(),Window.mk 2 12⟩,6)]
def rows : List (Caption String) :=
  [⟨7,"Wait.",Window.mk 2 4⟩,⟨7,"Here.",Window.mk 5 10⟩]

def review := Caption.timingRuns rows playback (·.slot.start) (fun _ => true)
  0 1 7 (Window.mk 0 12)
#guard review.missing == [Window.mk 4 5]
#guard review.outside == [Window.mk 9 10]
end TextExamples.MeasuredCaptionIntervals
```

Both examples take the durations as input. To calculate them from a voice pool, see {ref "text-check-captions-against-audible-playback"}[the playback audit].

## Check captions against audible playback
%%%
tag := "text-check-captions-against-audible-playback"
%%%

A bell interrupts a line at tick 4. The first subtitle disappears at tick 3, leaving one tick of speech uncovered. The bell subtitle stays up one tick after the sound ends.

Import `Gamelib.Presentation.Captions.Playback`.

```lean
namespace TextExamples.CheckCaptionsAgainstAudiblePlayback
open Gamelib

def clips : List (Booking Unit Nat) :=
  [⟨(),1,⟨0,8,by decide⟩⟩, ⟨(),2,⟨4,6,by decide⟩⟩]
def pool : VoicePool Nat := ⟨1,id⟩
def rows : List (Caption String) :=
  [⟨0,"Wait here.",⟨0,3,by decide⟩⟩, ⟨1,"[bell]",⟨4,7,by decide⟩⟩]

def report := Caption.audit rows pool () clips (fun _ => true) 0 0
#guard report.gaps == [(0,3)]
#guard report.outside.map (·.booking) == [1]

def fixedRows := (⟨0,"Please.",⟨3,4,by decide⟩⟩ : Caption String) :: rows
#guard (Caption.audit fixedRows pool () clips (fun _ => true) 0 1).ok
end TextExamples.CheckCaptionsAgainstAudiblePlayback
```

Pass rows for one bus. Each row refers to a zero-based index in the original booking list, including bookings on other buses. The predicate selects occurrences that need coverage. The last two arguments allow early display and extra time after playback, in ticks. Even an optional caption must fit those limits. A row for a rejected request, another bus or an unknown index always appears in `outside`.

The compiled audit uses {ref "text-group-lines-by-speaker"}[`groupValuesByKey`] to group display windows and playback durations by booking index. It stores only the display window for each caption in the coverage table. Gaps follow playback input order. Outside rows follow caption order. Both lists retain duplicates.

For a booking with many playback records and multiple caption rows, `Caption.auditDurations` builds two indexes. It merges adjacent caption slots to find the first uncovered tick. It keeps each positive playback interval separate when checking whether a row fits within the lead and linger margins. Small groups use direct scans. See {ref "text-check-one-playback-interval"}[how to check a single interval].

`Window.coveredUntil` sorts the windows and scans for the first uncovered tick from a given start. Adjacent and overlapping rows can jointly cover a line. `Caption.gap_spec` proves that each reported gap is the first missing tick for that occurrence. `Caption.audit_iff` relates success to the voices in `playingAt` at every tick. Content can hold text or a localization key. The check covers timing only.

## Check whether a caption fits one playback interval
%%%
tag := "text-check-one-playback-interval"
%%%

A line plays from tick 0 until tick 4 and another starts at tick 4. Together they cover eight ticks. A caption spanning the handoff still extends beyond either individual line.

Import `Gamelib.Time.Runs.Enclosure`.

```lean
namespace TextExamples.CheckOnePlaybackInterval
open Gamelib

def playback := Window.prepareEnclosures [Window.mk 0 4, Window.mk 4 8]
#guard playback.lookup? (Window.mk 2 6) == none
#guard playback.lookup? (Window.mk 4 8) == some (Window.mk 4 8)

def takes := Window.prepareEnclosures [Window.mk 1 6, Window.mk 0 8, Window.mk 1 8]
#guard takes.lookup? (Window.mk 2 5) == some (Window.mk 0 8)
end TextExamples.CheckOnePlaybackInterval
```

Use `Window.prepareEnclosures` to search the original windows. Among windows that contain the entire query, `lookup?` returns the one with the latest stop. Equal stops favor the first input. `Window.prepareEnclosures_eq_none` characterizes a failed search. To allow handoffs between adjacent windows, use {ref "modeling-seek-display-runs"}[`Window.prepareRuns`].

## Fill caption gaps within budget
%%%
tag := "text-fill-caption-gaps-within-budget"
%%%

A bell cuts off speech at tick 4. The existing subtitle covers ticks 0 and 1. The free bundle covers the rest of the speech and the bell, but the speech subtitle stays up until tick 5. With no extra display time, two separate additions cost 3. With one tick of extra time, the free bundle works.

Import `Gamelib.Presentation.CaptionRepair`.

```lean
namespace TextExamples.FillCaptionGapsWithinBudget
open Gamelib

def clips : List (Booking Unit Nat) :=
  [⟨(),1,⟨0,8,by decide⟩⟩, ⟨(),2,⟨4,6,by decide⟩⟩]
def pool : VoicePool Nat := ⟨1,id⟩
def base : List (Caption String) := [⟨0,"Wait",⟨0,2,by decide⟩⟩]
def bell : Caption String := ⟨1,"[bell]",⟨4,6,by decide⟩⟩
def add : Nat → List (Caption String)
  | 0 => [⟨0,"here.",⟨2,5,by decide⟩⟩,bell]
  | 1 => [⟨0,"here.",⟨2,4,by decide⟩⟩]
  | _ => [bell]

def fill (linger budget : Nat) :=
  Caption.completePlayback? pool () clips (fun _ => true) 0 linger base add id [0,1,2] budget

#guard fill 0 2 == none
#guard fill 0 3 == some [1,2]
#guard fill 1 0 == some [0]
#guard (Caption.audit (base ++ [1,2].flatMap add) pool () clips (fun _ => true) 0 0).ok
end TextExamples.FillCaptionGapsWithinBudget
```

Each catalog entry supplies a whole bundle of rows. Here the entry number doubles as its cost. Pass your own price function for other catalogs. The search keeps all existing rows. If one of them falls outside playback margins, adding rows cannot fix it. Use {ref "text-check-captions-against-audible-playback"}[the timing audit] to locate that row.

`Caption.completePlayback_spec` proves that the selected entries, in catalog order, minimize total cost and satisfy `Caption.Aligned` within the inclusive budget. An empty selection means the current rows already pass. `none` means no affordable selection passes. For custom playback intervals, use `Caption.completeDurations?` with the same durations and start function as `Caption.auditDurations`.

The search excludes bundles with any row outside the margins. Adding remaining bundles preserves coverage, so {ref "modeling-select-a-minimum-cost-subsequence"}[subsequence pruning] applies. The worst case still takes exponentially many checks. The guarantee covers timing only. Use {ref "text-choose-caption-bundles-across-screens"}[panel checks] to include reading time and simultaneous lines.

## Choose caption bundles across screens
%%%
tag := "text-choose-caption-bundles-across-screens"
%%%

Two voices play for four ticks. A fixed caption occupies one line throughout. The two low-cost additions for the second voice overlap at tick 2. A three-line panel can show both additions, but a two-line panel needs the more expensive single row.

Import `Gamelib.Presentation.CaptionRepair`.

```lean
namespace TextExamples.ChooseCaptionBundlesAcrossScreens
open Gamelib

def clips : List (Booking Unit Nat) :=
  [⟨(),1,⟨0,4,by decide⟩⟩, ⟨(),2,⟨0,4,by decide⟩⟩]
def panel (lines : Nat) : Caption.Panel String Char where
  limit := lines
  tokens := String.toList
  measure := List.length
  ticks text := (text.length + 2) / 3

def fixed : Caption String := ⟨0,"Wait!",⟨0,4,by decide⟩⟩
def bundle : Nat → List (Caption String)
  | 0 => [⟨1,"Come",⟨0,3,by decide⟩⟩]
  | 1 => [⟨1,"here!",⟨2,4,by decide⟩⟩]
  | _ => [⟨1,"Come here!",⟨0,4,by decide⟩⟩]

def choose (screens : List (Caption.Panel String Char × Nat)) :=
  Caption.completePanels? ⟨2,id⟩ () clips (fun _ => true) 0 0
    screens [fixed] bundle id [0,1,2] 2

#guard choose [(panel 3,5)] == some [0,1]
#guard choose [(panel 3,5),(panel 2,10)] == some [2]
#guard choose [(panel 2,5)] == none
end TextExamples.ChooseCaptionBundlesAcrossScreens
```

Each pair gives a panel and its width. Here one character takes one width unit and the reader can read three characters per tick. At width 5 the single row needs two lines in addition to the fixed line.

`Caption.completePanels_spec` proves that one selection satisfies the playback audit and every panel's reading time, line breaks and simultaneous line limit at minimum cost. All panels share the same slots. Each panel can wrap the text differently. An empty screen list imposes only the playback rules. The search leaves the text and slots unchanged and cannot judge translation quality.

The search skips a branch when the selected rows already exceed a limit or when all remaining bundles together cannot cover a gap. In the worst case it still checks exponentially many combinations.

## Choose caption bundles across languages
%%%
tag := "text-choose-caption-bundles-across-languages"
%%%

A four-tick prompt needs one caption. Key 0 has no French translation. Key 1 includes the player's name, which makes the French line longer than the English line. Key 2 omits the name and costs more.

Import `Gamelib.Presentation.CaptionLocaleRepair`.

```lean
namespace TextExamples.ChooseCaptionBundlesAcrossLanguages
open Gamelib

def labels : Localization String Nat Unit where
  locales := ["en","fr"]
  keys := [0,1,2]
  parameters k := if k == 1 then [()] else []
  entries := [
    (("en",0),[.literal "Run!"]),
    (("en",1),[.literal "Go, ",.slot ()]), (("fr",1),[.literal "Allez, ",.slot ()]),
    (("en",2),[.literal "Go!"]), (("fr",2),[.literal "Allez!"])]

def clips : List (Booking Unit Nat) := [⟨(),1,⟨0,4,by decide⟩⟩]
def panel : Caption.Panel String Char where
  limit := 1
  tokens := String.toList
  measure := List.length

def bundle (key : Nat) : List (Caption Nat) := [⟨0,key,⟨0,4,by decide⟩⟩]
def choose (width budget : Nat) :=
  Caption.completeLocales? ⟨1,id⟩ () clips (fun _ => true) 0 0 labels.prepare
    (fun _ _ _ => some "Ada") [("en",panel,7),("fr",panel,width)]
    [] bundle id [0,1,2] budget

#guard choose 10 1 == some [1]
#guard choose 9 1 == none
#guard choose 9 2 == some [2]
#guard Caption.completeLocalesCached? ⟨1,id⟩ () clips (fun _ => true) 0 0 labels.prepare
    (fun _ _ _ => some "Ada") [("en",panel,7),("fr",panel,9)]
    [] bundle id [0,1,2] 2 == choose 9 2
end TextExamples.ChooseCaptionBundlesAcrossLanguages
```

Each screen specifies a locale, a panel and a width. This example counts characters. Supply the panel's font metrics for rendered widths. The substitution function receives the locale, the original row and the slot name, so repeated keys can display different values.

`Caption.completeLocales_spec` proves that the chosen bundles minimize total cost within the budget, cover playback and produce a translation that fits each requested screen. A missing message, unbound slot or blank result disqualifies a bundle. All existing rows must also pass. An empty screen list checks playback alone. Use `Caption.translate` on the combined rows to obtain each track. `Caption.translate_audit_ok` proves that successful translation preserves the timing check.

Use `Caption.completeLocalesCached?` when many combinations reuse the same rows. Each screen stores substitution failures and prepared layouts by content key, booking index, start and stop tick. This requires hashable keys with lawful Boolean equality. The tables take extra memory and include rows the search might never visit. `completeLocalesCached_eq` proves that both versions return the same selection, including ties and failures.

For a short list of locales, `memoList` needs only decidable equality. Keep the prepared value and use `run` to look up each locale. The example prepares two locales and queries a third.

Import `Gamelib.Core.Memo`.

```lean
namespace TextExamples.PreparedLocales
open Gamelib

def label (locale : String) := if locale == "fr" then "Jouer" else "Play"
def saved := memoList ["en","fr"] label
#guard saved.run "fr" == "Jouer"
#guard saved.run "en-GB" == "Play"
example : saved.run = label := memoList_eq _ _
end TextExamples.PreparedLocales
```

Preparation evaluates the function once per list entry. Each lookup scans the list and calls the function on a miss. Remove duplicate inputs before preparation if the computation is expensive.

For hashable keys, import `Gamelib.Core.Grouping.Memo`. The function `memoBy` takes a key function, a list of inputs, a computation and a proof that equal keys yield equal results. Keep the returned `Memoized` value and call its `run` field for each query. A query outside the prepared keys evaluates the original function. `memoBy_eq` proves equality for every input.

The search discards bundles that fail on their own before testing combinations. It can still take exponential time. For a project-specific rule, pass `Caption.completeWith?` a Boolean check and a proof that removing rows preserves success. The planner checks playback coverage separately.

## Measure missing and extra caption time
%%%
tag := "text-measure-missing-and-extra-caption-time"
%%%

A higher-priority clip cuts a line short at tick 10. The subtitle misses the opening tick and two ticks in the middle. The last row stays visible through tick 12. With one tick of permitted linger, only ticks 11 and 12 count as extra.

Import `Gamelib.Presentation.Captions`, `Gamelib.Time.Runs.Duration`.

```lean
namespace TextExamples.MeasureMissingAndExtraCaptionTime
open Gamelib

def pool : VoicePool Nat := ⟨1,id⟩
def clips : List (Booking Unit Nat) :=
  [⟨(),1,Window.mk 2 15⟩,⟨(),2,Window.mk 10 14⟩]
def rows : List (Caption String) :=
  [⟨0,"Follow the path.",Window.mk 3 5⟩,⟨0,"Turn left.",Window.mk 7 13⟩]
def playback := pool.durations () clips
def review := Caption.timingRuns rows playback (·.slot.start) (fun _ => true)
  0 1 0 (Window.mk 0 15)
def bounds (w : Window) := (w.start,w.stop)

#guard review.missing.map bounds == [(2,3),(5,7)]
#guard Window.totalTicks review.missing == 3
#guard (Window.longestRun? review.missing).map bounds == some (5,7)
#guard review.outside.map bounds == [(11,13)]
end TextExamples.MeasureMissingAndExtraCaptionTime
```

Pass the same rows, durations, start function, requirement and margins as for `Caption.auditDurations`. The last two arguments select the original booking index and a half-open review window. Reuse the durations when checking several bookings. Import `Gamelib.Time.Runs.Duration` to measure missing time or find the longest gap.

For missing time, `Caption.timingRuns` subtracts displayed intervals from required playback. For extra time, it subtracts allowed playback intervals from displayed intervals. Both calculations use {ref "modeling-subtract-blocked-time"}[`Window.subtractRuns`] with the same review window.

Use `Caption.audit` to identify entire rows that exceed the margins. Use `Caption.timingRuns` to count only the affected ticks. Overlapping rows for the same booking count once. For custom durations sharing an index, each tick may fall within a different allowed interval. The row audit requires one interval to accommodate the entire row.

`missing_iff` characterizes required playback without a matching row. `missing_playing_iff` connects that result to the pool's playing voices. `outside_iff` covers visible ticks outside all positive playback intervals extended by the margins, even for optional captions. A rejected voice grants no allowance. `timingRuns_separated` proves that each list has gaps between consecutive intervals.

## Count caption gaps across a scene
%%%
tag := "text-count-caption-gaps-across-a-scene"
%%%

Two voices overlap. The first lacks captions on ticks 2 through 5 and the second on ticks 2 through 4. The two bookings account for seven missing ticks in total. The player experiences four ticks with at least one missing caption.

Import `Gamelib.Presentation.Captions`, `Gamelib.Time.Runs.Bookings`, `Gamelib.Time.Capacity.Overload`, `Gamelib.Time.Capacity.Peak.Basic`, `Gamelib.Time.Runs.Duration`.

```lean
namespace TextExamples.CountCaptionGapsAcrossAScene
open Gamelib

def pool : VoicePool Nat := ⟨2,id⟩
def clips : List (Booking Unit Nat) :=
  [⟨(),1,Window.mk 0 6⟩,⟨(),2,Window.mk 2 8⟩]
def rows : List (Caption String) :=
  [⟨0,"Wait.",Window.mk 0 2⟩,⟨1,"Over here.",Window.mk 5 8⟩,
   ⟨9,"[chime]",Window.mk 7 9⟩]

def reports := Caption.timingByBooking rows (pool.durations () clips)
  (·.slot.start) (fun _ => true) 0 0 (Window.mk 0 10)
def scene := Caption.TimingRuns.merge reports

#guard reports.map Prod.fst == [0,1,9]
#guard reports.map (fun p => Window.totalTicks p.2.missing) == [4,3,0]
#guard Window.totalTicks scene.missing == 4
#guard Window.totalTicks scene.outside == 2

def missing := Window.bookingsBy () reports Prod.fst (·.2.missing)
def budget : Capacity Nat := {limit := 1}
#guard budget.peak () missing == 2
#guard budget.peakTime () missing == 2
private def checkResult1 : Bool :=
  (budget.overloadWindows () missing).map (fun (w,ids) => (w.start,w.stop,ids)) ==
    [(2,5,[0,1])]
#guard checkResult1
end TextExamples.CountCaptionGapsAcrossAScene
```

To identify simultaneous gaps, keep the booking indices and pass the reports to {ref "modeling-count-distinct-items-on-screen"}[`Window.bookingsBy`]. Both voices lack captions from tick 2 up to tick 5. At tick 5 only booking 0 still lacks a caption.

Use `timingByBooking` to group both inputs once. The list follows the first appearance of each booking in the duration records, then appends indices found only in the captions in their first appearance order. The chime has no playback record, so its two visible ticks count as extra. Bookings with no timing issues keep their place in the list.

`timingByBooking_eq` proves agreement with separate calls to `timingRuns`. `timingByBooking_nodup` rules out duplicate indices. Use `TimingRuns.merge` to count each tick once per category. A tick can count in both categories when one booking lacks a caption and another displays one outside its allowed interval. See `merged_missing_iff` and `merged_outside_iff` for the coverage guarantees.

## Align captions with a gain threshold
%%%
tag := "text-align-captions-with-a-gain-threshold"
%%%

A line starts at tick 1, reaches half gain at tick 3 and loses its voice to a bell at tick 6. The caption covers ticks 3, 4 and 5. Checking the entire playback would also require captions for ticks 1 and 2.

Import `Gamelib.Presentation.CaptionGain.Planning`.

```lean
namespace TextExamples.AlignCaptionsWithAGainThreshold
open Gamelib

def clips : List (Booking Unit Nat) :=
  [⟨(),1,⟨1,9,by decide⟩⟩,⟨(),2,⟨6,8,by decide⟩⟩]
def pool : VoicePool Nat := ⟨1,id⟩
def fade (v : VoicePool.Voice Nat) : Fade := if v.task == 1 then ⟨4,4⟩ else {}
def spoken (v : VoicePool.Voice Nat) := v.task == 1
def rows : List (Caption String) := [⟨0,"This way.",⟨3,6,by decide⟩⟩]

#guard (Caption.audit rows pool () clips spoken 0 0).gaps == [(0,1)]
#guard (Caption.auditGain rows pool () clips fade (fun _ => 1/2) spoken 0 0).ok
#guard (Caption.auditGain rows pool () clips fade (fun _ => 2) spoken 0 0).outside.length == 1

def need (n : Nat) (v : VoicePool.Voice Nat) := if spoken v then n else 0
def report := Caption.auditPlayback rows pool () clips fade (fun _ => 1/2) spoken 0 0 (need 4)

#guard report.timing.ok
#guard report.shortfalls == [⟨0,5,3,4,5⟩]
#guard !report.ok

def line : VoicePool.Voice Nat := ⟨0,1,⟨1,9,by decide⟩⟩
def measured (played : Nat) :=
  Caption.auditPlaybackDurations rows fade (fun _ => 1/2) spoken 0 0 (need 4) [(line,played)]

#guard (measured 5).shortfalls == report.shortfalls
#guard (measured 0).shortfalls == [⟨0,0,0,4,5⟩]

def size (n : Nat) (cs : List (Caption String)) :=
  Caption.minimumVoices cs () clips fade (fun _ => 1/2) spoken 0 0 (need n) id

#guard size 3 rows == some 1
#guard size 4 rows == none
#guard size 4 [⟨0,"This way.",⟨3,8,by decide⟩⟩] == some 2
end TextExamples.AlignCaptionsWithAGainThreshold
```

Use {name Gamelib.Caption.auditPlaybackDurations}`Caption.auditPlaybackDurations` when the engine has already recorded playback. Supply each voice and the number of ticks it played from its slot start. Include rejected voices with zero ticks. Only supplied entries can produce shortfalls. `durationShortfall_iff` characterizes each shortfall. `auditPlaybackDurations_iff` requires both enough qualifying ticks for every entry and a passing caption timing check. The example checks the spoken line alone because the bell has no playback minimum and needs no caption.

`Caption.auditGain` applies lead and linger allowances to the interval where a playing voice reaches the supplied gain. An occurrence that never reaches the threshold needs no coverage. Any row for that occurrence appears in `outside`, regardless of tolerance. Use {ref "audio-require-playback-above-a-gain-threshold"}[minimum playback at a gain threshold] to require the line itself to play.

`auditGain_iff` characterizes a passing report and `gainGap_spec` identifies the first missing qualifying tick. `auditGain_zero` proves that a zero threshold gives the same report as `audit`. Changing only the text preserves timing diagnostics by `auditGain_map`. Gain is a scheduled coefficient, so choose the threshold for your design and check intelligibility separately.

## End captions when a voice is replaced
%%%
tag := "text-end-captions-when-a-voice-is-replaced"
%%%

A bell replaces a spoken line at tick 4. A second line tries to start during the protected bell. Check the first subtitle for lingering text and the second for a line that never played.

Import `Gamelib.Time.VoiceStealing.Playback`, `Gamelib.Presentation.Captions.Playback`.

```lean
namespace TextExamples.EndCaptionsWhenAVoiceIsReplaced
open Gamelib VoicePool

def bus : Stealing String :=
  ⟨1,fun _ v => if v.task == "bell" then none else some 0⟩
def sounds : List (Booking Unit String) :=
  [⟨(),"line",⟨0,8,by decide⟩⟩, ⟨(),"bell",⟨4,6,by decide⟩⟩,
   ⟨(),"line",⟨5,9,by decide⟩⟩]
def trace := bus.frames (prepare () sounds)
def ds := traceDurations () sounds trace
#guard ds.map Prod.snd == [4,2,0]

def rows : List (Caption String) :=
  [⟨0,"Wait.",⟨0,8,by decide⟩⟩, ⟨1,"[bell]",⟨4,6,by decide⟩⟩,
   ⟨2,"Now!",⟨5,9,by decide⟩⟩]
def audit (text : List (Caption String)) :=
  Caption.auditTrace text () sounds (fun _ => true) 0 0 trace
#guard (audit rows).outside.map Caption.booking == [0,2]
#guard (audit [⟨0,"Wait.",⟨0,4,by decide⟩⟩, ⟨1,"[bell]",⟨4,6,by decide⟩⟩]).ok
end TextExamples.EndCaptionsWhenAVoiceIsReplaced
```

Use the same bus and original booking list for playback and caption checks. Changing their order changes the occurrence IDs. `Stealing.durations` computes the trace and returns lengths in booking order. Use `traceDurations` to reuse existing frames. A sound displaced at its start tick has length zero.

`Stealing.duration_iff` proves that a voice appears in the playback snapshot exactly from its start through the last tick before its computed end. This covers every tick, including those between arrivals. The result describes voice allocation before gain or mute settings.

`Caption.auditTrace_iff` connects a passing report to coverage of every required playing voice and the permitted margins for each caption. `Caption.gapTrace_spec` identifies the first uncovered playing tick for each reported occurrence. Both proofs require the frames to account for every active voice and arrival. Supply `bus.follows_frames () sounds` for this example. The fixed-priority policy provides the same guarantee through `VoicePool.follows_frames`.

## Check captions after volume and fades
%%%
tag := "text-check-captions-after-volume-and-fades"
%%%

A line fades in at half volume. It reaches the output threshold of one quarter at tick 3. A muted bell takes the channel at tick 6. The line has five ticks of playback but only three qualifying ticks.

Import `Gamelib.Presentation.CaptionGain.Playback`, `Gamelib.Time.VoiceStealing.Playback`.

```lean
namespace TextExamples.CheckCaptionsAfterVolumeAndFades
open Gamelib VoicePool

def sounds : List (Booking Unit String) :=
  [⟨(),"line",⟨1,9,by decide⟩⟩, ⟨(),"bell",⟨6,8,by decide⟩⟩]
def policy : Stealing String := ⟨1,fun _ _ => some 0⟩
def trace := policy.frames (prepare () sounds)
def fade (v : Voice String) : Fade := if v.task == "line" then ⟨4,4⟩ else {}
def volume (v : Voice String) : Rat := if v.task == "bell" then 0 else 1/2
def audit (rows : List (Caption String)) :=
  Caption.auditMix rows () sounds fade (fun _ => true) 0 0
    (fun _ => 4) volume (fun _ => 1/4) trace

#guard (audit []).timing.gaps == [(0,3)]
#guard (audit []).shortfalls == [⟨0,5,3,4,5⟩, ⟨1,2,0,4,0⟩]
#guard (audit [⟨0,"Wait.",⟨3,6,by decide⟩⟩]).timing.ok
end TextExamples.CheckCaptionsAfterVolumeAndFades
```

The line could reach five qualifying ticks with uninterrupted playback. The bell could reach zero at this volume. Adding a channel can help the line. Changing the bell's volume, threshold or minimum is necessary for its check to pass. Fixing the subtitle clears the timing issue while both playback shortfalls remain.

Use a constant linear volume per occurrence. Nonpositive volume mutes a voice while it still occupies a channel. The threshold is inclusive, so choose a positive value to exclude silence. The check multiplies each voice’s fade gain by its volume. It does not sum simultaneous signals or apply time-varying ducking.

`Caption.auditMix_iff` relates a passing report to playback minimums, caption coverage and display margins. `Caption.mixGap_spec` identifies the first qualifying tick without text. Supply `policy.follows_frames () sounds` with the original bookings and frames for either playback policy.

## Choose a voice limit across languages
%%%
tag := "text-choose-a-voice-limit-across-languages"
%%%

A line starts at tick 1 and reaches the output threshold at tick 3. With one voice, a bell cuts it off at tick 6. With two voices, the line continues above threshold through tick 7. A subtitle ending at tick 6 covers the first mix and leaves a gap in the second.

Import `Gamelib.Presentation.CaptionGain`.

```lean
namespace TextExamples.ChooseAVoiceLimitAcrossLanguages
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"line",⟨1,9,by decide⟩⟩,⟨(),"bell",⟨6,8,by decide⟩⟩]

def line (v : Voice String) := v.task == "line"
def ramp (v : Voice String) : Fade := if line v then ⟨4,4⟩ else {}
def need (v : Voice String) := if line v then 3 else 0
def rule : Allocation String := .stealing (fun _ _ => some 0)

def limits (row : Caption String) (linger : Nat) :=
  Caption.mixLimits [row] () clips ramp line 0 linger need
    (fun _ => 1/2) (fun _ => 1/4) rule

def en : Caption String := ⟨0,"Wait.",⟨3,6,by decide⟩⟩
def fr : Caption String := ⟨0,"Attendez.",⟨3,8,by decide⟩⟩

#guard (limits en 0).minimum == some 1
#guard (limits en 0).safeFrom == none
#guard (limits fr 0).safeFrom == some 2
#guard (Limits.shared [limits en 0,limits fr 0]).minimum == none

-- Extend the English row and allow both rows to linger for two ticks.
def revised := {en with slot := fr.slot}
def shared := Limits.shared [limits revised 2,limits fr 2]
#guard shared.minimum == some 1
#guard shared.safeFrom == some 1
#guard shared.passes 32
end TextExamples.ChooseAVoiceLimitAcrossLanguages
```

`minimum` gives the first passing pool size. `safeFrom` gives the first size that passes along with every larger size. If the peak fails, `safeFrom` returns `none` even when some smaller sizes pass. Otherwise it scans backward from just below the peak and stops at the last failure. If every size passes, it returns `some 0`. `Limits.shared` requires every supplied check to pass at the same size. With no checks, all sizes pass.

Choose `.priority rank` for simultaneous ranking or `.stealing score` for sequential replacement. Keep the rule fixed across sizes. `Caption.mixLimits_passes` proves agreement with `auditMix` for every capacity. To inspect a failure, call `auditMix` with `rule.frames (prepare () clips) k` at the failing size `k`.

For a custom test on playback lengths, use `Allocation.limits`. It stores one verdict per size below peak demand and one for the peak and all larger sizes. `Limits.minimum_spec`, `Limits.safeFrom_spec` and `Limits.shared_passes` cover the two minimums and the combined check. These checks share a capacity setting across separate runs. Combine bookings first if the clips compete on the same bus at the same time.

## Check captions across ducking intervals
%%%
tag := "text-check-captions-across-ducking-intervals"
%%%

A bell lowers a spoken line by 6 dB. An alert cuts the bell at tick 5. During the two-tick release the reduction falls to 3 dB at tick 6. This design requires a caption again as soon as attenuation is at most 3 dB.

Import `Gamelib.Presentation.CaptionDucking`, `Gamelib.Time.VoiceStealing.Playback`.

```lean
namespace TextExamples.CheckCaptionsAcrossDuckingIntervals
open Gamelib VoicePool

def clips : List (Booking String String) :=
  [⟨"speech","line",⟨0,12,by decide⟩⟩, ⟨"fx","bell",⟨3,9,by decide⟩⟩,
   ⟨"fx","alert",⟨5,8,by decide⟩⟩]
def policy : Stealing String := ⟨1,fun _ _ => some 0⟩
def effects := policy.frames (prepare "fx" clips)
def speech := policy.frames (prepare "speech" clips)
def reductions := traceDucks "fx" clips
  (fun v => if v.task == "bell" then some {depth := 6,release := 2} else none) effects
def gaps (rows : List (Caption String)) :=
  Caption.duckGaps rows "speech" clips speech (fun _ => {}) (fun _ => 1)
    (fun _ => reductions) (fun _ => 3) (fun _ => true)

def opening : Caption String := ⟨0,"Listen.",⟨0,3,by decide⟩⟩
#guard gaps [opening] == [(0,6)]
#guard gaps [opening,⟨0,"Ready?",⟨6,12,by decide⟩⟩] == []
end TextExamples.CheckCaptionsAcrossDuckingIntervals
```

The two tests are independent. The voice must reach its linear fade threshold and the strongest active reduction must stay at or below its dB cap. To include a fixed volume, pass `Fade.levelFor volume threshold` as the fade threshold. For captions that must remain visible throughout speech regardless of ducking, use {ref "text-end-captions-when-a-voice-is-replaced"}[the playback trace check].

`duckGaps` checks missing coverage only. Text may continue through a quiet interval. It merges caption windows with intervals above the cap, so long clips need no per-tick scan. A negative cap exempts every tick. `Caption.duckGaps_empty_iff` proves exact coverage of required ticks and `Caption.duckGap_spec` identifies the first missing tick per occurrence. `VoicePool.Follows.ducks_trigger` connects the trigger windows to actual playback on the source bus.

## Require both playback and captions
%%%
tag := "text-require-both-playback-and-captions"
%%%

In the example above, the line plays for five ticks before the bell interrupts it. Three ticks reach half gain, one short of the four required. The caption covers all three, so timing passes while playback fails. With two voices the line reaches half gain for five ticks. Now the caption ends two ticks early. Extending it to tick 8 makes two voices sufficient.

`Caption.auditPlayback` checks both requirements on one trace. The `timing` field gives the usual caption report. Each entry in `shortfalls` lists the booking index, total ticks played, qualifying ticks, requested ticks and maximum qualifying ticks with uninterrupted playback. When the request exceeds that maximum, adding voices cannot fix it. The function selecting occurrences for captions and the function specifying playback minimums are independent. Use a zero minimum to allow rejection.

`auditPlayback_iff` proves that a passing report satisfies both the playback minimums and the caption audit. `minimumVoices` tests pool sizes from zero through peak demand for a fixed priority policy. `minimumVoices_spec` proves that it returns the smallest passing size or `none` if every size fails. A larger pool can expose new caption gaps, so the first passing size makes no guarantee about later sizes. For custom checks on playback durations, use `VoicePool.leastForDurations`.

See the example in {ref "text-align-captions-with-a-gain-threshold"}[Align captions with a gain threshold].

## Generate caption times from playback
%%%
tag := "text-generate-caption-times-from-playback"
%%%

The line below reaches half gain at tick 3. A bell interrupts it at tick 6, leaving three qualifying ticks. The text needs seven ticks to read. Allowing two extra ticks on each side gives the display interval from tick 1 through tick 7. With only one extra tick on each side, the reader loses two ticks.

Import `Gamelib.Presentation.CaptionTiming`.

```lean
namespace TextExamples.GenerateCaptionTimesFromPlayback
open Gamelib

def clips : List (Booking Unit String) :=
  [⟨(),"line",⟨1,9,by decide⟩⟩, ⟨(),"bell",⟨6,8,by decide⟩⟩]
def priority (task : String) := if task == "bell" then 1 else 0
def text (v : VoicePool.Voice String) : Option String :=
  if v.task == "line" then some "Go now!" else none
def rows (margin : Nat) :=
  Caption.timeRows ⟨1,priority⟩ () clips text String.length
    (fun _ => ⟨4,4⟩) (fun _ => 1/2) margin margin

#guard (rows 2).map (fun r => (r.booking,r.slot.start,r.slot.stop)) == [(0,1,8)]
#guard (Caption.readingShortfalls String.length (rows 2)).isEmpty
#guard (Caption.readingShortfalls String.length (rows 1)).map Prod.snd == [2]
end TextExamples.GenerateCaptionTimesFromPlayback
```

`timeRows` takes a function that supplies optional content per occurrence and a reading time function in ticks. The example assigns one tick per Unicode code point. Supply your own metric for each language. A missing text choice or zero qualifying ticks produces no row. Import `Gamelib.Presentation.CaptionGain.Playback` for `auditPlayback` to check required playback separately.

`readingWindow` extends the end first, then moves the start earlier without crossing tick zero. `readingWindow_best` proves that this minimizes the reading deficit, then the total display time, then the advance before playback. `readingShortfalls` pairs each short row with its exact deficit.

`timeRows_audit` proves that the generated rows pass `auditGain` with the same margins, thresholds and content selection. Each row gets its own timing decision. Extending one row can crowd the next, so check the combined panel with `Panel.check` using the same reading metric.

## Generate captions from a playback trace
%%%
tag := "text-caption-gain-trace"
%%%

A bell interrupts a fading line at tick 6. The line starts at tick 1 and reaches half gain at tick 3. Reuse the allocation trace to generate the caption and check edits against the same interruption.

Import `Gamelib.Presentation.CaptionTiming`, `Gamelib.Time.VoiceStealing.Playback`.

```lean
namespace TextExamples.CaptionGainTrace
open Gamelib VoicePool

def clips : List (Booking Unit String) :=
  [⟨(),"line",⟨1,9,by decide⟩⟩, ⟨(),"bell",⟨6,8,by decide⟩⟩]
def policy : Stealing String := ⟨1,fun _ _ => some 0⟩
def trace := policy.frames (prepare () clips)
def text (v : Voice String) := if v.task == "line" then some "Go!" else none
def fade (_ : Voice String) : Fade := ⟨4,4⟩
def level (_ : Voice String) : Rat := 1/2
def rows := Caption.timeTrace () clips text String.length fade level 0 0 trace
def review (cs : List (Caption String)) :=
  Caption.auditGainTrace cs () clips fade level (fun v => (text v).isSome) 0 0 trace

#guard rows.map (fun c => (c.booking,c.content,c.slot.start,c.slot.stop)) == [(0,"Go!",3,6)]
#guard (review [⟨0,"Go!",⟨3,5,by decide⟩⟩]).gaps == [(0,5)]

example : (review rows).ok :=
  Caption.timeTrace_audit () clips text String.length fade level 0 0 trace
    (policy.follows_frames () clips)
end TextExamples.CaptionGainTrace
```

The stop tick is exclusive. Shortening the row by one tick leaves tick 5 uncovered. `gainGapTrace_spec` identifies the first missing qualifying tick for each reported occurrence. `auditGainTrace_zero` recovers the full playback report from `auditTrace`, including diagnostic order.

The functions accept a list of frames without validating its origin. The coverage proofs require `VoicePool.Follows` for the same bus and bookings. The example uses `Stealing.follows_frames` to supply that proof. For an external recording, {ref "audio-validate-voice-trace"}[validate its frames] before generating captions. For a standard pool, `timeTrace_frames` and `auditGainTrace_frames` give exactly the rows and reports from `timeRows` and `auditGain`.

## Choose one caption luminance across background ranges
%%%
tag := "text-shared-ink"
%%%

A caption appears over a dark cave and a bright snowfield. Use separate closed ranges of
linear-light background luminance for the two scenes. The caption stays opaque.

Import `Gamelib.Interaction.Contrast.Shared`.

```lean
namespace TextExamples.SharedInk
open Gamelib

def cave : Rat × Rat := (0,1/100)
def snow : Rat × Rat := (3/4,1)

#guard Contrast.sharedInk? [snow,cave] 3 == some (13/100)
#guard (Contrast.mk (13/100) cave.1 cave.2 3).passes
#guard (Contrast.mk (13/100) snow.1 snow.2 3).passes
#guard Contrast.sharedInk? [cave,snow] (9/2) == none
#guard Contrast.sharedInk? [(0,1)] 3 == none
end TextExamples.SharedInk
```

At a minimum ratio of 3, the darkest passing text has luminance `13/100`.
{name Gamelib.Contrast.sharedInk?_spec}`Contrast.sharedInk?_spec` covers every rational
foreground luminance in `[0,1]`. Merging the ranges would also require contrast during a
transition through the text's own luminance, where the ratio drops to 1.

## Find the first caption color that needs attention
%%%
tag := "text-first-palette-issue"
%%%

Check the speaker, dialogue and hint against the same white panel. Each needs a contrast
ratio of at least `9/2`. At two iterations, the dialogue color is too close to the threshold
for a definite verdict. At 24 iterations it passes, so the first remaining problem is the hint.

Import `Gamelib.Interaction.Palette.Basic`.

```lean
namespace TextExamples.CaptionPalette
open Gamelib

inductive Role where
  | panel | speaker | dialogue | hint
  deriving DecidableEq

def ink : Role → RGB
  | .panel => ⟨255,255,255⟩
  | .speaker => ⟨0,0,0⟩
  | .dialogue => ⟨118,118,118⟩
  | .hint => ⟨200,200,200⟩

def captions (n : Nat) : Palette Role where
  pairs := [(.speaker,.panel,9/2),(.dialogue,.panel,9/2),(.hint,.panel,9/2)]
  original := ink
  choices := fun role => [ink role]
  iterations := n

#guard (captions 2).firstIssue? ink == some ⟨1,.dialogue,.panel,9/2,.uncertain⟩
#guard (captions 24).firstIssue? ink == some ⟨2,.hint,.panel,9/2,.fail⟩
#guard ((captions 24).indexedIssues ink).map Palette.Issue.pairIndex == [2]
end TextExamples.CaptionPalette
```

{name Gamelib.Palette.firstIssue?}`Palette.firstIssue?` stops at the first comparison that
fails, remains uncertain or has an invalid threshold. Pair indices start at zero and count
passing comparisons. Use {name Gamelib.Palette.indexedIssues}`Palette.indexedIssues` to
keep every problem in declaration order, including repeated pairs.

{name Gamelib.Palette.firstIssue?_stable}`Palette.firstIssue?_stable` proves that increasing
only the precision preserves the first issue when its verdict is `.fail` or `.invalid`.

## Find a contrast failure after pausing
%%%
tag := "text-reachable-palette-issue"
%%%

Pausing a dialogue adds a hint below the text. Its pale gray ink is hard to see on
the white panel. Pass the requirements and the displayed colors for each screen
to {name Gamelib.Palette.findIssue}`Palette.findIssue`.

Import `Gamelib.Interaction.Palette.Reachability`.

```lean
namespace TextExamples.PauseHint
open Gamelib

inductive Screen where
  | title | dialogue | paused
  deriving DecidableEq, Hashable

inductive Input where
  | start | pause
  deriving DecidableEq

def game : Gamelib.System Screen Input Unit where
  initial := .title
  step s a := match s,a with
    | .title,.start => some ⟨.dialogue,[]⟩
    | .dialogue,.pause => some ⟨.paused,[]⟩
    | _,_ => none

inductive Role where
  | panel | text | hint
  deriving DecidableEq

def ink (s : Screen) : Role → RGB
  | .panel => ⟨255,255,255⟩
  | .text => ⟨0,0,0⟩
  | .hint => if s == .paused then ⟨200,200,200⟩ else ⟨0,0,0⟩

def style (s : Screen) : Palette Role where
  pairs := [(.text,.panel,9/2)] ++ if s == .paused then [(.hint,.panel,9/2)] else []
  original := ink s
  choices := fun role => [ink s role]

def search := Palette.findIssue style ink game
#guard search [.start] 2 == .unreachable
#guard search [.start,.pause] 1 == .cutoff
#guard search [.start,.pause] 2 ==
  .found [.start,.pause] .paused ⟨1,.hint,.panel,9/2,.fail⟩
#guard Palette.findIssue style (fun _ => ink .dialogue) game [.start,.pause] 3 == .unreachable
end TextExamples.PauseHint
```

Searching with `.start` alone misses the pause screen. With both inputs, a limit of
one excludes problems through the first input. A limit of two reveals a failure
at pair index 1 on the pause screen. The last check reuses the dialogue screen's
black ink while keeping the extra requirement on the pause screen.

{name Gamelib.Palette.findIssue_sound}`Palette.findIssue_sound` gives the shortest path
length among the supplied inputs. {name Gamelib.Palette.findIssue_found}`Palette.findIssue_found`
identifies the first problem at the replay endpoint. The search also reports
`.uncertain` and `.invalid` verdicts, including in the opening state.

Use {name Gamelib.Palette.findIssueBy}`Palette.findIssueBy` for a different input list
on each screen. To conclude that every reachable comparison passes from
`.unreachable`, cover every input the game accepts in each reachable state, as in
{name Gamelib.Palette.passes_of_unreachable}`Palette.passes_of_unreachable`.

## Budget reading time during caption fades
%%%
tag := "text-budget-reading-time-during-caption-fades"
%%%

A caption can fit the panel for its entire slot and still fade too quickly to read. Count only ticks that meet the foreground contrast threshold. Reserve the panel lines for the entire slot, including the faint ends of the animation.

Import `Gamelib.Presentation.CaptionFade`, `Gamelib.Presentation.CaptionSchedule.Retime`.

```lean
namespace TextExamples.BudgetReadingTimeDuringCaptionFades
open Gamelib

def panel : Caption.Panel String Char where
  limit := 1
  tokens := String.toList
  measure := List.length
  ticks := String.length

def ink : Contrast := ⟨1,0,1/10,9/2⟩
def ramp : Fade := ⟨12,12⟩
def row : Caption String := ⟨0,"Vamos",Window.mk 100 117⟩

#guard panel.check [row] 5
#guard row.readableTicks ink ramp == 4
#guard !panel.checkFades (fun _ => ink) (fun _ => ramp) [row] 5

def shared (extra : Nat) := do
  let timed ← panel.withTextFade ink ramp
  let en := timed.onContent (fun _ : Unit => "Go")
  let es := timed.onContent (fun _ : Unit => "Vamos")
  Caption.Panel.retimeTogether 0 extra [en,es] 5 [⟨0,(),Window.mk 100 110⟩]

#guard (shared 7).isNone
#guard (shared 8).any fun rows =>
  rows.map (fun r => (r.slot.start,r.slot.stop)) == [(100,118)]
end TextExamples.BudgetReadingTimeDuringCaptionFades
```

The example assigns one reading tick per code point. Replace `ticks` with the reading budget for each locale. With {ref "systems-check-text-opacity-during-a-fade"}[linear-light contrast], the text needs opacity `7/12`. The rise costs seven ticks and the fall costs six. The 17-tick slot leaves four readable ticks. The shared schedule needs 18 ticks to fit “Vamos” and “Go”.

For an existing schedule, `Caption.Panel.fadeIssues` reports the original row and either `.short` with actual and required reading ticks or `.noContrast` for invalid contrast inputs or an unreachable threshold. `checkFades` also checks wrapping and simultaneous line demand. Both accept per-row contrast and fade functions and use the actual ramps, even when the slot clips them.

For planning, `withTextFade` applies one contrast and fade to a panel. It returns `none` if fully opaque text fails. Otherwise `withTextFade_iff` proves that the adjusted panel fits exactly when the original passes `checkFades` and neither ramp is clipped. Ramps may overlap. Apply the adjustment before {ref "text-synchronize-caption-times-across-languages"}[synchronizing locales]. A failed search under this policy leaves schedules with clipped ramps undecided.

## Keep captions readable through background effects
%%%
tag := "text-keep-captions-readable-through-background-effects"
%%%

A white caption needs four ticks of reading time. A bright flash splits the six-tick slot into two readable stretches of two ticks each. The total meets the reading budget. A requirement for four consecutive ticks fails.

Import `Gamelib.Presentation.CaptionLayers.Panel`, `Gamelib.Presentation.CaptionSchedule.Solver`.

```lean
namespace TextExamples.KeepCaptionsReadableThroughBackgroundEffects
open Gamelib

def panel : Caption.Panel String Char where
  limit := 1
  tokens := String.toList
  measure := List.length
  ticks := String.length

def row : Caption String := ⟨0,"Wait",Window.mk 10 16⟩
def flash : LightLayer := {slot := Window.mk 12 14, shade := 1}
def style : Caption.LayerStyle :=
  {shade := 1, scene := 0, minimum := 9/2, background := [flash]}
def strict := {style with minimumRun := 4}

#guard (style.runs row).map (fun w => (w.start,w.stop)) == [(10,12),(14,16)]
#guard panel.checkLayers (fun _ => style) [row] 4
#guard !panel.checkLayers (fun _ => strict) [row] 4

def schedule (linger : Nat) :=
  Caption.Panel.minimumWhere 0 linger [panel] (panel.layerRule (fun _ => strict)) [row] 8

#guard (schedule 1).isNone
private def checkResult1 : Bool :=
  (schedule 2).any fun (width,rows) =>
    width == 4 && rows.map (fun r => (r.slot.start,r.slot.stop)) == [(10,18)]
#guard checkResult1
end TextExamples.KeepCaptionsReadableThroughBackgroundEffects
```

Extending the stop to tick 18 gives the reader four uninterrupted ticks after the flash. The panel reserves lines for the full slot. `layerIssues` lists each row that misses a reading requirement alongside its readable intervals. Use `checkLayers` to check line capacity and width as well.

Set `minimumRun` to zero to count all readable ticks regardless of interruptions. The panel’s `ticks` function supplies the total required for each text. This example uses one tick per character. Choose both budgets for your reading policy.

`LayerStyle` uses {ref "systems-fade-a-label-and-its-background-together"}[linear-light layers]. Foreground opacity and fades follow the proposed caption slot. Background effects keep their absolute timestamps. The style function receives each candidate row, so it can also position a backplate relative to that row. `LayerStyle.accepts_iff` proves both duration checks agree with individual contrast samples. `Panel.checkLayers_iff` combines them with layout constraints.

## Check simultaneous contrast across a caption
%%%
tag := "text-check-simultaneous-contrast-across-a-caption"
%%%

The left and right ends of a caption each clear the required contrast for four ticks. The left end loses contrast during ticks 12 and 13. The right end loses contrast during ticks 14 and 15. Only ticks 10 and 11 count toward reading the whole line.

Import `Gamelib.Presentation.CaptionLayers.Style`.

```lean
namespace TextExamples.CheckSimultaneousContrastAcrossACaption
open Gamelib

def row : Caption String := ⟨0,"Wait",Window.mk 10 16⟩
def left : LightLayer := {slot := Window.mk 12 14, shade := 1}
def right : LightLayer := {slot := Window.mk 14 16, shade := 1}
def style : Caption.LayerStyle :=
  {shade := 1, scene := 0, minimum := 9/2, background := [left]}

#guard style.accepts row 4
#guard ({style with background := [right]}).accepts row 4
#guard !style.acceptsAll row [[right]] 4
#guard (style.sharedRuns row [[right]]).map (fun w => (w.start,w.stop)) == [(10,12)]
#guard style.acceptsAll {row with slot := Window.mk 10 18} [[right]] 4
end TextExamples.CheckSimultaneousContrastAcrossACaption
```

Each inner list supplies the full background stack at one additional point. The points share the base scene luminance, foreground, fade and contrast target. An empty outer list checks the primary point alone. An empty inner list checks the base scene without layers. The result covers only the supplied points.

`Window.commonRuns` merges overlapping and adjacent intervals within each input, then intersects the two timelines by advancing the interval that ends first. `sharedRuns_spec` proves that every returned tick passes at every point and that every such tick appears. `acceptsAll_iff` applies the total and continuous reading requirements to those shared ticks. Pass `fun r => style.acceptsAll r [[right]] (panel.ticks r.content)` to `Panel.retimeWhere` to search for a suitable slot.

## Check every pixel behind a caption
%%%
tag := "text-check-every-pixel-behind-a-caption"
%%%

A one-pixel flash can fall between manually selected sample points. `Caption.LayerArea` checks the full rectangle. Here the flash hides white text at pixel (7, 4) during ticks 12 and 13. A second flash hides it at (3, 6) during ticks 14 and 15.

Import `Gamelib.Presentation.CaptionLayers.Area`.

```lean
namespace TextExamples.CheckEveryPixelBehindACaption
open Gamelib

def row : Caption String := ⟨0,"Wait",Window.mk 10 16⟩
def flash : LightLayer := {slot := Window.mk 12 14, shade := 1}
def late : LightLayer := {flash with slot := Window.mk 14 16}
def field : Caption.LayerArea where
  style := {shade := 1, scene := 0, minimum := 9/2}
  area := ⟨2,3,100,20⟩
  effects := [(⟨7,4,1,1⟩,flash),(⟨3,6,1,1⟩,late)]

#guard field.firstFailure row 11 == none
#guard field.firstFailure row 12 == some ((7,4),1)
#guard field.firstFailure row 14 == some ((3,6),1)
#guard (field.runs row).map (fun w => (w.start,w.stop)) == [(10,12)]
#guard !field.accepts row 4
#guard field.accepts {row with slot := Window.mk 10 18} 4
end TextExamples.CheckEveryPixelBehindACaption
```

Draw the uniform background first, then the rectangular effects in list order, then the text. Each effect has a fixed rectangle and can fade over time. Left and top edges belong to the rectangle. Right and bottom edges fall outside. The test assumes uniform ink across the rectangle, including spaces between glyphs. For spaces and partially covered pixels, use a {ref "text-check-a-rendered-glyph-mask"}[glyph mask]. The effect boundaries stay fixed.

`runs_spec` proves that the {ref "controls-sample-rectangular-controls-at-their-edges"}[edge samples] cover every pixel for these layers. `accepts_iff` proves agreement with counting ticks when the entire rectangle clears the threshold. An empty area always fails the reading check. Use `fun r => field.accepts r (panel.ticks r.content)` as a scheduling rule.

`firstFailure_spec` gives the first failing pixel from top to bottom and left to right, with its exact contrast ratio. An empty area has no failing pixel. The query accepts any tick, including ticks outside the caption slot when the foreground has zero opacity.

## Check a rendered glyph mask
%%%
tag := "text-check-a-rendered-glyph-mask"
%%%

A flash crosses the gap between two strokes. The bounding box fails the six-tick reading requirement, but the strokes remain readable throughout. Supply the renderer’s coverage mask as rectangles in screen coordinates. A horizontal run of pixels with equal coverage can use one rectangle of height 1.

Import `Gamelib.Presentation.CaptionLayers.Mask`.

```lean
namespace TextExamples.CheckARenderedGlyphMask
open Gamelib

def row : Caption String := ⟨0,"II",Window.mk 10 16⟩
def flash : LightLayer := {slot := Window.mk 12 14, shade := 1}
def box : Caption.LayerArea where
  style := {shade := 1, scene := 0, minimum := 9/2}
  area := ⟨0,0,3,2⟩
  effects := [(⟨1,0,1,2⟩,flash)]

def mask : Caption.GlyphMask :=
  ⟨box,[{rect := ⟨0,0,1,2⟩},{rect := ⟨2,0,1,2⟩}]⟩
#guard !box.accepts row 6
#guard mask.accepts row 6
#guard mask.failures row 12 == some []

def edge : Caption.InkPatch := {rect := ⟨2,0,1,2⟩, coverage := 1/8}
#guard ({mask with patches := [edge]}).failures row 12 == some [((2,0),7/2)]
#guard ({mask with patches := []}).failures row 12 == none
end TextExamples.CheckARenderedGlyphMask
```

Omit transparent pixels. Each patch multiplies the foreground opacity by its coverage, which defaults to 1. The caption fade applies to that product. At coverage `1/8`, white ink over black reaches only `7/2` contrast. The check applies the same minimum to every included pixel.

A valid mask contains at least one patch. Rectangles must have positive area, fit inside the caption box and share no pixels. Adjacent edges are allowed. `failures` returns `none` for invalid input. For a valid mask it returns the first failing pixel and ratio per failing patch, in patch order. An empty report means all covered pixels pass at that tick.

`GlyphMask.accepts_iff` proves that the total and uninterrupted reading budgets count only ticks when every covered pixel passes. Invalid masks fail even with a zero budget. Supply a fresh mask when layout changes. The library does not rasterize fonts or verify that the supplied mask matches the text.

For large masks, order patches by horizontal strip. Within each strip, give patches the same top and height and list them from left to right. Start each new strip at or below the bottom edge of the previous strip. `GlyphMask.ordered` tests this condition by comparing neighbors. The overlap check falls back to comparing all pairs when the order test fails. Diagnostics preserve the supplied order in both cases.

## Import an 8-bit caption mask
%%%
tag := "text-import-an-8-bit-caption-mask"
%%%

Pass one row of alpha bytes per screen row, starting at the top left of the caption box. Each byte represents linear coverage. A value of 128 gives exactly `128/255`. The importer skips transparent pixels and groups adjacent equal values within a row.

Import `Gamelib.Presentation.CaptionAlpha`.

```lean
namespace TextExamples.ImportAn8BitCaptionMask
open Gamelib

def box : Caption.LayerArea where
  area := ⟨17,23,3,2⟩
  style := {shade := 1, scene := 0, minimum := 9/2}
  effects := []

def decode := Caption.GlyphMask.fromAlpha box
#guard (decode [[128,128,0],[0,1,255]]).any fun m =>
  Caption.GlyphMask.ordered m.patches && m.patches.length == 3 &&
  m.pixels == [((17,23),128/255),((18,23),128/255),((18,24),1/255),((19,24),1)]

def row : Caption String := ⟨0,"I",Window.mk 0 10⟩
#guard (decode [[0,44,0],[0,44,0]]).any fun m => !m.accepts row 10
#guard (decode [[0,45,0],[0,45,0]]).any fun m => m.accepts row 10
#guard (decode [[0,0,0],[0,0,0]]).isNone
end TextExamples.ImportAn8BitCaptionMask
```

For white text over black, a target of `9/2` requires coverage of at least `7/40`. Byte 44 falls below that threshold. Byte 45 clears it.

Remove row padding before import. `fromAlpha_isSome` proves that decoding succeeds exactly when the dimensions match and at least one byte is nonzero. `fromAlpha_spec` proves that the mask retains the field, passes {ref "text-check-a-rendered-glyph-mask"}[mask validation] and expands to the original nonzero samples in row order. The input supplies glyph coverage before the style opacity and fade apply.

`fromAlpha_ordered` proves that decoded patches always qualify for the linear overlap check. The compiled reading check validates the mask once and intersects the readable intervals from the last patch to the first. It stops when no ticks remain. The cost of computing those intervals still depends on the background effects and fades.

## Track contrast as an effect moves
%%%
tag := "text-track-contrast-as-an-effect-moves"
%%%

A bright spot moves onto a white stroke at tick 14 and off it at tick 16. The caption is readable for eight ticks in total, with four uninterrupted ticks on either side.

Import `Gamelib.Presentation.CaptionMotion.Basic`.

```lean
namespace TextExamples.TrackContrastAsAnEffectMoves
open Gamelib

def row : Caption String := ⟨0,"I",Window.mk 10 20⟩
def spot : LightLayer := {slot := Window.mk 0 30, shade := 1}
def frame (x : Nat) : Caption.GlyphMask :=
  { field := {
      area := ⟨0,0,4,1⟩
      style := {shade := 1,scene := 0,minimum := 6}
      effects := [(⟨x,0,1,1⟩,spot)] }
    patches := [{rect := ⟨1,0,1,1⟩}] }

def track : Caption.Motion where
  initial := frame 0
  changes := [⟨14,frame 1⟩,⟨16,frame 2⟩]
  minimumRun := 4

#guard (track.runs row).map (fun w => (w.start,w.stop)) == [(10,14),(16,20)]
#guard track.firstMiss row == some 14
#guard (track.frame 14).failures row 14 == some [((1,0),1)]
#guard track.accepts row 8
#guard !({track with minimumRun := 5}).accepts row 8
end TextExamples.TrackContrastAsAnEffectMoves
```

Each change replaces the complete glyph mask and background at that tick. Supply a frame whenever geometry changes. Positions hold until the next update. For straight motion, {ref "text-slide-an-effect-across-a-caption"}[generate updates from endpoints]. The latest tick wins, with the last supplied frame breaking ties. The caption fade uses the original slot throughout. Background layers keep their own absolute slots.

`Timed.selectRuns` clips each frame’s intervals to its active period and merges touching intervals across updates. `Motion.runs_spec` proves agreement with querying the active frame at each tick. The calculation can evaluate the full caption slot once per change. `Motion.minimumRun` sets the continuous reading requirement for the entire track. Individual frame styles do not override it.

`firstMiss` includes both low contrast and invalid frames. Use `firstInvalid` to locate a malformed mask. `accepts_iff` requires every active frame to be valid, even for a zero reading budget. Updates superseded before the slot or at the same tick do not count. To search for a suitable slot, pass `fun r => track.accepts r (panel.ticks r.content)` to `Panel.retimeWhere`.

## Slide an effect across a caption
%%%
tag := "text-slide-an-effect-across-a-caption"
%%%

A one-pixel spot moves three pixels in nine ticks. It reaches the white stroke at tick 13 and leaves it at tick 16. The two readable stretches last three and four ticks.

Import `Gamelib.Presentation.CaptionMotion`.

```lean
namespace TextExamples.SlideAnEffectAcrossACaption
open Gamelib

def row : Caption String := ⟨0,"I",Window.mk 10 20⟩
def spot : LightLayer := {slot := Window.mk 0 30,shade := 1}
def render (p : Point2) : Caption.GlyphMask :=
  { field := {
      area := ⟨0,0,4,1⟩
      style := {shade := 1,scene := 0,minimum := 6}
      effects := [(⟨p.1,p.2,1,1⟩,spot)] }
    patches := [{rect := ⟨1,0,1,1⟩}] }

def path : PixelSlide := ⟨Window.mk 10 19,(0,0),(3,0)⟩
def track := Caption.Motion.slide path render 4
#guard path.ticks == [13,16,19]
#guard track.firstMiss row == some 13
#guard (track.runs row).map (fun w => (w.start,w.stop)) == [(10,13),(16,20)]
#guard track.accepts row 7
#guard !track.accepts row 8
end TextExamples.SlideAnEffectAcrossACaption
```

`PixelSlide.position` holds the origin through the start tick and the destination from the stop tick onward. On each axis it rounds the distance traveled down to whole pixels, including when moving left or up. A fast slide can skip pixels between displayed ticks. Use {ref "modeling-find-hud-crossings-between-shots"}[continuous overlap] when crossings between ticks matter.

`mem_ticks` and `ticks_ordered` prove that updates occur exactly when the pixel changes, once per tick in increasing order. Each axis contributes at most the smaller of its pixel distance and the duration in ticks before merging. For other uses, start with `render path.origin` and replay `path.changes render`. The theorem `PixelSlide.replay` proves agreement with `render (path.position t)` at every tick. `Motion.slide_frame` gives the same guarantee for captions.

## Turn and pause along a pixel path
%%%
tag := "text-turn-and-pause-along-a-pixel-path"
%%%

A spot passes over a stroke, waits two ticks at the far side and comes back. The second pass blocks the stroke again at tick 18. The caption closes at tick 20, exactly when the spot returns to its origin.

Import `Gamelib.Presentation.CaptionMotion`.

```lean
namespace TextExamples.TurnAndPauseAlongAPixelPath
open Gamelib

def row : Caption String := ⟨0,"I",Window.mk 10 20⟩
def spot : LightLayer := {slot := Window.mk 0 30,shade := 1}
def render (p : Point2) : Caption.GlyphMask :=
  { field := {
      area := ⟨0,0,4,1⟩
      style := {shade := 1,scene := 0,minimum := 6}
      effects := [(⟨p.1,p.2,1,1⟩,spot)] }
    patches := [{rect := ⟨1,0,1,1⟩}] }

def route : PixelPath where
  first := ⟨10,(0,0)⟩
  rest := [⟨14,(2,0)⟩,⟨16,(2,0)⟩,⟨20,(0,0)⟩]

def track := Caption.Motion.follow route render 4
#guard route.ticks == [12,14,18,20]
#guard route.position 17 == (2,0)
#guard track.firstMiss row == some 12
#guard (track.runs row).map (fun w => (w.start,w.stop)) == [(10,12),(14,18)]
#guard track.accepts row 6
#guard !track.accepts row 7

private def checkResult1 : Bool :=
  match PixelPath.prepare route.first [⟨14,(2,0)⟩,⟨14,(1,0)⟩] with
    | .error pair => pair == (14,14)
    | .ok _ => false
#guard checkResult1
end TextExamples.TurnAndPauseAlongAPixelPath
```

Use absolute ticks in strictly increasing order. With fixed key times, you can pass coordinates as function parameters and omit the `valid` proof. Repeat a position at a later tick to hold it. A path with only the first key stays there. For runtime data, `PixelPath.prepare` reports the first adjacent pair of times that repeats or runs backward. It preserves the supplied order.

Each leg uses the {ref "text-slide-an-effect-across-a-caption"}[same rounding rule as a single slide]. `at_key` proves the path visits every key at its assigned tick. `position_before` and `position_after` prove the endpoint holds. `mem_ticks` and `ticks_ordered` guarantee a single update for each changed pixel position. `PixelPath.replay` proves that replaying `route.changes render` from `render route.first.event` gives the same result as sampling the path at any tick. The compiled version renders each leg separately to avoid searching earlier legs at every update.

## Move the caption and effect independently
%%%
tag := "text-move-the-caption-and-effect-independently"
%%%

A white stroke moves right while a white spot moves left. They occupy the same pixel at tick 13. The stroke moves away at tick 14.

Import `Gamelib.Presentation.CaptionMotion`.

```lean
namespace TextExamples.MoveTheCaptionAndEffectIndependently
open Gamelib

def glyph : PixelPath := {first := ⟨10,(0,0)⟩, rest := [⟨14,(2,0)⟩]}
def spot : PixelPath := {first := ⟨10,(2,0)⟩, rest := [⟨16,(0,0)⟩]}
def light : LightLayer := {slot := Window.mk 0 30, shade := 1}
def render (g s : Point2) : Caption.GlyphMask :=
  { field := {
      area := ⟨0,0,3,1⟩
      style := {shade := 1,scene := 0,minimum := 6}
      effects := [(⟨s.1,s.2,1,1⟩,light)] }
    patches := [{rect := ⟨g.1,g.2,1,1⟩}] }

def row : Caption String := ⟨0,"I",Window.mk 10 20⟩
def track := Caption.Motion.followPair glyph spot render 6
#guard track.changes.map (·.atTime) == [12,13,14,16]
#guard track.firstMiss row == some 13
#guard (track.runs row).map (fun w => (w.start,w.stop)) == [(10,13),(14,20)]
#guard track.accepts row 9
end TextExamples.MoveTheCaptionAndEffectIndependently
```

`followPair` {ref "modeling-combine-two-setting-timelines"}[combines the position updates] before building each frame. If two objects swap positions in one tick, the check sees only the resulting frame. `followPair_frame` proves that the frame at every tick equals `render (glyph.position t) (spot.position t)`. Keep the caption box large enough to contain the glyph throughout the path.

## Draw several moving effects behind a caption
%%%
tag := "text-draw-several-moving-effects-behind-a-caption"
%%%

Two white spots move behind a white stroke at pixel (1, 0). A black patch reaches the stroke at tick 13. Drawing that patch last restores contrast one tick sooner.

Import `Gamelib.Presentation.CaptionMotion`.

```lean
namespace TextExamples.DrawSeveralMovingEffectsBehindACaption
open Gamelib

def row : Caption String := ⟨0,"I",Window.mk 10 20⟩
def mask : Caption.GlyphMask :=
  { field := {
      area := ⟨0,0,3,1⟩
      style := {shade := 1,scene := 0,minimum := 6}
      effects := [] }
    patches := [{rect := ⟨1,0,1,1⟩}] }
def forward : PixelPath := {first := ⟨10,(0,0)⟩,rest := [⟨14,(2,0)⟩]}
def back : PixelPath := {first := ⟨10,(2,0)⟩,rest := [⟨16,(0,0)⟩]}
def roundTrip : PixelPath :=
  {first := forward.first,rest := [⟨14,(2,0)⟩,⟨16,(2,0)⟩,⟨20,(0,0)⟩]}
def patch (layer : LightLayer) (p : Point2) : Rect × LightLayer :=
  (⟨p.1,p.2,1,1⟩,layer)
def white := patch {slot := row.slot,shade := 1}
def black := patch {slot := row.slot,shade := 0}

def cover := Caption.Motion.movingEffects mask
  [(forward,white),(roundTrip,white),(back,black)]
def expose := Caption.Motion.movingEffects mask
  [(back,black),(forward,white),(roundTrip,white)]
#guard cover.changes.map (·.atTime) == [12,13,14,16,18,20]
#guard cover.accepts row 7
#guard !expose.accepts row 7
end TextExamples.DrawSeveralMovingEffectsBehindACaption
```

The mask supplies the fixed effects and minimum uninterrupted reading time. Moving effects draw in list order over the fixed effects and under the text. `movingEffects_frame` proves that each frame uses every path’s current position. Layer slots and fades still apply between position updates.

For other scenes, `PixelPath.synchronize` takes a list of paths paired with functions that build objects at pixel coordinates. A final function assembles those objects in order. The result contains the initial scene and a {ref "modeling-combine-a-list-of-setting-timelines"}[combined timeline]. `synchronize_times` and `synchronize_ordered` prove that each tick with at least one position change appears exactly once. `synchronize_replay` proves agreement with direct sampling.

## Schedule captions with clipped fades
%%%
tag := "text-schedule-captions-with-clipped-fades"
%%%

When a caption is shorter than its rise or fall, `Fade.gain` caps that ramp at the display duration. Extending a slot can reduce its peak opacity. With two eight-tick ramps, a two-tick slot peaks at `1/2`, a three-tick slot at `1/3`, and a four-tick slot at `1/2`. The caption below needs one tick at opacity `2/5` or higher.

Import `Gamelib.Presentation.CaptionFade`.

```lean
namespace TextExamples.ScheduleCaptionsWithClippedFades
open Gamelib

def track : Caption.FadePanel String Char where
  panel := {limit := 1, tokens := String.toList, measure := List.length, ticks := String.length}
  contrast _ := ⟨1,0,0,9⟩
  fade _ := ⟨8,8⟩

def cue : Caption String := ⟨0,"A",Window.mk 1 4⟩
def schedule (linger : Nat) :=
  Caption.FadePanel.retimeTogether [track] 0 linger 1 [cue]

#guard (schedule 0).isNone
#guard (schedule 1).any fun rows =>
  rows.map (fun r => (r.slot.start,r.slot.stop)) == [(1,5)]

#guard (Caption.FadePanel.minimumTogether [track] 0 1 [cue] 80).map Prod.fst == some 1
#guard (Caption.FadePanel.minimumTogether [track] 0 1 [cue] 0).isNone
end TextExamples.ScheduleCaptionsWithClippedFades
```

The original slot must remain covered. The search cannot shrink it to two ticks, so it extends the stop to tick five. Each track supplies its own panel, contrast and ramps. The style functions receive the candidate row, including the proposed start and stop. Use `FadePanel.onContent` to apply both layout and style to text from a lookup. For missing messages or substitutions, use {ref "text-check-substitutions-and-synchronize-translated-tracks"}[`Caption.synchronizeFades`].

`Caption.FadePanel.retimeTogether_spec` proves that every returned schedule meets the lead and linger limits and passes `checkFades` for every track. A result of `none` rules out a shared schedule under those constraints. The search first tests a complete schedule with the shortest extensions needed for the raw reading times, using linger before lead. If that fails, it reserves lines for fixed rows and the intervals that every valid schedule must include. When a mandatory interval already meets the reading budget and passes the row rule, the search fixes that interval. Extending it could only occupy more lines.

For the remaining rows, the search tries shorter extensions first and backtracks on conflicts. It can visit exponentially many combinations and makes no claim about total extension across all rows. Keep the timing allowances small when many alternatives remain.

Use `Caption.FadePanel.minimumTogether` to find the narrowest panel and a shared schedule. The last argument limits the width, including both zero and the limit. A schedule that fits still works at a greater width, so the search can use binary search even when extending a slot hurts readability. `minimumTogether_spec` proves minimality on success and rules out every width in range on failure.

For other timing rules, `Caption.Panel.retimeWhere` accepts a predicate on each proposed row after the width argument. The predicate may depend on the booking index or timestamps. The panel checks still cover the entire schedule. To minimize width under the same rule, call `Caption.Panel.minimumWhere lead linger panels allow rows screen`.

## Check an edited caption track
%%%
tag := "text-check-an-edited-caption-track"
%%%

An editor starts the first caption three ticks early and keeps the second on screen four ticks longer. Both rows refer to booking 9. Compare them in recording order so that one change cannot hide the other.

Import `Gamelib.Presentation.CaptionSchedule.Audit`.

```lean
namespace TextExamples.CheckAnEditedCaptionTrack
open Gamelib

def original : List (Caption String) :=
  [⟨9,"Wait",⟨3,6,by decide⟩⟩,⟨9,"Go",⟨7,9,by decide⟩⟩]
def edited : List (Caption String) :=
  [⟨9,"Wait",⟨0,6,by decide⟩⟩,⟨9,"Go",⟨6,13,by decide⟩⟩]

#guard (Caption.Panel.auditTiming original edited).toOption == some (3,4)
#guard decide (Caption.Panel.Retimed 3 4 original edited)
#guard !decide (Caption.Panel.Retimed 2 4 original edited)

def clipped : List (Caption String) :=
  [⟨9,"Wait",⟨0,6,by decide⟩⟩,⟨9,"Go",⟨6,8,by decide⟩⟩]
def firstIssue (track : List (Caption String)) :=
  match Caption.Panel.auditTiming original track with
  | .error issue => some issue
  | .ok _ => none

#guard firstIssue clipped == some (1,.endsEarly)
end TextExamples.CheckAnEditedCaptionTrack
```

`auditTiming` returns the least lead and linger in ticks. The two maxima can come from different rows. By `auditTiming_iff`, an edit passes exactly when both allowances reach their respective maxima. Two empty tracks require zero ticks on both sides.

The clipped caption loses tick 8. Extra lead cannot restore that tick. The error reports the first failing position, indexed from zero. At each position `timingIssue?` checks for a missing or extra row, a different booking, changed content, a late start and an early end, in that order. `auditTiming_error` proves that every earlier position passed. The comparison requires decidable equality on content. Check reading time and line limits separately with {ref "text-adjust-caption-times-to-fit-a-shared-panel"}[the panel checks].

## Adjust caption times to fit a shared panel
%%%
tag := "text-adjust-caption-times-to-fit-a-shared-panel"
%%%

The first caption must cover ticks 3 through 5 and needs seven ticks of reading time. Adding three ticks at the end would overlap the next caption at tick 8. On a single-line panel, the solver starts the first caption at tick 1 and ends it at tick 8.

Import `Gamelib.Presentation.CaptionSchedule.Solver`.

```lean
namespace TextExamples.AdjustCaptionTimesToFitASharedPanel
open Gamelib

def panel : Caption.Panel String Char where
  limit := 1
  tokens := String.toList
  measure := List.length
  ticks := String.length

def speech : List (Caption String) :=
  [⟨0,"Go now!",⟨3,6,by decide⟩⟩,⟨1,"OK",⟨8,12,by decide⟩⟩]

#guard decide (panel.CanRetime 2 3 speech 7)
#guard !decide (panel.CanRetime 1 3 speech 7)
#guard Caption.Panel.checkMandatory 1 3 [{panel with limit := 2}] 7 speech
#guard !(Caption.Panel.checkMandatoryWhere 1 3 [{panel with limit := 2}] 7
  (fun r => 3 ≤ r.slot.start) speech)
#guard (panel.retime 2 3 7 speech).any fun rows =>
  rows.map (fun r => (r.slot.start,r.slot.stop)) == [(1,8),(8,12)] && panel.check rows 7
#guard (panel.retime 1 3 7 speech).isNone
#guard ({panel with limit := 2}.retime 1 3 7 speech).isSome
#guard (panel.minimumRetimed 2 3 speech 12).any fun (w,rows) =>
  w == 7 && rows.map (fun r => (r.slot.start,r.slot.stop)) == [(1,8),(8,12)]
#guard (panel.minimumRetimed 2 3 speech 6).isNone
end TextExamples.AdjustCaptionTimesToFitASharedPanel
```

Pass the maximum lead, maximum linger, panel width and mandatory intervals to `Panel.retime`. For intervals from playback, call `Caption.timeRows` with zero lead and linger first. This applies the allowances once. `Panel.Retimed.auditGain` proves that a zero-margin timing audit still passes after adjustment with the supplied margins.

For a known width, `Gamelib.Presentation.CaptionSchedule.Retime` suffices. If the width can vary, {name Gamelib.Caption.Panel.minimumRetimed}`Panel.minimumRetimed` searches from zero through the screen limit and keeps the rows at the narrowest passing width. The seven characters in “Go now!” need a single line here, so a screen limit of six fails. If you only need the width, use `minimumRetimedWidth`. The theorem `minimumRetimed_width` proves that the two results agree on the width and on failure.

Each output keeps the booking, content and input order. {name Gamelib.Caption.Panel.Retimed.map}`Panel.Retimed.map` proves that applying the same content lookup to both tracks preserves the timing allowances. Check the new text separately for wrapping and reading time.

With one tick of lead and three of linger, the first caption needs the entire interval from tick 2 up to tick 9. A second line resolves the overlap. A rule that forbids starting before tick 3 still rules out this placement. `checkMandatoryWhere` detects that conflict before the search tries alternative starts for other rows. For a fixed output, use `decide` on `panel.Fits rows width`.

The search first tries all captions together at their latest possible starts, using linger before lead. If that fails, each panel checks whether the text can wrap, whether enough reading time exists and whether the intervals that every valid schedule must cover exceed its line limit.

If those checks pass, the search reserves lines for scheduled captions and for the intervals that the remaining captions must cover to meet their reading times. Each panel computes the intervals where the current cue would exceed its line limit. For example, suppose a cue must cover ticks 8 and 9. If other captions fill the panel through tick 6 and again from tick 12, the cue can start at tick 7 at the earliest and must stop by tick 12. That leaves one tick of lead and two ticks of linger. This works even if the input lists the later cue first.

The search then tries alternative starts and drops partial schedules that already exceed a panel limit. It considers only the shortest windows that meet each reading time and cover the mandatory interval. Every longer valid window contains such a window. The search generates one start at a time and stops at the first complete schedule. A wider timing range can increase the number of attempts. The number of combinations can still grow exponentially with the number of captions.

`Panel.retime_spec` proves that a result satisfies the timing and panel requirements. A result of `none` rules out every permitted timing and line break combination at that width. Splitting a caption, changing its text or moving its mandatory interval falls outside this search.

## Size a panel for overlapping captions
%%%
tag := "text-size-a-panel-for-overlapping-captions"
%%%

Two speakers share three lines. With room for two characters per line, each speaker needs two lines. A width of three lets the second speaker fit on one line during the overlap.

Import `Gamelib.Presentation.CaptionPanel`.

```lean
namespace TextExamples.SizeAPanelForOverlappingCaptions
open Gamelib

def panel : Caption.Panel String Char where
  limit := 3
  tokens := String.toList
  measure := List.length
  ticks text := (text.length + 1) / 2

def captions : List (Caption String) :=
  [⟨0,"Wait",⟨0,5,by decide⟩⟩, ⟨1,"Go!",⟨3,6,by decide⟩⟩]

private def checkResult1 : Bool :=
  (panel.crowded captions 2).map (fun (w,_) => (w.start,w.stop)) == [(3,5)]
#guard checkResult1
#guard panel.minimumWidth captions 10 == some 3
#guard panel.check captions 3
#guard (panel.tooBrief captions).isEmpty
def longer := captions.map (Caption.map (· ++ " now!"))
#guard (Caption.readingShortfalls panel.ticks longer).map
  (fun entry => (entry.1.booking,entry.2)) == [(1,1)]
#guard (panel.tooBrief longer).map (·.booking) == [1]
end TextExamples.SizeAPanelForOverlappingCaptions
```

This example assumes a fixed-width font, a break after any character and two characters per tick. Supply your own tokens, legal lines (`allowed`), whole-line width metric (`measure`) and minimum display duration (`ticks`). The duration defaults to zero. It applies to each caption independently, so simultaneous speakers share screen space but have separate reading time checks.

{name Gamelib.Caption.map}`Caption.map` keeps the original booking and interval. After adding “ now!” to each caption, “Wait now!” fits in five ticks. “Go! now!” needs four ticks but has three. {name Gamelib.Caption.Panel.readingShortfalls_rows}`Panel.readingShortfalls_rows` proves that dropping the deficits from `readingShortfalls` gives exactly the rows in `tooBrief`, including duplicates.

Use `tooBrief` for short display times and `unwrappable` for rows without a legal layout at a given width. `crowded` lists half-open intervals with all active rows and their line breaks. A row without a layout contributes zero lines to that report and fails `check`. An empty token list takes zero lines.

`check_iff` proves that a passing check is equivalent to the existence of legal line breaks that meet the line budget at every tick and satisfy the duration checks. `minimumWidth_spec` proves the least passing width or rules out every width through the supplied screen limit. Run `Caption.audit` separately to check the same rows against audio playback.

## Compare caption timing across languages
%%%
tag := "text-compare-caption-timing"
%%%

A localization export replaces numeric keys with strings. Compare booking indices and display windows before reusing the source track's timing report.

Import `Gamelib.Presentation.Captions.Basic`.

```lean
namespace TextExamples.CompareCaptionTiming
open Gamelib

def source : List (Caption Nat) :=
  [⟨7,10,Window.mk 2 4⟩,⟨7,20,Window.mk 5 8⟩]
def translated : List (Caption String) :=
  [⟨7,"Wait.",Window.mk 2 4⟩,⟨7,"Here.",Window.mk 5 8⟩]
def changed := translated.set 1 ⟨7,"Here.",Window.mk 5 9⟩

#guard Caption.firstTimingDifference? source translated == none
#guard Caption.firstTimingDifference? source changed == some 1
#guard Caption.firstTimingDifference? source (translated.take 1) == some 1

example : source.map Caption.timing = translated.map Caption.timing :=
  (Caption.firstTimingDifference?_eq_none source translated).mp (by decide)
end TextExamples.CompareCaptionTiming
```

The result `some 1` points to the second row. A changed booking, changed endpoint or absent row counts as a difference. The comparison ignores content and keeps duplicate rows. For other record types, `firstDifferenceBy? left right xs ys` compares the two lists using a projection for each side. The compiled scan stops at the first difference.

With the same playback, start function, requirements and margins, `Caption.auditDurations_eq_of_timing_eq` preserves the gap list and the booking and window of each flagged row in order. For the same review window, `Caption.timingByBooking_eq_of_timing_eq` preserves every missing and extra interval. The reported text can change. Check reading time and layout again for each language. If dubbing changes playback, run a new timing audit.

## Share a caption panel across locales
%%%
tag := "text-share-a-caption-panel-across-locales"
%%%

Use the same booking indices and times for each language. Supply a value function that can vary by locale and occurrence. Here the two captions overlap, so each gets one of the two available lines during the overlap.

Import `Gamelib.Presentation.CaptionLocale`, `Gamelib.Presentation.CaptionSchedule.Locales`.

```lean
namespace TextExamples.ShareACaptionPanelAcrossLocales
open Gamelib

def messages : Localization String Nat Unit where
  locales := ["en","fr"]
  keys := [0,1]
  parameters k := if k == 0 then [()] else []
  entries := [
    (("en",0),[.slot ()]), (("en",1),[.literal "Go"]),
    (("fr",0),[.slot ()]), (("fr",1),[.literal "Allez"])]

def cues : List (Caption Nat) :=
  [⟨0,0,⟨0,3,by decide⟩⟩,⟨1,1,⟨2,5,by decide⟩⟩]

def track := fun locale =>
  Caption.translate messages.prepare (fun _ _ _ => some "Ada") locale cues

def panel (_ : String) : Caption.Panel String Char where
  limit := 2
  tokens := String.toList
  measure := List.length

private def checkResult1 : Bool :=
  match Caption.Panel.sharedWidth panel track messages.locales 8 with
    | .sized 5 => true
    | _ => false
#guard checkResult1

private def checkResult2 : Bool :=
  match Caption.Panel.sharedWidth panel track messages.locales 4 with
    | .blocked [("fr",.ok rows)] => !(panel "fr" |>.crowded rows 4).isEmpty
    | _ => false
#guard checkResult2

def timed (locale : String) := {panel locale with ticks := String.length}

private def checkResult3 : Bool :=
  match Caption.Panel.sharedRetime 0 2 timed track messages.locales 8 with
    | .sized 5 [("en",en),("fr",fr)] =>
      en.map (·.slot.stop) == [3,5] && fr.map (·.slot.stop) == [3,7]
    | _ => false
#guard checkResult3

private def checkResult4 : Bool :=
  match Caption.Panel.sharedRetime 0 1 timed track messages.locales 8 with
    | .blocked [("fr",.ok _)] => true
    | _ => false
#guard checkResult4
end TextExamples.ShareACaptionPanelAcrossLocales
```

`Caption.translate` returns the first failed row and its `TextError` for each locale. On success it preserves booking indices, windows and row order. Use `Localization.issues` to check the entire catalog, including keys absent from the scene.

For a successful translation, `Caption.translate_timing` proves that the booking and window of every row stay the same. With the same playback settings, `Caption.translate_audit_timing` preserves the gap list and the timing of every flagged row. `Caption.translate_audit_ok` gives the same pass or fail result. For tracks from another tool, {ref "text-compare-caption-timing"}[compare the exported timing] before reusing a report.

`sharedWidth` prepares each requested track once and searches through the inclusive width limit. Use the same width unit across locales. Each panel can supply its own font metric, break rules, line limit and minimum reading time. The result is `.empty` for no locales. A `.blocked` list retains input order and duplicates. Each entry holds either a translation error or the translated rows for further checks with `tooBrief`, `unwrappable` and `crowded`.

`sharedWidth_spec` proves that the failure list identifies exactly the locales that cannot pass within the limit. A `.sized` result gives the least width that fits all supplied tracks. This guarantee covers the substitution values you supplied.

## Adjust timing independently for each locale
%%%
tag := "text-adjust-timing-independently-for-each-locale"
%%%

In the example above, the second caption has three mandatory ticks. At one tick per code point, “Go” fits and “Allez” needs two more ticks. With two ticks of linger, `sharedRetime` returns a common width of five. The English caption ends at tick 5 and the French one ends at tick 7. Allowing only one extra tick blocks French at every width.

Pass the lead and linger limits, locale-specific panels, track function, locales and inclusive screen width. A `.sized` result includes the adjusted tracks in locale order. A `.blocked` entry with `.error` preserves the input error. An entry with `.ok` contains the original rows that could not fit with the permitted timing changes. Repeated locales remain in the output. No locales gives `.empty`.

`sharedRetime_spec` proves that the width is minimal and each adjusted track satisfies its panel and timing constraints. The search keeps the tracks from the narrowest passing width. It uses {name Gamelib.Threshold.leastWith}`Threshold.leastWith` to reuse the tracks computed at the screen limit. A legal timing and wrapping still fits a wider panel.

See the example in {ref "text-share-a-caption-panel-across-locales"}[Share a caption panel across locales].

## Synchronize caption times across languages
%%%
tag := "text-synchronize-caption-times-across-languages"
%%%

Two cues have a one-tick gap. The first language needs that tick to finish reading the first cue. The second language needs it to start reading the second cue. Each language fits one line independently. A shared timeline must show both captions during the gap.

Import `Gamelib.Presentation.CaptionSchedule.Solver`.

```lean
namespace TextExamples.SynchronizeCaptionTimesAcrossLanguages
open Gamelib

inductive KeyId where
  | first | last

def cues : List (Caption KeyId) :=
  [⟨0,.first,⟨0,1,by decide⟩⟩,⟨1,.last,⟨2,3,by decide⟩⟩]

def panels (lines : Nat) :=
  let p : Caption.Panel String Char :=
    { limit := lines, tokens := String.toList, measure := List.length, ticks := String.length }
  let en : KeyId → String | .first => "Go" | .last => "End"
  let es : KeyId → String | .first => "Ve" | .last => "Fin"
  let english := {p with ticks := fun s => if s == "Go" then 2 else 1}
  let spanish := {p with ticks := fun s => if s == "Ve" then 1 else 3}
  [english.onContent en, spanish.onContent es]

#guard (panels 1).all fun p => (p.retime 1 1 3 cues).isSome
#guard (Caption.Panel.retimeTogether 1 1 (panels 1) 3 cues).isNone
private def checkResult1 : Bool :=
  (Caption.Panel.minimumTogether 1 1 (panels 2) cues 8).any fun (width,rows) =>
    width == 3 && rows.map (fun r => (r.slot.start,r.slot.stop)) == [(0,2),(1,4)]
#guard checkResult1
end TextExamples.SynchronizeCaptionTimesAcrossLanguages
```

The example assigns reading times per phrase. Use one cue list and a panel per language. `onContent` applies the panel's reading and wrapping rules through a total lookup function. For fallible lookups, use {ref "text-check-substitutions-and-synchronize-translated-tracks"}[synchronize] below. Give repeated keys distinct occurrence data if the wording changes between uses. `check_onContent` proves that checking keys this way gives the same result as checking the rendered text.

Pass the lead and linger limits, panels, width and cues to `retimeTogether`. To find the least width, pass the cues and then the inclusive screen limit to `minimumTogether`. Each panel may use different line breaks. The output keeps the original cue keys and gives them a single set of timestamps. With no panels there are no display constraints, so the minimum is zero and the original times remain valid.

`minimumTogether_spec` proves that the returned width is minimal and the schedule works on every panel. A result of `none` rules out a shared schedule within the supplied limits.

Both the plain and fade-aware searches use `Threshold.findWith?`. It keeps the schedule at the smallest passing width seen so far. Each width costs at most one scheduling attempt, even when the screen limit is zero. For other searches, supply a function `Nat → Option α` whose success persists at larger inputs. The result at a larger input may differ.

Use the longest reading time across all panels when reasoning about a shared schedule. Suppose a cue must cover ticks 12 through 14, with two ticks of lead and one of linger. If one language needs six ticks to read it, the cue occupies ticks 10 through 15 on every panel. Even a language that needs only three ticks must reserve its lines for all six. On a one-line panel, the preceding cue must end by tick 10.

Use `sharedRetime` when the timestamps may vary by language.

## Find every failed caption substitution
%%%
tag := "text-caption-translation-errors"
%%%

Two dialogue lines use the same greeting. The second line lacks a name. The Spanish catalog also lacks the greeting, so both Spanish rows fail before substitution.

Import `Gamelib.Presentation.CaptionLocale.Translation`.

```lean
namespace TextExamples.CaptionErrors
open Gamelib

def messages : Localization String Nat Bool where
  locales := ["en","es"]
  keys := [0]
  parameters _ := [true]
  entries := [(("en",0),[.slot true])]

def rows : List (Caption Nat) :=
  [⟨8,0,⟨0,3,by decide⟩⟩, ⟨9,0,⟨4,7,by decide⟩⟩]

def errors := Caption.translationErrors messages.prepare
  (fun _ row _ => if row.booking == 8 then some "Ada" else none)
  ["en","es"] rows

#guard errors.map (fun x => (x.1,x.2.1.booking,x.2.2)) ==
  [("en",9,.unbound true),("es",8,.missing),("es",9,.missing)]

def cues := Caption.Sync.prepare messages.prepare
  (fun _ row _ => some (if row.booking == 8 then "Ada" else "June"))
  ["en","en"] rows

#guard (Caption.Sync.failures ["en"] cues).isEmpty
#guard (Caption.Sync.track "en" cues).map Caption.content == ["Ada","June"]
#guard (Caption.Sync.failures ["es"] cues).map (fun x => x.2.1.booking) == [8,9]
end TextExamples.CaptionErrors
```

Use `Caption.translate` for the first error in one language. Use `Caption.translationErrors` to check each requested language in order and each row in source order. Repeated languages and rows produce repeated diagnostics. An empty language list produces no errors. Check that list separately if you require a translation.

After supplying both names, prepare the cues once for repeated checks. Each cue stores one substitution result per distinct requested language. For other languages, such as Spanish in the second check, the lookup runs on demand. Repeated input rows keep their own values.

Check `Caption.Sync.failures` before reading a track. The renderer uses an empty string for failed substitutions. By `Caption.Sync.failures_empty_iff`, the report is empty exactly when direct translation succeeds with the rendered track for every language you checked.

`Caption.Sync.failures_prepare` proves that {ref "text-check-substitutions-and-synchronize-translated-tracks"}[synchronization] collects the same errors in the same order, including for languages outside the prepared cache.

## Check substitutions and synchronize translated tracks
%%%
tag := "text-check-substitutions-and-synchronize-translated-tracks"
%%%

Use `Caption.synchronize` when the input contains message keys and each occurrence supplies its own values. In this example, French needs one extra tick to display “!Ada”. Both tracks end at tick 4.

Import `Gamelib.Presentation.CaptionSync`.

```lean
namespace TextExamples.CheckSubstitutionsAndSynchronizeTranslatedTracks
open Gamelib

def messages : Localization String Nat Bool where
  locales := ["en","fr"]
  keys := [0]
  parameters _ := [true]
  entries := [(("en",0),[.slot true]), (("fr",0),[.literal "!",.slot true])]

def panel (_ : String) : Caption.Panel String Char where
  tokens := String.toList
  limit := 1
  measure := List.length
  ticks := String.length

def cues : List (Caption Nat) := [⟨8,0,⟨0,3,by decide⟩⟩]

private def checkResult1 : Bool :=
  match Caption.synchronize messages.prepare
      (fun _ r _ => if r.booking == 8 then some "Ada" else none)
      panel ["en","fr"] cues 0 1 10 with
    | .sized 4 [("en",[a]),("fr",[b])] =>
      a.content == "Ada" && b.content == "!Ada" && a.slot.stop == 4 && b.slot.stop == 4
    | _ => false
#guard checkResult1

def style (l : String) : Caption.FadePanel String Char where
  panel := panel l
  contrast _ := ⟨1,0,0,9⟩
  fade r := if r.content == "!Ada" then ⟨8,0⟩ else ⟨0,0⟩

def faded := Caption.synchronizeFades messages.prepare
  (fun _ r _ => if r.slot.stop == 3 then some "Ada" else none)
  style ["en","fr"] cues 0

private def checkResult2 : Bool :=
  match faded 3 10 with | .infeasible => true | _ => false
#guard checkResult2
private def checkResult3 : Bool :=
  match faded 4 10 with
    | .sized 4 [("en",[a]),("fr",[b])] =>
      a.slot.stop == 7 && b.slot.stop == 7 && b.content == "!Ada"
    | _ => false
#guard checkResult3
end TextExamples.CheckSubstitutionsAndSynchronizeTranslatedTracks
```

The last three arguments give the maximum lead, maximum linger and inclusive screen width. Substitutions use the original cue times. The search reuses the resulting strings as it tries new times.

* With no locales, you get `.empty`.
* For each failed substitution, `.errors` gives the locale, original cue and first text error. The list follows locale order and then cue order, including repeats. Fix these errors before checking layout.
* With complete translations, `.infeasible` rules out a common schedule within the limits.
* A `.sized` result gives the minimum width and one track per requested locale in order. `synchronize_spec` proves that the tracks share one schedule, preserve the translated content and fit their respective panels.

In `Caption.synchronizeFades`, each style sees the translated string and proposed times. The French fade above needs opacity of at least `2/5`. In a six-tick slot, only ticks 3 through 5 qualify. Extending the slot to seven ticks gives “!Ada” its fourth readable tick. The substitution still sees the original stop at tick 3. `synchronizeFades_spec` gives the same guarantees as `synchronize_spec` and proves that each returned track passes `checkFades`.

See {ref "audio-simulate-voice-stealing-on-an-audio-bus"}[voice stealing] to inspect rejected and interrupted sounds.
