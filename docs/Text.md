# Dialogue, localization and captions

[Module guide](Modules.md) · [Verification guide](Verification.md) · [Modeling guide](Modeling.md) · [Interacting systems](Systems.md)

Run each example in its own file with `lake env lean Check.lean`.

[Branching dialogue](#check-branching-dialogue) · [Endings](#check-whether-every-conversation-ends) · [Visible text](#find-a-missing-translation-during-play) · [Translations and layout](#translations-and-layout) · [Caption timing and space](#caption-timing-and-space)

## Check branching dialogue

A script maps each node to a spoken line, a menu or an ending. Use a finite node type and an exhaustive pattern match to give every destination a page. The script below tracks whether the player has a pass. The clerk offers the pass once. A second visit to the same menu lets the player return it and leave.

```lean
import Gamelib.Verification.Dialogue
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
```

Use `script.line` for the speaker and message key. `keys` includes every reply label on that page, even if its guard fails. Collect the keys across pages and remove duplicates before checking [translation coverage](#check-translations-and-display-budgets). `choices` returns only the visible input and label pairs in declaration order. A failed effect hides the reply and discards all state changes and signals from its batch. Replaying the selection applies the same effects to the current state.

`audit` counts each advance or choice as one input. The search distinguishes visits by node and game state. The last two searches reach the same menu with the pass in hand. Removing the return reply leaves the menu empty. Omitting its input from the audit list gives `.unlisted .returnPass`. A menu with multiple visible replies for one input gives `.duplicate` and rejects that input. Mutually exclusive replies may share an input.

- `.found path` gives a shortest playable path to a problem. Replay it and call `problem?` on the resulting state.
- `.cutoff` excludes problems through the supplied depth. Depth zero includes the opening page.
- `.unreachable` excludes menu problems in every reachable state. A valid menu can still lead into a loop. Check a specific ending with [route search](Planning.md#find-a-reachable-goal).
- `.invalidCertificate` gives no guarantee.

`Script.audit_spec` covers all playable inputs. If the supplied list misses an input, the search can report the menu where that input first becomes available. `Script.audit_unreachable` gives the corresponding guarantee for a reachable state.

## Check whether every conversation ends

A dialogue can offer an exit from every state and still let the player repeat a question forever. Use `Script.completion` to distinguish that case from a branch that loses all access to an ending.

```lean
import Gamelib.Verification.DialogueEndings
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
```

In the first script the player can ask any number of times, then leave. In the second, even the opening page has no route to an ending. The empty path identifies that starting state. The third script always ends after two inputs.

| Result | What the check establishes |
|---|---|
| `.menu path` | Replay the path and call `problem?` to diagnose the menu before checking endings. |
| `.trapped path` | After this path, no playable continuation reaches an ending. |
| `.loop setup cycle escape` | Every reachable state has an exit. After setup the nonempty cycle returns to the same page and game state. Repeat it any number of times before taking the escape. |
| `.bounded shortest longest` | Both paths reach endings. Every playable prefix can finish. No path exceeds the longest length, and every path of that length ends. |
| `.cutoff` | The search needs more depth to classify the conversation. |
| `.invalidCertificate` | The result failed validation. Draw no conclusion about termination. |

The limit bounds the depth needed to discover states. A shortcut can make this smaller than the longest playable conversation. The check counts successful inputs, including line advances. It assumes the player continues to supply inputs. It treats all declared endings as goals.

`Script.completion_spec` proves the result guarantees. `Script.loop_ends` proves that replaying the setup, any finite number of cycles and then the escape reaches an ending. Returning to the same page with different game state does not by itself form a cycle.

## Find the choice that closes a route

Use `Script.endingAccess` to select endings by result and final state. Here the player can leave the archive with or without a copy. Both replies lead to the same page.

```lean
import Gamelib.Verification.DialogueEndings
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
```

For `.lost path alternative`, replay `path.dropLast` and then `alternative`. This gives a shortest way to reach an accepted ending from the last decision. Taking the final input of `path` instead rules out every accepted ending, even if another ending remains possible.

`.available shortest` gives a shortest route from the opening and guarantees a route from every reachable state. The player can still loop. `.impossible` rules out every route from the opening. As with `completion`, handle `.menu`, `.cutoff` and `.invalidCertificate` before drawing conclusions about endings.

`Script.endingAccess_spec` proves these guarantees for every playable input sequence. `Script.lost_alternative` proves that replaying the replacement from the opening succeeds and that no extension of the original path succeeds. The depth limit applies to discovery from the opening. A route from the last decision can take more inputs if a shortcut reaches later pages from the opening.

## Find a missing translation during play

Use `Script.auditText` to find the shortest input sequence that exposes a menu or text error. This script has a French prompt and ending, but the French label for the only reply is missing.

```lean
import Gamelib.Verification.DialogueText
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
```

`TextPlan` supplies slot values, a metric and a limit for each state, locale and row. The example counts characters. Supply a font measurement for pixel limits. The line uses `action := none`. Reply labels use the state before the player chooses a reply. The audit checks menu errors first at each state, then checks each requested locale in list order, starting with the line. An empty locale list gives `.noLocales`.

`auditText_spec` proves that a found path is shortest. A cutoff excludes errors through the given depth. An invalid certificate gives no guarantee. After an exhaustive search returns `.unreachable`, `auditText_render` proves that each visible row renders nonblank and fits its budget on every playable visit. `textIssue_display` ties each reported error to a visible row and its render result.

Use `Localization.issues` separately for undeclared entries and missing translations on hidden or unreachable branches. For other state checks, `Script.auditWhere_spec` extends the same shortest-path guarantee to a predicate that flags every menu error.

## Check for indistinguishable replies

Two replies can fit the display and still look alike. Use `auditLabels` when players rely on the text to distinguish choices. Supply a comparison function for each locale. Here the menu draws every label in uppercase, so the player sees two buttons marked “READ”.

```lean
import Gamelib.Verification.DialogueText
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
```

The check compares visible replies after slot substitution. It excludes the prompt and compares each locale separately. Pass `fun _ text => text` for exact equality. The comparison function affects equality alone. If capitalization changes the width, apply it inside `TextPlan.measure` too.

At each state, menu and rendering errors take priority. `labelIssue_conflict` proves that the two reported labels belong to different inputs and compare equal. `auditLabels_spec` gives the shortest path guarantee. After `.unreachable`, `auditLabels_visible` proves every visible reply has a label in each requested locale. `auditLabels_unique` proves that equal labels identify the same input on every playable visit.

The underlying `keyConflict? key value rows` compares each row with the first row under its key. It returns the first disagreeing pair in input order. `keyConflict_none` proves that a clear result means every key maps to a single value among the supplied rows.

## Translations and layout

### Check translations and display budgets

Declare each message key and the slots it needs. The translation can reorder those slots. In this score display, the second translation puts the score before the name.

```lean
import Gamelib.Presentation.Localization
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
```

`Localization.issues` checks that both declaration lists are nonempty and contain no duplicates. Each declared pair needs one translation, and every translation needs a declared pair. `lookup_iff` requires a permutation of the slot list, so repeating a slot changes the required count. Use separate keys for plural forms or other variants that need different slots.

Keep `scores.prepare` for repeated lookups. `Localizer.render` reports the first unbound slot, rejects strings empty after trimming ASCII whitespace and measures the substituted text. Supply the metric for the target display. `String.length` counts Unicode code points and `String.utf8ByteSize` counts bytes. Neither measures the width of rendered glyphs.

`Localization.audit` reports table errors first. Once the table passes, it requires at least one set of values for each locale and key. Indices start at zero within each pair. `audit_iff` and `render_iff` describe exactly what the supplied samples establish.

For a bound on every possible substitution, give each slot a maximum length. Here the score display fits in 14 code points whenever the name uses at most eight and the score at most four.

```lean
import Gamelib.Presentation.Localization
open Gamelib

def line : List (TextPart Bool) := [.slot false,.literal ": ",.slot true]
def cap (isScore : Bool) := if isScore then 4 else 8

example (value : Bool → String) (h : ∀ k, (value k).length ≤ cap k) :
    (TextPart.format line value).length ≤ 14 := by
  exact Nat.le_trans (TextPart.format_length_le line value cap (fun k _ => h k)) (by decide)
```

`TextPart.extent` charges each slot occurrence. Use `format_bytes_le` for byte budgets. For a custom metric, `format_le` requires proof that the empty string measures zero and joining two strings costs at most the sum of their measurements.

### Fit translated dialogue into a text box

Use `Localizer.substitute` to validate the translation and fill its slots before choosing line breaks. Give `LineWrap.fit` an ordered list of tokens, a test for one complete line and a maximum line count. Each token stays intact.

This example uses single spaces between words and counts code points. The substituted name fits on the first line. A longer name may need its own line.

```lean
import Gamelib.Presentation.Localization
import Gamelib.Presentation.Wrapping
open Gamelib

def prompts : Localization String Nat Unit where
  locales := ["en"]
  keys := [0]
  parameters := fun _ => [()]
  entries := [(("en", 0), [.literal "Welcome ", .slot (), .literal " to camp"])]

def fits (words : List String) := decide ((String.intercalate " " words).length ≤ 12)

#guard match prompts.prepare.substitute "en" 0 (fun _ => some "Mira") with
  | .error _ => false
  | .ok text =>
    (LineWrap.fit fits (text.splitOn " ") 2).toOption ==
      some [["Welcome", "Mira"], ["to", "camp"]]

#guard match LineWrap.fit fits ["Welcome", "Alexandra", "to", "camp"] 2 with
  | .error (.overflow 3 2) => true
  | _ => false
```

Choose token boundaries for the language and content. For example, keep an icon together with its caption or reject a candidate line that starts with closing punctuation. Supply a font measurement function if the box uses pixel widths. The library does not infer word boundaries or glyph widths.

`LineWrap.wrap` minimizes the line count and prefers longer first lines on ties. It considers every possible contiguous line, including cases where a short line fails but a longer one passes. It tests at most one candidate per contiguous interval. The cost of measuring each candidate depends on the supplied test. Use separate calls for paragraphs with mandatory breaks.

`wrap_sound` proves that every line passes, concatenation restores the input tokens and no valid layout uses fewer lines. `wrap_none_iff` explains `.noLayout` when no partition works. `.overflow needed limit` reports the minimum required count when a layout exists but the box is too short. `fit_iff` proves that fitting succeeds exactly when a valid layout meets the limit. Empty input needs zero lines.

### Size one dialogue box for several translations

Use `LineWrap.Box.minimumWidth` when the line count is fixed and the width is still open. Use `LineWrap.sharedWidth` to size a box for several samples. Each sample can use its own line limit, break rules and measurement function.

In this example, the English label needs four code points per line. The French label needs nine because the second line contains both “la” and “partie”.

```lean
import Gamelib.Presentation.Wrapping
open Gamelib.LineWrap

def label (locale : String) : Box String where
  tokens := if locale == "fr" then ["Charger", "la", "partie"] else ["Load", "game"]
  limit := 2
  measure := fun words => (String.intercalate " " words).length

#guard (label "en").minimumWidth.toOption == some 4
#guard sharedWidth label ["en", "fr"] == .sized "fr" 9
#guard ((label "fr").layout 9).toOption == some [["Charger"], ["la", "partie"]]
#guard ((label "fr").layout 8).toOption == none
```

`Box.allowed` defaults to accepting any line. Use it to restrict breaks independently of width. For example, reject a line beginning with closing punctuation. `Box.measure` receives the complete candidate line, so it can account for kerning or spacing. The search first finds a layout without a width limit. Its widest line supplies an upper bound for binary search. The measured width of a longer string can be smaller than that of a shorter one.

- `.sized sample width` names the first sample requiring that width. `sharedWidth_iff` proves that all supplied samples fit exactly at widths greater than or equal to the result.
- `.blocked sample issue` identifies the first sample that cannot fit at any width. Check its break rules for `.noLayout` or its line limit for `.overflow`.
- `.empty` means there were no samples. A sample with no tokens needs zero lines and zero width.

For variable text, include the substitutions you want to cover in the sample IDs. The bound applies only to those samples and their supplied metrics.

### Find ambiguous controls after translation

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

## Caption timing and space

### Check captions against audible playback

A bell interrupts a line at tick 4. The first subtitle disappears at tick 3, leaving one tick of speech uncovered. The bell subtitle stays up one tick after the sound ends.

```lean
import Gamelib.Presentation.Captions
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
```

Pass rows for one bus. Each row refers to a zero-based index in the original booking list, including bookings on other buses. The predicate selects occurrences that need coverage. The last two arguments allow early display and extra time after playback, in ticks. Even an optional caption must fit those limits. A row for a rejected request, another bus or an unknown index always appears in `outside`.

The compiled audit groups both captions and playback durations by booking index. `groupByKey_lookup` proves that each lookup returns the same rows as filtering the input, including duplicates. Gaps follow booking order. Outside rows follow caption order.

`Window.coveredUntil` sorts the windows and scans for the first uncovered tick from a given start. Adjacent and overlapping rows can jointly cover a line. `Caption.gap_spec` proves that each reported gap is the first missing tick for that occurrence. `Caption.audit_iff` relates success to the voices in `playingAt` at every tick. Content can hold text or a localization key. The check covers timing only.

### Align captions with a gain threshold

A line starts at tick 1, reaches half gain at tick 3 and loses its voice to a bell at tick 6. The caption covers ticks 3, 4 and 5. Checking the entire playback would also require captions for ticks 1 and 2.

```lean
import Gamelib.Presentation.CaptionGain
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

def size (n : Nat) (cs : List (Caption String)) :=
  Caption.minimumVoices cs () clips fade (fun _ => 1/2) spoken 0 0 (need n) id

#guard size 3 rows == some 1
#guard size 4 rows == none
#guard size 4 [⟨0,"This way.",⟨3,8,by decide⟩⟩] == some 2
```

`Caption.auditGain` applies lead and linger allowances to the interval where a playing voice reaches the supplied gain. An occurrence that never reaches the threshold needs no coverage. Any row for that occurrence appears in `outside`, regardless of tolerance. Use [minimum playback at a gain threshold](Audio.md#require-playback-above-a-gain-threshold) to require the line itself to play.

`auditGain_iff` characterizes a passing report and `gainGap_spec` identifies the first missing qualifying tick. `auditGain_zero` proves that a zero threshold gives the same report as `audit`. Changing only the text preserves timing diagnostics by `auditGain_map`. Gain is a scheduled coefficient, so choose the threshold for your design and check intelligibility separately.

### End captions when a voice is replaced

A bell replaces a spoken line at tick 4. A second line tries to start during the protected bell. Check the first subtitle for lingering text and the second for a line that never played.

```lean
import Gamelib.Time.VoiceStealing
import Gamelib.Presentation.Captions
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
```

Use the same bus and original booking list for playback and caption checks. Changing their order changes the occurrence IDs. `Stealing.durations` computes the trace and returns lengths in booking order. Use `traceDurations` to reuse existing frames. A sound displaced at its start tick has length zero.

`Stealing.duration_iff` proves that a voice appears in the playback snapshot exactly from its start through the last tick before its computed end. This covers every tick, including those between arrivals. The result describes voice allocation before gain or mute settings.

`Caption.auditTrace_iff` connects a passing report to coverage of every required playing voice and the permitted margins for each caption. `Caption.gapTrace_spec` identifies the first uncovered playing tick for each reported occurrence. Both proofs require the frames to account for every active voice and arrival. Supply `bus.follows_frames () sounds` for this example. The fixed-priority policy provides the same guarantee through `VoicePool.follows_frames`.

### Check captions after volume and fades

A line fades in at half volume. It reaches the output threshold of one quarter at tick 3. A muted bell takes the channel at tick 6. The line has five ticks of playback but only three qualifying ticks.

```lean
import Gamelib.Presentation.CaptionGain
import Gamelib.Time.VoiceStealing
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
```

The line could reach five qualifying ticks with uninterrupted playback. The bell could reach zero at this volume. Adding a channel can help the line. Changing the bell's volume, threshold or minimum is necessary for its check to pass. Fixing the subtitle clears the timing issue while both playback shortfalls remain.

Use a constant linear volume per occurrence. Nonpositive volume mutes a voice while it still occupies a channel. The threshold is inclusive, so choose a positive value to exclude silence. The check multiplies each voice’s fade gain by its volume. It does not sum simultaneous signals or apply time-varying ducking.

`Caption.auditMix_iff` relates a passing report to playback minimums, caption coverage and display margins. `Caption.mixGap_spec` identifies the first qualifying tick without text. Supply `policy.follows_frames () sounds` with the original bookings and frames for either playback policy.

### Check captions across ducking intervals

A bell lowers a spoken line by 6 dB. An alert cuts the bell at tick 5. During the two-tick release the reduction falls to 3 dB at tick 6. This design requires a caption again as soon as attenuation is at most 3 dB.

```lean
import Gamelib.Presentation.CaptionDucking
import Gamelib.Time.VoiceStealing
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
```

The two tests are independent. The voice must reach its linear fade threshold and the strongest active reduction must stay at or below its dB cap. To include a fixed volume, pass `Fade.levelFor volume threshold` as the fade threshold. For captions that must remain visible throughout speech regardless of ducking, use [the playback trace check](#end-captions-when-a-voice-is-replaced).

`duckGaps` checks missing coverage only. Text may continue through a quiet interval. It merges caption windows with intervals above the cap, so long clips need no per-tick scan. A negative cap exempts every tick. `Caption.duckGaps_empty_iff` proves exact coverage of required ticks and `Caption.duckGap_spec` identifies the first missing tick per occurrence. `VoicePool.Follows.ducks_trigger` connects the trigger windows to actual playback on the source bus.

### Require both playback and captions

In the example above, the line plays for five ticks before the bell interrupts it. Three ticks reach half gain, one short of the four required. The caption covers all three, so timing passes while playback fails. With two voices the line reaches half gain for five ticks. Now the caption ends two ticks early. Extending it to tick 8 makes two voices sufficient.

`Caption.auditPlayback` checks both requirements on one trace. The `timing` field gives the usual caption report. Each entry in `shortfalls` lists the booking index, total ticks played, qualifying ticks, requested ticks and maximum qualifying ticks with uninterrupted playback. When the request exceeds that maximum, adding voices cannot fix it. The function selecting occurrences for captions and the function specifying playback minimums are independent. Use a zero minimum to allow rejection.

`auditPlayback_iff` proves that a passing report satisfies both the playback minimums and the caption audit. `minimumVoices` tests pool sizes from zero through peak demand for a fixed priority policy. `minimumVoices_spec` proves that it returns the smallest passing size or `none` if every size fails. A larger pool can expose new caption gaps, so the first passing size makes no guarantee about later sizes. For custom checks on playback durations, use `VoicePool.leastForDurations`.

### Generate caption times from playback

The line below reaches half gain at tick 3. A bell interrupts it at tick 6, leaving three qualifying ticks. The text needs seven ticks to read. Allowing two extra ticks on each side gives the display interval from tick 1 through tick 7. With only one extra tick on each side, the reader loses two ticks.

```lean
import Gamelib.Presentation.CaptionTiming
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
```

`timeRows` takes a function that supplies optional content per occurrence and a reading time function in ticks. The example assigns one tick per Unicode code point. Supply your own metric for each language. A missing text choice or zero qualifying ticks produces no row. Check required playback separately with `auditPlayback`.

`readingWindow` extends the end first, then moves the start earlier without crossing tick zero. `readingWindow_best` proves that this minimizes the reading deficit, then the total display time, then the advance before playback. `readingShortfalls` pairs each short row with its exact deficit.

`timeRows_audit` proves that the generated rows pass `auditGain` with the same margins, thresholds and content selection. Each row gets its own timing decision. Extending one row can crowd the next, so check the combined panel with `Panel.check` using the same reading metric.

### Budget reading time during caption fades

A caption can fit the panel for its entire slot and still fade too quickly to read. Count only ticks that meet the foreground contrast threshold. Reserve the panel lines for the entire slot, including the faint ends of the animation.

```lean
import Gamelib.Presentation.CaptionFade
import Gamelib.Presentation.CaptionSchedule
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
```

The example assigns one reading tick per code point. Replace `ticks` with the reading budget for each locale. With [linear-light contrast](Systems.md#check-text-opacity-during-a-fade), the text needs opacity `7/12`. The rise costs seven ticks and the fall costs six. The 17-tick slot leaves four readable ticks. The shared schedule needs 18 ticks to fit “Vamos” and “Go”.

For an existing schedule, `Caption.Panel.fadeIssues` reports the original row and either `.short` with actual and required reading ticks or `.noContrast` for invalid contrast inputs or an unreachable threshold. `checkFades` also checks wrapping and simultaneous line demand. Both accept per-row contrast and fade functions and use the actual ramps, even when the slot clips them.

For planning, `withTextFade` applies one contrast and fade to a panel. It returns `none` if fully opaque text fails. Otherwise `withTextFade_iff` proves that the adjusted panel fits exactly when the original passes `checkFades` and neither ramp is clipped. Ramps may overlap. Apply the adjustment before [synchronizing locales](#synchronize-caption-times-across-languages). A failed search under this policy leaves schedules with clipped ramps undecided.

### Schedule captions with clipped fades

When a caption is shorter than its rise or fall, `Fade.gain` caps that ramp at the display duration. Extending a slot can reduce its peak opacity. With two eight-tick ramps, a two-tick slot peaks at `1/2`, a three-tick slot at `1/3`, and a four-tick slot at `1/2`. The caption below needs one tick at opacity `2/5` or higher.

```lean
import Gamelib.Presentation.CaptionFade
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
```

The original slot must remain covered. The search cannot shrink it to two ticks, so it extends the stop to tick five. Each track supplies its own panel, contrast and ramps. The style functions receive the candidate row, including the proposed start and stop. Use `FadePanel.onContent` to apply both layout and style to text from a lookup. For missing messages or substitutions, use [`Caption.synchronizeFades`](#check-substitutions-and-synchronize-translated-tracks).

`Caption.FadePanel.retimeTogether_spec` proves that every returned schedule meets the lead and linger limits and passes `checkFades` for every track. A result of `none` rules out a shared schedule under those constraints. The search first tests a complete schedule with the shortest extensions needed for the raw reading times, using linger before lead. If that fails, it reserves lines for fixed rows and the intervals that every valid schedule must include. When a mandatory interval already meets the reading budget and passes the row rule, the search fixes that interval. Extending it could only occupy more lines.

For the remaining rows, the search tries shorter extensions first and backtracks on conflicts. It can visit exponentially many combinations and makes no claim about total extension across all rows. Keep the timing allowances small when many alternatives remain.

Use `Caption.FadePanel.minimumTogether` to find the narrowest panel and a shared schedule. The last argument limits the width, including both zero and the limit. A schedule that fits still works at a greater width, so the search can use binary search even when extending a slot hurts readability. `minimumTogether_spec` proves minimality on success and rules out every width in range on failure.

For other timing rules, `Caption.Panel.retimeWhere` accepts a predicate on each proposed row after the width argument. The predicate may depend on the booking index or timestamps. The panel checks still cover the entire schedule. To minimize width under the same rule, call `Caption.Panel.minimumWhere lead linger panels allow rows screen`.

### Adjust caption times to fit a shared panel

The first caption must cover ticks 3 through 5 and needs seven ticks of reading time. Adding three ticks at the end would overlap the next caption at tick 8. On a single-line panel, the solver starts the first caption at tick 1 and ends it at tick 8.

```lean
import Gamelib.Presentation.CaptionSchedule
open Gamelib

def panel : Caption.Panel String Char where
  limit := 1
  tokens := String.toList
  measure := List.length
  ticks := String.length

def speech : List (Caption String) :=
  [⟨0,"Go now!",⟨3,6,by decide⟩⟩,⟨1,"OK",⟨8,12,by decide⟩⟩]

#guard (panel.retime 2 3 7 speech).any fun rows =>
  rows.map (fun r => (r.slot.start,r.slot.stop)) == [(1,8),(8,12)] && panel.check rows 7
#guard (panel.retime 1 3 7 speech).isNone
#guard ({panel with limit := 2}.retime 1 3 7 speech).isSome
```

Pass the maximum lead, maximum linger, panel width and mandatory intervals to `Panel.retime`. For intervals from playback, call `Caption.timeRows` with zero lead and linger first. This applies the allowances once. `Panel.Retimed.auditGain` proves that a zero-margin timing audit still passes after adjustment with the supplied margins.

Each output keeps the booking, content and input order. The search first tries all captions together at their latest possible starts, using linger before lead. If that fails, each panel checks whether the text can wrap, whether enough reading time exists and whether the intervals that every valid schedule must cover exceed its line limit.

If those checks pass, the search reserves lines for scheduled captions and for the intervals that the remaining captions must cover to meet their reading times. Each panel computes the intervals where the current cue would exceed its line limit. For example, suppose a cue must cover ticks 8 and 9. If other captions fill the panel through tick 6 and again from tick 12, the cue can start at tick 7 at the earliest and must stop by tick 12. That leaves one tick of lead and two ticks of linger. This works even if the input lists the later cue first.

The search then tries alternative starts and drops partial schedules that already exceed a panel limit. It considers only the shortest windows that meet each reading time and cover the mandatory interval. Every longer valid window contains such a window. The search generates one start at a time and stops at the first complete schedule. A wider timing range can increase the number of attempts. The number of combinations can still grow exponentially with the number of captions.

`Panel.retime_spec` proves that a result satisfies the timing and panel requirements. A result of `none` rules out every permitted timing and line break combination at that width. Splitting a caption, changing its text or moving its mandatory interval falls outside this search.

### Size a panel for overlapping captions

Two speakers share three lines. With room for two characters per line, each speaker needs two lines. A width of three lets the second speaker fit on one line during the overlap.

```lean
import Gamelib.Presentation.CaptionPanel
open Gamelib

def panel : Caption.Panel String Char where
  limit := 3
  tokens := String.toList
  measure := List.length
  ticks text := (text.length + 1) / 2

def captions : List (Caption String) :=
  [⟨0,"Wait",⟨0,5,by decide⟩⟩, ⟨1,"Go!",⟨3,6,by decide⟩⟩]

#guard (panel.crowded captions 2).map (fun (w,_) => (w.start,w.stop)) == [(3,5)]
#guard panel.minimumWidth captions 10 == some 3
#guard panel.check captions 3
#guard (panel.tooBrief captions).isEmpty
```

This example assumes a fixed-width font, a break after any character and two characters per tick. Supply your own tokens, legal lines (`allowed`), whole-line width metric (`measure`) and minimum display duration (`ticks`). The duration defaults to zero. It applies to each caption independently, so simultaneous speakers share screen space but have separate reading time checks.

Use `tooBrief` for short display times and `unwrappable` for rows without a legal layout at a given width. `crowded` lists half-open intervals with all active rows and their line breaks. A row without a layout contributes zero lines to that report and fails `check`. An empty token list takes zero lines.

`check_iff` proves that a passing check is equivalent to the existence of legal line breaks that meet the line budget at every tick and satisfy the duration checks. `minimumWidth_spec` proves the least passing width or rules out every width through the supplied screen limit. Run `Caption.audit` separately to check the same rows against audio playback.

### Share a caption panel across locales

Use the same booking indices and times for each language. Supply a value function that can vary by locale and occurrence. Here the two captions overlap, so each gets one of the two available lines during the overlap.

```lean
import Gamelib.Presentation.CaptionLocale
import Gamelib.Presentation.CaptionSchedule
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

#guard match Caption.Panel.sharedWidth panel track messages.locales 8 with
  | .sized 5 => true
  | _ => false

#guard match Caption.Panel.sharedWidth panel track messages.locales 4 with
  | .blocked [("fr",.ok rows)] => !(panel "fr" |>.crowded rows 4).isEmpty
  | _ => false

def timed (locale : String) := {panel locale with ticks := String.length}

#guard match Caption.Panel.sharedRetime 0 2 timed track messages.locales 8 with
  | .sized 5 [("en",en),("fr",fr)] =>
    en.map (·.slot.stop) == [3,5] && fr.map (·.slot.stop) == [3,7]
  | _ => false

#guard match Caption.Panel.sharedRetime 0 1 timed track messages.locales 8 with
  | .blocked [("fr",.ok _)] => true
  | _ => false
```

`Caption.translate` returns the first failed row and its `TextError` for each locale. On success it preserves booking indices, windows and row order. Use `Localization.issues` to check the entire catalog, including keys absent from the scene.

With the same audio schedule, pool and tolerances, run `Caption.audit` once on the source keys. `Caption.translate_audit_ok` proves that every successful translation gives the same timing verdict. Check layout and reading time for each locale. If dubbing changes playback, audit the new schedule separately.

`sharedWidth` prepares each requested track once and searches through the inclusive width limit. Use the same width unit across locales. Each panel can supply its own font metric, break rules, line limit and minimum reading time. The result is `.empty` for no locales. A `.blocked` list retains input order and duplicates. Each entry holds either a translation error or the translated rows for further checks with `tooBrief`, `unwrappable` and `crowded`.

`sharedWidth_spec` proves that the failure list identifies exactly the locales that cannot pass within the limit. A `.sized` result gives the least width that fits all supplied tracks. This guarantee covers the substitution values you supplied.

### Adjust timing independently for each locale

In the example above, the second caption has three mandatory ticks. At one tick per code point, “Go” fits and “Allez” needs two more ticks. With two ticks of linger, `sharedRetime` returns a common width of five. The English caption ends at tick 5 and the French one ends at tick 7. Allowing only one extra tick blocks French at every width.

Pass the lead and linger limits, locale-specific panels, track function, locales and inclusive screen width. A `.sized` result includes the adjusted tracks in locale order. A `.blocked` entry with `.error` preserves the input error. An entry with `.ok` contains the original rows that could not fit with the permitted timing changes. Repeated locales remain in the output. No locales gives `.empty`.

`sharedRetime_spec` proves that the width is minimal and each adjusted track satisfies its panel and timing constraints. For one track, use `minimumRetimedWidth` to find the width and `retime` to obtain the rows. Both width searches rely on the fact that any legal timing and wrapping at a given width still fits a wider panel.

### Synchronize caption times across languages

Two cues have a one-tick gap. The first language needs that tick to finish reading the first cue. The second language needs it to start reading the second cue. Each language fits one line independently. A shared timeline must show both captions during the gap.

```lean
import Gamelib.Presentation.CaptionSchedule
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
#guard (Caption.Panel.minimumTogether 1 1 (panels 2) cues 8).any fun (width,rows) =>
  width == 3 && rows.map (fun r => (r.slot.start,r.slot.stop)) == [(0,2),(1,4)]
```

The example assigns reading times per phrase. Use one cue list and a panel per language. `onContent` applies the panel's reading and wrapping rules through a total lookup function. For fallible lookups, use [synchronize](#check-substitutions-and-synchronize-translated-tracks) below. Give repeated keys distinct occurrence data if the wording changes between uses. `check_onContent` proves that checking keys this way gives the same result as checking the rendered text.

Pass the lead and linger limits, panels, width and cues to `retimeTogether`. To find the least width, pass the cues and then the inclusive screen limit to `minimumTogether`. Each panel may use different line breaks. The output keeps the original cue keys and gives them a single set of timestamps. With no panels there are no display constraints, so the minimum is zero and the original times remain valid.

`minimumTogether_spec` proves that the returned width is minimal and the schedule works on every panel. A result of `none` rules out a shared schedule within the supplied limits.

Both the plain and fade-aware searches use `Threshold.findWith?`. It keeps the schedule at the smallest passing width seen so far. Each width costs at most one scheduling attempt, even when the screen limit is zero. For other searches, supply a function `Nat → Option α` whose success persists at larger inputs. The result at a larger input may differ.

Use the longest reading time across all panels when reasoning about a shared schedule. Suppose a cue must cover ticks 12 through 14, with two ticks of lead and one of linger. If one language needs six ticks to read it, the cue occupies ticks 10 through 15 on every panel. Even a language that needs only three ticks must reserve its lines for all six. On a one-line panel, the preceding cue must end by tick 10.

Use `sharedRetime` when the timestamps may vary by language.

### Check substitutions and synchronize translated tracks

Use `Caption.synchronize` when the input contains message keys and each occurrence supplies its own values. In this example, French needs one extra tick to display “!Ada”. Both tracks end at tick 4.

```lean
import Gamelib.Presentation.CaptionSync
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

#guard match Caption.synchronize messages.prepare
    (fun _ r _ => if r.booking == 8 then some "Ada" else none)
    panel ["en","fr"] cues 0 1 10 with
  | .sized 4 [("en",[a]),("fr",[b])] =>
    a.content == "Ada" && b.content == "!Ada" && a.slot.stop == 4 && b.slot.stop == 4
  | _ => false

def style (l : String) : Caption.FadePanel String Char where
  panel := panel l
  contrast _ := ⟨1,0,0,9⟩
  fade r := if r.content == "!Ada" then ⟨8,0⟩ else ⟨0,0⟩

def faded := Caption.synchronizeFades messages.prepare
  (fun _ r _ => if r.slot.stop == 3 then some "Ada" else none)
  style ["en","fr"] cues 0

#guard match faded 3 10 with | .infeasible => true | _ => false
#guard match faded 4 10 with
  | .sized 4 [("en",[a]),("fr",[b])] =>
    a.slot.stop == 7 && b.slot.stop == 7 && b.content == "!Ada"
  | _ => false
```

The last three arguments give the maximum lead, maximum linger and inclusive screen width. Substitutions use the original cue times. The search reuses the resulting strings as it tries new times.

* With no locales, you get `.empty`.
* For each failed substitution, `.errors` gives the locale, original cue and first text error. The list follows locale order and then cue order, including repeats. Fix these errors before checking layout.
* With complete translations, `.infeasible` rules out a common schedule within the limits.
* A `.sized` result gives the minimum width and one track per requested locale in order. `synchronize_spec` proves that the tracks share one schedule, preserve the translated content and fit their respective panels.

In `Caption.synchronizeFades`, each style sees the translated string and proposed times. The French fade above needs opacity of at least `2/5`. In a six-tick slot, only ticks 3 through 5 qualify. Extending the slot to seven ticks gives “!Ada” its fourth readable tick. The substitution still sees the original stop at tick 3. `synchronizeFades_spec` gives the same guarantees as `synchronize_spec` and proves that each returned track passes `checkFades`.

See [voice stealing](Audio.md#simulate-voice-stealing-on-an-audio-bus) to inspect rejected and interrupted sounds.
