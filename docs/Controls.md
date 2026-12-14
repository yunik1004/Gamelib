# Input and focus

[Module guide](Modules.md) · [Verification guide](Verification.md) · [Modeling guide](Modeling.md) · [Interacting systems](Systems.md)

Run each example in its own file with `lake env lean Check.lean`.

[Bindings and replay](#bindings-and-replay) · [Live input and counterexamples](#live-input-and-counterexamples) · [Focus and dialogs](#focus-and-dialogs)

## Bindings and replay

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

## Focus and dialogs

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
