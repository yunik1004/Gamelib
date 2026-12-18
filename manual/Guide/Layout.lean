import VersoManual
import Gamelib.Interaction.Access.Exposure
import Gamelib.Interaction.Interface
import Gamelib.Interaction.Focus.Basic
import Gamelib.Interaction.FocusScroll
import Gamelib.Interaction.Layout
import Gamelib.Interaction.Pagination
import Gamelib.Interaction.Pointer.Aim
import Gamelib.Interaction.Responsive
import Gamelib.Interaction.ScreenFlow
import Gamelib.Interaction.Scroll
import Gamelib.Interaction.ScrollClear
import Gamelib.Interaction.ScrollMotion
import Gamelib.Interaction.ScrollReplay
import Gamelib.Interaction.ScrollTuning
import Gamelib.Presentation.SceneLighting
import Gamelib.Presentation.Smoke

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Layout and scrolling" =>
%%%
tag := "layout"
%%%

Use one coordinate system for each panel.

*Widget layout*

- {ref "layout-place-widgets-inside-a-safe-area"}[Place widgets inside a safe area]
- {ref "layout-responsive"}[Move a toolbar at a viewport breakpoint]
- {ref "layout-screen-flow"}[Check a map after a swipe and a resize]
- {ref "layout-pointer-aim"}[Measure click tolerance at a fixed point]
- {ref "layout-check-proposed-slots"}[Check proposed notice slots]
- {ref "layout-place-timed-notices-without-overlap"}[Place timed notices without overlap]
- {ref "layout-choose-paths-for-moving-notices"}[Choose paths for moving notices]
- {ref "layout-stack-notices-or-menu-buttons"}[Stack notices or menu buttons]
- {ref "layout-page-through-a-list-and-keep-the-preferred-slot"}[Page through a list and keep the preferred slot]
- {ref "layout-restore-selection-after-sorting-or-filtering"}[Restore selection after sorting or filtering]

*Focus and visibility*

- {ref "layout-scroll-to-a-focused-control"}[Scroll to a focused control]
- {ref "layout-keep-a-focused-row-clear-of-fixed-overlays"}[Keep a focused row clear of fixed overlays]
- {ref "layout-find-the-shortest-focus-replay-that-leaves-a-control-obscured"}[Find the shortest focus replay that leaves a control obscured]

*Motion and deadlines*

- {ref "layout-set-a-scroll-speed-for-a-focus-deadline"}[Set a scroll speed for a focus deadline]
- {ref "layout-replay-interrupted-scrolling"}[Replay interrupted scrolling]
- {ref "layout-fit-one-scroll-speed-to-several-recordings"}[Fit one scroll speed to several recordings]

*Scene previews*

- {ref "layout-scene-lighting"}[Check a spotlight and a camera lens]
- {ref "layout-smoke"}[Move smoke between rooms and steer sparks]

# Place widgets inside a safe area
%%%
tag := "layout-place-widgets-inside-a-safe-area"
%%%

Reserve 24 pixels on the left for a cutout and 16 at the bottom for system gestures. Center a dialog in the remaining area. Place a full-width notice at the top of that same area.

Import `Gamelib.Interaction.Layout.Frame`.

```lean
namespace LayoutExamples.PlaceWidgetsInsideASafeArea
open Gamelib

def screen : Rect := ⟨0,0,800,480⟩
def edges : Insets := { left := 24, bottom := 16 }
def dialog : FrameSpec := ⟨.center 320,.center 160,edges⟩
def notice : FrameSpec := { vertical := .leading 32, margins := edges }

#guard dialog.minimum == some (344,176)
#guard dialog.place screen == some ⟨252,152,320,160⟩
#guard notice.place screen == some ⟨24,0,776,32⟩
#guard dialog.place ⟨0,0,343,480⟩ == none

def menu : Panel String Unit Unit Unit where
  viewport := screen
  widgets := [{ id := "back", frame := ⟨0,8,48,48⟩, handle := fun _ _ => some () }]

#guard menu.valid
#guard menu.outsideSafe () edges == ["back"]
end LayoutExamples.PlaceWidgetsInsideASafeArea
```

Use `leading` for left or top and `trailing` for right or bottom. With an odd number of spare pixels, `center` leaves the extra pixel on the right or bottom. To nest a frame, pass the parent's output rectangle to the child's `place`. Coordinates include the parent's origin.

`FrameSpec.place_iff` gives the exact width and height thresholds for one frame. A zero fixed size has no minimum and fails on every screen. A filled axis needs one pixel after margins. Two frames can still overlap. Check `Panel.conflicts` after placement.

`Panel.outsideSafe` lists visible widgets in panel order, including disabled controls. If the margins consume the viewport, every visible widget fails. For a full-screen backdrop, filter the panel with `Panel.forGesture` to check only the controls that need safe margins.

Use `Panel.clip` when a parent masks part of a child panel. Both viewports use screen coordinates. The button below spans columns 4 through 7. Only columns 6 and 7 receive clicks. The handler still sees the original screen coordinate.

Import `Gamelib.Interaction.Interface`.

```lean
namespace LayoutExamples.ClipPanel
open Gamelib

def child : Panel String Unit Unit Point2 where
  viewport := ⟨0,0,8,6⟩
  widgets := [{id := "next", frame := ⟨4,2,4,2⟩, handle := fun _ pt => some pt}]
def parent : Rect := ⟨6,0,10,6⟩
def cropped := child.clip parent

#guard child.viewport.intersection parent == ⟨6,0,2,6⟩
#guard cropped.hit () (5,2) == none
#guard cropped.binding.resolve () ⟨(),(),(6,2)⟩ == some (6,2)
#guard cropped.hit () (8,2) == none
#guard cropped.focusOrder () == ["next"]
#guard child.valid && !cropped.valid

example (pt : Point2) :
    cropped.hit () pt = if parent.contains pt then child.hit () pt else none :=
  child.clip_hit parent () pt
end LayoutExamples.ClipPanel
```

Clipping changes the viewport alone. `Panel.valid` requires every frame to fit inside that viewport. Check the original panel for layout errors when you intend to crop a frame. `Panel.conflicts` still compares the full frames.

To measure the part of a button inside the viewport, call `trimToViewport` after `clip`. Here the button spans 100 pixels. Its frame keeps 60 pixels after trimming. A disabled overlay covers the middle 52 pixels, leaving two strips, each four pixels wide.

Import `Gamelib.Interaction.Scroll`, `Gamelib.Interaction.Access.Exposure`.

```lean
namespace LayoutExamples.TrimTargets
open Gamelib

def panel : Panel String Unit Unit Unit := ⟨⟨0,0,100,40⟩,[
  {id := "play", frame := ⟨0,0,100,40⟩, handle := fun _ _ => some ()},
  {id := "cover", frame := ⟨24,0,52,40⟩, enabled := fun _ => false, handle := fun _ _ => none}]⟩
def masked := panel.clip ⟨20,0,60,40⟩
def screen := masked.trimToViewport

#guard !masked.valid && screen.valid
#guard screen.smallTargets () (60,40) == []
#guard screen.smallTargets () (61,40) == ["play"]
#guard screen.pointerGaps () (4,40) == some []
#guard screen.pointerGaps () (5,40) == some ["play"]

example (pt : Point2) : screen.hit () pt = masked.hit () pt :=
  masked.trimToViewport_hit () pt
end LayoutExamples.TrimTargets
```

`smallTargets` checks frame dimensions. `pointerGaps` looks for a contiguous rectangle that receives clicks. Trimming drops empty frames, so use the original focus order to navigate to controls outside the viewport. Check IDs before trimming if an offscreen duplicate would be a layout error.

# Move a toolbar at a viewport breakpoint
%%%
tag := "layout-responsive"
%%%

Move the toolbar from the top edge to the right when the usable viewport reaches 640 by 360 pixels. Fade it from half to full opacity over four ticks.

Import `Gamelib.Interaction.Responsive`.

```lean
namespace LayoutExamples.Toolbar
open Gamelib

def rules : List (Breakpoint FrameSpec) :=
  [{minWidth := 640, minHeight := 360, value := {horizontal := .trailing 240}},
   {value := {vertical := .leading 80}}]

def toolbar (width height : Nat) := Breakpoint.place rules ⟨0,0,width,height⟩
#guard toolbar 639 360 == some ⟨0,0,639,80⟩
#guard toolbar 640 359 == some ⟨0,0,640,80⟩
#guard toolbar 640 360 == some ⟨400,0,240,360⟩
#guard toolbar 640 79 == none

def sample (elapsed : Nat) : Option VisualState := do
  let before ← toolbar 639 360
  let after ← toolbar 640 360
  let start : VisualState := {frame := .ofRect before, opacity := 1/2}
  let finish : VisualState := {frame := .ofRect after}
  return start.transition finish 4 elapsed

def snapshot (elapsed : Nat) := (sample elapsed).map fun v => (v.frame,v.opacity)
#guard snapshot 2 == some (⟨200,0,1279/2,220⟩,3/4)
#guard snapshot 5 == some (⟨400,0,640,360⟩,1)
end LayoutExamples.Toolbar
```

{name Gamelib.Breakpoint.select?}`Breakpoint.select?` picks the first rule whose two minima fit. Put the fallback last. {name Gamelib.Breakpoint.place}`Breakpoint.place` returns `none` if the selected frame cannot fit. Pass the {ref "layout-place-widgets-inside-a-safe-area"}[inset rectangle] to account for protected edges.

{name Gamelib.VisualState.transition}`VisualState.transition` keeps fractional edges so you can start another transition from any sample. A duration of zero displays the target immediately.

# Check a map after a swipe and a resize
%%%
tag := "layout-screen-flow"
%%%

Open the map with a press, drag and release. Allow two to four ticks for the drag and up to one more for release. The map needs 270 pixels of width, even after it opens.

Import `Gamelib.Interaction.ScreenFlow`.

```lean
namespace LayoutExamples.Map
open Gamelib

def swipe : CompoundGesture String :=
  ⟨"down",[(⟨2,4,by decide⟩,"drag"),(⟨0,1,by decide⟩,"up")]⟩
def view (width : Nat) : Rect := ⟨0,0,width,200⟩
def menu : ScreenFlow String String String where
  initial := "home"
  viewport := view 300
  routes s _ := if s == "home" then [(swipe,"map")] else []
  check s r := if s == "map" then ScreenFlow.missingFrame?
    [("legend",[{minWidth := 270,value := {}}])] r else none

def showMap : ScreenFlow.Input String := .gesture [⟨0,"down"⟩,⟨2,"drag"⟩,⟨2,"up"⟩]
#guard menu.firstIssue? [showMap,.resize (view 270)] == none
#guard menu.firstIssue? [showMap,.resize (view 269)] ==
  some (.after 1 (.resize (view 269)) ("map",view 269) "legend")
#guard !swipe.accepts [⟨0,"down"⟩,⟨2,"drag"⟩,⟨1,"up"⟩]
end LayoutExamples.Map
```

Supply one complete gesture at a time. {name Gamelib.CompoundGesture.accepts}`CompoundGesture.accepts` allows the release on the drag tick but rejects a backward timestamp. {name Gamelib.ScreenFlow.firstIssue?}`ScreenFlow.firstIssue?` checks the initial screen and each accepted input. The resize at index 1 leaves too little space for the legend.

# Measure click tolerance at a fixed point
%%%
tag := "layout-pointer-aim"
%%%

A tutorial aims at the center of the Play button. A disabled badge covers its right
edge while an update downloads. Check how far the player can miss the indicated
point in either direction and still start the game.

Import `Gamelib.Interaction.Pointer.Aim`.

```lean
namespace LayoutExamples.PointerAim
open Gamelib

def menu : RegionPanel String Bool Unit String :=
  ⟨⟨0,0,41,41⟩,[
    {id := "play",frame := ⟨0,0,41,41⟩,fallback := fun _ => some "start"},
    {id := "badge",frame := ⟨34,0,7,41⟩,visible := id,enabled := fun _ => false}]⟩

def aim := (20,20)

#guard menu.aimRadius? false "play" () "start" aim == some 20
#guard menu.aimRadius? true "play" () "start" aim == some 13
#guard menu.aimIssue true "play" () "start" aim 14 ==
  some (.area (.pixel (34,6) (.blocked "badge")))
#guard menu.aimRadius? true "play" () "start" (33,20) == some 0
#guard menu.aimRadius? true "play" () "start" (34,20) == none
end LayoutExamples.PointerAim
```

With the badge visible, each coordinate can vary by up to 13 pixels, including
diagonal misses. At 14 pixels, the first blocked point in row order is `(34,6)`.
At `(33,20)` the exact click works. At `(34,20)` even that click fails.

{name Gamelib.RegionPanel.aimRadius?_spec}`RegionPanel.aimRadius?_spec` relates the maximum radius to all clicks in
the square. The check ends at action dispatch. It does not run the game step.

# Check proposed notice slots
%%%
tag := "layout-check-proposed-slots"
%%%

A notice can fit on screen even when the designer excluded its slot. Here slot 1 fits but is absent from the options. Slot 3 is listed but extends past the right edge.

Import `Gamelib.Interaction.Layout.Timed.Validation`.

```lean
namespace LayoutExamples.ProposedSlots
open Gamelib

def notice : Booking Unit String := ⟨(),"Ready",Window.mk 1 4⟩

def hud : TimedLayout Unit String Nat where
  safe := ⟨0,0,300,40⟩
  options _ := [2,3,0]
  frame _ slot := ⟨100 * slot,0,100,40⟩

#guard hud.fits (notice,1)
#guard !hud.fits (notice,3)
#guard (hud.choices notice).map Prod.snd == [2,0]
#guard hud.issues [notice,notice] [1,3] == [.unavailable 0,.rejected 1]
#guard hud.check [notice,notice] [2,0]

end LayoutExamples.ProposedSlots
```

Use `fits` to check a single frame and `clear` to check whether two notices share any active pixel. For those checks alone, import `Gamelib.Interaction.Layout.Timed.Geometry` or `Gamelib.Interaction.Layout.Moving.Geometry`.

Both layout types expose `choices` and `mem_choices`. The list keeps the designer's order and repeated options. Each entry must be listed and safe for the entire booking. To check a proposed set of paths, import `Gamelib.Interaction.Layout.Moving.Validation`. The validation modules include geometry and leave out assignment search.

# Place timed notices without overlap
%%%
tag := "layout-place-timed-notices-without-overlap"
%%%

A 300-pixel HUD has two top slots, each 160 pixels wide. They share 20 pixels. A second notice can move to a lower row while the first is visible. At tick 5 a third notice can reuse the first notice's rectangle.

Import `Gamelib.Interaction.Layout.Timed`.

```lean
namespace LayoutExamples.PlaceTimedNoticesWithoutOverlap
open Gamelib

inductive Slot where
  | left | right | lower
  deriving DecidableEq

def notices : List (Booking Unit String) :=
  [⟨(),"Ready",Window.mk 1 5⟩,⟨(),"Joined",Window.mk 3 7⟩,⟨(),"Go",Window.mk 5 8⟩]

def hud : TimedLayout Unit String Slot where
  safe := ⟨0,0,300,80⟩
  options b := if b.task == "Joined" then [.right,.lower] else [.left]
  frame _ slot := match slot with
    | .left => ⟨0,0,160,40⟩
    | .right => ⟨140,0,160,40⟩
    | .lower => ⟨140,40,160,40⟩

#guard hud.collision? (notices[0],.left) (notices[1],.right) == some (3,140,0)
#guard !hud.check notices [.left,.right,.left]
#guard hud.firstIssue? notices [.left,.right,.left] == some (.incompatible 0 1)
#guard hud.firstIssue? notices [.left,.lower,.left] == none
#guard hud.issues [notices[0],notices[2],notices[1]] [.left,.left,.right] ==
  [.incompatible 0 2,.incompatible 1 2]
#guard hud.issues notices [.left,.right,.left] == [.incompatible 0 1,.incompatible 1 2]
#guard hud.issues notices [.left,.left,.left] == [.unavailable 1]
#guard (hud.place [notices[0],notices[2]]).map (·.map Prod.snd) == some [.left,.left]
#guard (hud.place notices).map (·.map Prod.snd) == some [.left,.lower,.left]

def topOnly := {hud with safe := ⟨0,0,300,40⟩}
def conflictingTasks :=
  match topOnly.placeOrConflict notices with
  | .ok _ => []
  | .error core => core.map Booking.task

#guard conflictingTasks.length == 2
end LayoutExamples.PlaceTimedNoticesWithoutOverlap
```

Use `options` for each booking's permitted slots and `frame` for its actual dimensions at each slot. All owners share one screen. Each frame stays fixed during its booking and must have positive area inside `safe`. Rectangles may touch at an edge. A notice may start at another's exclusive stop.

`collision?` checks only the given windows and rectangles. It returns the first shared tick and the top-left shared pixel, as proved by `collision?_spec`. Use `check` to verify the slot count, eligibility, safe area and pairwise separation. `check_iff` relates the result to `TimedLayout.Valid`.

Use `issues` to locate failures in a proposed plan. Positions start at zero and distinguish repeated bookings. A count mismatch gives the expected and actual counts. With matching counts, you get every unavailable or unsafe choice in input order. Once all choices pass, you get all colliding pairs in order of their first index, then their second. Here “Joined” overlaps both neighbors, while “Ready” ends just as “Go” starts.

`issues_eq_nil_iff` proves that an empty list means the plan passes `check` and vice versa. Both layout types use `Assignment.choiceIssues`. See `Assignment.mem_choiceIssues` for the exact conditions for each error.

Use `firstIssue?` to stop at the first failure. It returns the same result as taking the head of `issues`, as proved by `firstIssue?_eq`. Use `check` when you only need a yes or no.

For both fixed and moving notices, compiled `check`, `issues` and `firstIssue?` check whether start ticks are in nondecreasing order. If so, each notice only needs comparisons with later notices that start before it ends. Windows that touch at one endpoint share no active tick. With N notices and K overlapping pairs, the scan takes O(N + K) work excluding the cost of the layout rules. The full list can contain K collisions.

If a start tick goes backwards, the scan keeps the original indices and can visit all N(N − 1)/2 pairs. The same worst case applies when every window overlaps. The scan uses O(N) working space in addition to its output.

`place` returns booking and slot pairs in input order. `place_valid` proves validity and `place_check` proves that the selected slots pass the checker. By `place_none_iff`, failure rules out all combinations of the supplied options. Use `placeOrConflict` when you need a plan on success and a diagnosis on failure. It runs the initial search once. If that fails, it searches sublists to isolate the conflict. `placeOrConflict_spec` proves that the plan matches `place` and the failing sublist matches `conflict` in their respective cases. Every proper sublist of the conflict fits by `conflict_minimal`. Other conflicts may contain fewer bookings.

For fixed and moving notices, compiled `place`, `placeOrConflict` and `conflict` try each booking’s first safe option together. If those choices fit, `Assignment.solve_of_heads` proves that the ordinary solver would pick the same plan. “Ready” and “Go” can both take the left slot because their windows only touch. Adding “Joined” forces the search to try its lower slot.

With start ticks in order, testing the initial plan takes O(N + K) work after preparing the choices, excluding the cost of each pair check. If the first choices collide, the solver backtracks over the prepared options. Searching for a complete placement can still take exponential time in the number of notices.

# Choose paths for moving notices
%%%
tag := "layout-choose-paths-for-moving-notices"
%%%

Two markers trade places over four ticks. They start and finish apart but meet at pixel `(2,0)` on tick 2. Give the second marker a choice of rows so it can pass below the first.

Import `Gamelib.Interaction.Layout.Moving`.

```lean
namespace LayoutExamples.ChoosePathsForMovingNotices
open Gamelib

def crossing (reverse lower : Bool) : PixelPath where
  first := ⟨0,(if reverse then 4 else 0,lower.toNat)⟩
  rest := [⟨4,(if reverse then 0 else 4,lower.toNat)⟩]

def hud : MovingLayout Unit Nat Bool where
  safe := ⟨0,0,5,2⟩
  options b := if b.task == 0 then [false] else [false,true]
  path b lower := crossing (b.task != 0) lower
  frame _ _ p := ⟨p.1,p.2,1,1⟩

def a : Booking Unit Nat := ⟨(),0,Window.mk 0 5⟩
def b : Booking Unit Nat := ⟨(),1,Window.mk 0 5⟩
def hits := hud.collisionRuns (a,false) (b,false)

#guard hud.collision? (a,false) (b,false) == some (2,2,0)
#guard hits.map (fun w => (w.start,w.stop)) == [(2,3)]
#guard !hud.check [a,b] [false,false]
#guard hud.firstIssue? [a,b] [false,false] == some (.incompatible 0 1)
#guard hud.issues [a,b] [false,false] == [.incompatible 0 1]
#guard (hud.placeOrConflict [a,b]).toOption.map (·.map Prod.snd) == some [false,true]

def singleRow := {hud with safe := ⟨0,0,5,1⟩}
#guard singleRow.firstUnsafe? (b,true) == some 0
#guard singleRow.issues [a,b] [false,true] == [.rejected 1]
#guard Window.totalTicks (singleRow.unsafeRuns (b,true)) == 5
#guard (singleRow.place [a,b]).isNone
end LayoutExamples.ChoosePathsForMovingNotices
```

Supply a {ref "text-turn-and-pause-along-a-pixel-path"}[pixel path] for each candidate and convert its current anchor to a rectangle with `frame`. Key times are absolute. A booking limits when the notice appears without restarting the path. All owners share one screen.

`collisionRuns_spec` characterizes the intervals when both bookings are active and share a pixel. `unsafeRuns_spec` covers active ticks when a rectangle leaves the safe area or has zero area. Both lists have gaps between consecutive intervals, so `Window.totalTicks` counts each affected tick once.

`collision?` returns the earliest collision tick and the top-left pixel of the intersection at that tick. In this example, the two notices meet at pixel `(2,0)` on tick 2. `firstUnsafe?` returns the first active tick when a frame fails the safe-area check. Each query returns `none` if the problem never occurs. See `collision?_spec` and `firstUnsafe?_spec`.

Use `check` for a proposed path list or `place` to find a complete assignment. Use `firstIssue?` for the first failure in booking order or `issues` for the full list at that stage. Pair order follows booking indices, so the first reported pair may collide later than another pair. Call `firstUnsafe?` for a rejected path or `collision?` for an incompatible pair. See `check_iff`, `place_valid`, `place_check` and `place_none_iff` for the guarantees. Use `placeOrConflict` to return the same plan or a failing sublist whose proper sublists all fit.

The layout module imports `Gamelib.Space.PixelPath` and `Gamelib.Time.Settings`. Checks use integer ticks and pixel changes. They skip holds and cannot detect a crossing between ticks. For unrounded rectangles with linearly moving edges, use {ref "modeling-compare-transitions-on-different-clocks"}[`Tween.overlapAt`] to check between ticks. Cost grows with the number of position changes, and searching all path combinations can take exponential time.

# Stack notices or menu buttons
%%%
tag := "layout-stack-notices-or-menu-buttons"
%%%

Three notices need 32, 48 and 32 pixels of height. With 12 pixels between notices, the stack needs 136 pixels. The available strip has only 127. Keep the heights and reduce the gap to seven pixels.

Import `Gamelib.Interaction.Layout.Stack`.

```lean
namespace LayoutExamples.StackNoticesOrMenuButtons
open Gamelib

def strip : Rect := ⟨24,16,320,127⟩
def heights := [32,48,32]
def notices : StackLayout := { gap := 12 }

#guard notices.required heights == 136
#guard notices.place strip heights == none
#guard notices.fitGap strip heights == some 7

def frames := do
  let gap ← notices.fitGap strip heights
  ({notices with gap}).place strip heights

#guard frames == some [⟨24,16,320,32⟩,⟨24,55,320,48⟩,⟨24,110,320,32⟩]
end LayoutExamples.StackNoticesOrMenuButtons
```

Rows fill the parent width from the top down. Set `axis := .horizontal` to supply widths and fill the height from left to right. Pass a rectangle from `Rect.inset` or `FrameSpec.place` to reserve margins. Use each output rectangle as the parent for a smaller control.

`StackLayout.place` leaves any spare pixels after the last item. It accepts an empty list even on an empty screen. A zero size fails the entire request. For fewer than two items, `fitGap` keeps the requested gap if the items fit. It returns `none` if even a zero gap fails.

`place_valid` proves containment, order, sizes and minimum spacing. `disjoint` rules out overlaps even at zero spacing. By `place_iff`, failure rules out every layout with the same order, sizes along the chosen axis and minimum gap. `fitGap_iff` characterizes all feasible integer gaps up to the requested limit.

# Page through a list and keep the preferred slot
%%%
tag := "layout-page-through-a-list-and-keep-the-preferred-slot"
%%%

A menu reserves 248 pixels for a list. Seven rows of 32 pixels fit with six gaps of four pixels. With 16 items the last page has only two rows. Keep the preferred slot in menu state so returning to a full page restores the original position.

Import `Gamelib.Interaction.Pagination`.

```lean
namespace LayoutExamples.PageThroughAListAndKeepThePreferredSlot
open Gamelib

def stack : StackLayout := { gap := 4 }
def area : Rect := ⟨13,9,200,248⟩
def items := List.range 16
def pages : Pager := { size := 7, wrap := true }

#guard stack.pager area 32 true == some pages
#guard pages.count items.length == 3
#guard pages.rows items 2 == [14,15]
#guard pages.select items.length 2 5 == some 15
#guard pages.next items.length 2 == some 0
#guard pages.select items.length 0 5 == some 5

def resized := stack.pager {area with height := 247} 32
#guard resized.map (fun p => p.address 15) == some (2,3)
end LayoutExamples.PageThroughAListAndKeepThePreferredSlot
```

All indices start at zero. `select` returns the absolute item index. After a resize, pass that index to the new pager's `address` to keep the same item in an unchanged list. After filtering or sorting, look up the item's stable ID first.

`StackLayout.capacity_iff` characterizes every row count that fits. Use `.horizontal` for columns. `pager` returns `none` for zero-sized items or when even one item cannot fit. Set `wrap := true` to cycle at either end. Otherwise `next` and `previous` stay on the boundary page. Both reject invalid page indices, including every page of an empty list.

`Pager.rows_partition` proves that concatenating the pages recovers the input list in order, including duplicates. `rows` returns an empty list for a missing page. It traverses the list up to the requested page. For a large indexed collection, use `count`, `address` and `select` with its length and indices.

# Restore selection after sorting or filtering
%%%
tag := "layout-restore-selection-after-sorting-or-filtering"
%%%

Save the selected item ID before rebuilding the menu. Here two entries have the same label, but the player selected item 10. Reversing the list moves that item to the second slot on the second page. Filtering it out leaves no selection.

Import `Gamelib.Interaction.Pagination`.

```lean
namespace LayoutExamples.RestoreSelectionAfterSortingOrFiltering
open Gamelib

def pages : Pager := { size := 2 }
def items := [(10,"Lamp"),(20,"Lamp"),(30,"Map"),(40,"Key")]

#guard pages.locate Prod.fst 10 items.reverse == Pager.Location.unique (1,1)
#guard pages.locate Prod.fst 10 (items.drop 1) == Pager.Location.missing
#guard pages.locate Prod.snd "Lamp" items == Pager.Location.ambiguous (0,0) (0,1)

def restore (xs : List (Nat × String)) (saved : Nat) : Option (Nat × String) :=
  match pages.locate Prod.fst saved xs with
  | .unique (page,slot) => (pages.rows xs page)[slot]?
  | .missing | .ambiguous .. => none

#guard restore items.reverse 10 == some (10,"Lamp")
end LayoutExamples.RestoreSelectionAfterSortingOrFiltering
```

Use the new pager if the page size changed. `locate` scans the list once and stops at the second match. `locate_spec` identifies the first two matching positions when an ID repeats. Repeated IDs for unrelated items do not affect the result. `locate_unique_iff` proves that the reported page and slot are the only ones whose row has the saved ID.

The example clears selection on either failure. If a menu needs a fallback, handle `missing` separately from `ambiguous`. To search only focusable controls, pass `panel.focusOrder state` as the list and `id` as the key function.

# Scroll to a focused control
%%%
tag := "layout-scroll-to-a-focused-control"
%%%

Keep the full list in a content panel. After a focus move, pass the new widget ID to `revealFocus`. The example moves down 30 pixels to show the last row inside a 60-pixel window. The first row still has ten visible pixels.

Import `Gamelib.Interaction.Scroll`.

```lean
namespace LayoutExamples.ScrollToAFocusedControl
open Gamelib

def listPanel : Panel String Unit Unit Point2 where
  viewport := ⟨0,0,120,90⟩
  widgets := [
    {id := "first", frame := ⟨0,0,120,40⟩, handle := fun _ p => some p},
    {id := "last", frame := ⟨0,50,120,40⟩, handle := fun _ p => some p}]

def screen : Rect := ⟨24,16,120,60⟩
#guard listPanel.revealFocus screen () "last" (0,0) == some (0,30)

def visibleList := listPanel.scrolled screen (0,30)
#guard visibleList.valid
#guard visibleList.hit () (24,36) == some "last"
#guard visibleList.widgets.map Widget.frame == [⟨24,16,120,10⟩,⟨24,36,120,40⟩]
#guard visibleList.binding.resolve () ⟨(),(),(24,36)⟩ == some (0,50)
#guard visibleList.binding.resolve () ⟨(),(),(24,26)⟩ == none
end LayoutExamples.ScrollToAFocusedControl
```

Use the original panel for keyboard navigation. The screen panel omits fully clipped widgets. Its handlers receive content coordinates. `Panel.scrolled_hit` and `Panel.scrolled_binding` prove that the hit ID and action agree with the corresponding content input, including when a disabled control blocks another. The blank space beyond a short document ignores input.

Offsets measure pixels from the content origin. `ScrollView.window` clamps them to the document. `ScrollView.reveal` moves each axis only as far as needed to show a rectangle in full. It returns `none` for empty targets, targets outside the content or targets larger than the screen. `Panel.revealFocus` also requires a matching visible, enabled widget. These checks cover geometry. Use `Panel.actionArea` to check whether another widget intercepts clicks.

# Keep a focused row clear of fixed overlays
%%%
tag := "layout-keep-a-focused-row-clear-of-fixed-overlays"
%%%

A list starts at screen position `(4,8)`. Its header and footer each cover 20 of the 100 visible rows of pixels. The focused button needs 20 pixels and its hint needs another 40. Together they fit at one offset.

Import `Gamelib.Interaction.ScrollClear`.

```lean
namespace LayoutExamples.KeepAFocusedRowClearOfFixedOverlays
open Gamelib

def screen : Rect := ⟨4,8,100,100⟩
def menu : Panel String Unit Unit Unit where
  viewport := ⟨10,20,100,500⟩
  widgets := [{id := "apply",frame := ⟨10,120,100,20⟩,handle := fun _ _ => some ()}]

def bars : List Rect := [⟨4,8,100,20⟩,⟨4,88,100,20⟩]
def hint : Rect := ⟨10,140,100,40⟩

#guard menu.focusFrame () "apply" == some ⟨10,120,100,20⟩
#guard menu.revealFocus screen () "apply" (0,0) == some (0,20)
#guard menu.revealFocusClear screen () "apply" [] bars (0,0) == some (0,40)
#guard menu.revealFocusClear screen () "apply" [hint] bars (0,0) == some (0,80)
#guard menu.revealFocusClear screen () "apply" [{hint with height := 41}] bars (0,0) == none
end LayoutExamples.KeepAFocusedRowClearOfFixedOverlays
```

Pass companion rectangles in content coordinates and active overlays in screen coordinates. A shared edge is allowed. Use `ScrollView.revealClear` directly for targets without widget IDs. The search considers fixed overlays at the final offset. It does not model moving overlays or the path of a scroll animation.

`ScrollView.revealClear_spec` proves that a result minimizes the sum of horizontal and vertical travel. Several offsets can tie. If the search returns `none`, no legal offset shows all the targets clear of the supplied overlays. `Panel.revealFocusClear` also returns `none` when the ID is missing from `Panel.focusOrder`. Check `Panel.focusFrame` first to distinguish that case.

# Find the shortest focus replay that leaves a control obscured
%%%
tag := "layout-find-the-shortest-focus-replay-that-leaves-a-control-obscured"
%%%

The last button ends at the bottom of the document. A fixed footer covers its last ten pixels. Scrolling farther would expose blank space beyond the document, so the controller can focus the button but the player cannot see all of it.

Import `Gamelib.Interaction.Focus.Basic`, `Gamelib.Interaction.FocusScroll`.

```lean
namespace LayoutExamples.FindTheShortestFocusReplayThatLeavesAControlObscured
open Gamelib

def menu : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,80,120⟩
  widgets := [0,1,2].map fun i =>
    {id := i,frame := ⟨0,i*50,80,20⟩,handle := fun _ _ => none}

def game : Gamelib.System Unit Unit Unit := ⟨(),fun _ _ => none⟩
def plan : FocusPlan Nat Unit String Unit where
  moves := fun _ => [⟨0,"down",1⟩,⟨1,"down",2⟩]
  activate := fun _ _ _ => none

def layout : FocusScroll Unit Nat where
  screen := fun _ => ⟨4,8,80,60⟩
  overlays := fun _ _ => [⟨4,58,80,10⟩]

private def checkResult1 : Bool :=
  match menu.controller game plan 0 with
    | .error _ => false
    | .ok ui =>
      let path := ["down","down"]
      layout.findIssue menu ui ["down"] 2 == RouteResult.found path &&
      layout.findIssueReport menu ui ["down"] 2 == RouteReport.found path ((),2) ScrollIssue.obscured &&
      layout.diagnose menu ui path == some (((),2),ScrollIssue.obscured)
#guard checkResult1
end LayoutExamples.FindTheShortestFocusReplayThatLeavesAControlObscured
```

Use `findIssueReport` to get the shortest path, final state and cause in one search. Use `resolve` with the current offset after each accepted input. Supply the screen for the new state, any companion frames in content coordinates and the active overlays in screen coordinates. The result distinguishes three failures.

:::table +header
*
  * Issue
  * Meaning
*
  * `unavailable`
  * No visible, enabled widget matches the focused ID.
*
  * `noRoom`
  * No legal offset shows the whole group even with the overlays removed.
*
  * `obscured`
  * The group fits, but every placement intersects an overlay.
:::

`findIssue` checks the initial focus and successful replays over the supplied keys. It can search just the game state and focused ID because `resolve_iff` proves that the starting offset affects the chosen position but never the existence of a solution. This assumes immediate scrolling with no speed limit.

`findIssue_sound` guarantees a shortest failing replay for `found`. A result of `unreachable` excludes all failing replays over those keys. A `cutoff` excludes failures only through the supplied depth. An `invalidCertificate` gives no guarantee. Use `diagnose` on a returned path to inspect the final state, ID and cause. It returns `none` for rejected inputs and for a displayable endpoint.

# Set a scroll speed for a focus deadline
%%%
tag := "layout-set-a-scroll-speed-for-a-focus-deadline"
%%%

A button ends at content row 120. A footer covers the bottom 10 pixels of a 60-pixel window. From the top of the document the menu must scroll 70 pixels. At 16 pixels per tick the player waits five ticks. A four-tick deadline requires at least 18 pixels per tick.

Import `Gamelib.Interaction.ScrollMotion`.

```lean
namespace LayoutExamples.SetAScrollSpeedForAFocusDeadline
open Gamelib

def menu : Panel String Unit Unit Unit where
  viewport := ⟨0,0,80,160⟩
  widgets := [{id := "apply",frame := ⟨0,100,80,20⟩,handle := fun _ _ => none}]

def layout : FocusScroll Unit String where
  screen := fun _ => ⟨4,8,80,60⟩
  overlays := fun _ _ => [⟨4,58,80,10⟩]

#guard layout.arrival menu ((),"apply") (0,0) 16 == some 5
#guard layout.minimumSpeed menu ((),"apply") (0,0) 4 == some 18
private def checkResult1 : Bool :=
  match layout.motion menu ((),"apply") (0,0) with
    | .error _ => false
    | .ok trip => trip.atTick 16 4 == (0,64) && trip.atTick 16 5 == (0,70)
#guard checkResult1
end LayoutExamples.SetAScrollSpeedForAFocusDeadline
```

Use `motion` after a focus change. It clamps the current offset to the new screen limits before measuring the trip. `atTick` spends the shared pixel budget on horizontal movement first, then vertical movement. It stops at the destination. An already visible group takes zero ticks even at zero speed. A positive distance with zero speed or a zero deadline has no finite solution. If the group cannot fit at any offset, `motion` returns a `ScrollIssue` and both timing queries return `none`.

`arrival_iff` and `minimumSpeed_iff` cover every integer path that stays in bounds and respects the combined per-tick limit. `motion_path` proves that the sampled trip meets those bounds and displays the group as soon as the budget permits. The screen, targets and overlays stay fixed during the trip. Targets may be obscured before arrival. For another input during motion, pass the sampled offset to the next call.

# Replay interrupted scrolling
%%%
tag := "layout-replay-interrupted-scrolling"
%%%

A player moves toward the bottom button for two ticks, then returns to the top. At ten pixels per tick, the list has moved 20 pixels when the second input arrives. The top button needs two ticks to reappear. A one-tick deadline fails.

Import `Gamelib.Interaction.ScrollReplay`.

```lean
namespace LayoutExamples.ReplayInterruptedScrolling
open Gamelib

def menu : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,80,120⟩
  widgets := [0,1].map fun i =>
    {id := i,frame := ⟨0,i*100,80,20⟩,handle := fun _ _ => none}

def layout : FocusScroll Unit Nat where
  screen := fun _ => ⟨0,0,80,60⟩

def ui : Gamelib.System (Unit × Nat) Nat Nat where
  initial := ((),0)
  step _ k := if k ≤ 1 then some ⟨((),k),[k]⟩ else none

def down : ScrollInput Nat := { key := 1, ticks := 2, required := false }
def back : ScrollInput Nat := { key := 0, ticks := 1 }
def run := layout.playback menu 10 ui (0,0)

#guard (run.replay [down,back]).any fun out =>
  out.state.offset == (0,10) && out.signals == [1,0]
#guard layout.firstFault menu 10 ui (0,0) [down,back] == some (1,ScrollFault.late (some 2))
#guard layout.firstFault menu 10 ui (0,0) [down,{back with ticks := 2}] == none
#guard layout.findMiss menu 10 ui (0,0) [down,back] 2 == RouteResult.found [down,back]
end LayoutExamples.ReplayInterruptedScrolling
```

Pass a focus controller to `playback`. Each `ScrollInput` applies a key and then allows the view to move for `ticks`. Set `required := false` to pass over an item. If no offset can display it, the view keeps its position within the new screen limits. The initial frame clamps the supplied offset without checking a deadline. Use `motion` to check the initial focus separately.

`playback_projection` proves that dropping timing and scroll state preserves controller acceptance, final focus and emitted signals. A missed deadline leaves the controller running. Each frame records only its own fault. Use `firstFault` for the earliest zero-based input index, even if later keys restore visibility.

:::table +header
*
  * Fault
  * Meaning
*
  * `rejected`
  * The controller rejected the key. Replay stops.
*
  * `geometry reason`
  * No destination works. Inspect the `ScrollIssue` for the cause.
*
  * `late (some n)`
  * The item needs a total of `n` ticks from this input's starting offset.
*
  * `late none`
  * The view needs to move and the speed is zero.
:::

`findMiss` searches accepted sequences over the supplied input choices. It returns a shortest failing sequence by number of inputs. The search tracks offsets because earlier interruptions affect later deadlines. A cutoff excludes misses only through the input limit. The estimate for each step assumes the sampled starting position and the current layout. A different earlier route may change the time needed.

# Fit one scroll speed to several recordings
%%%
tag := "layout-fit-one-scroll-speed-to-several-recordings"
%%%

A menu can scroll 60 pixels. One recording requires the bottom button within six ticks. Another lets the player move toward the bottom for two ticks before requiring the top button again within one tick.

At zero speed the second recording passes because the list never moves. At ten pixels per tick the player travels 20 pixels down and can recover only ten. At 60 pixels per tick the list can return from the bottom in one tick. The lowest common speed is 60, even though the individual minima are ten and zero.

Import `Gamelib.Interaction.ScrollTuning`.

```lean
namespace LayoutExamples.FitOneScrollSpeedToSeveralRecordings
open Gamelib

def menu : Panel Nat Unit Unit Unit where
  viewport := ⟨0,0,80,120⟩
  widgets := [0,1].map fun i =>
    {id := i,frame := ⟨0,i*100,80,20⟩,handle := fun _ _ => none}

def layout : FocusScroll Unit Nat where
  screen := fun _ => ⟨0,0,80,60⟩

def ui : Gamelib.System (Unit × Nat) Nat Nat where
  initial := ((),0)
  step _ k := if k ≤ 1 then some ⟨((),k),[k]⟩ else none

def bottom : List (ScrollInput Nat) := [⟨1,6,true⟩]
def back : List (ScrollInput Nat) := [⟨1,2,false⟩,⟨0,1,true⟩]
def tune := layout.fitSpeed menu ui (0,0)

#guard tune [bottom] == some 10
#guard tune [back] == some 0
#guard tune [bottom,back] == some 60
#guard tune [bottom,[⟨1,2,false⟩,⟨0,0,true⟩]] == none
end LayoutExamples.FitOneScrollSpeedToSeveralRecordings
```

Each recording starts from the same controller state and offset. `fitSpeed_spec` proves that the returned speed is the least nonnegative integer for which `firstFault` reports no issue on any recording. A rejected key rules out the entire set. An empty set accepts zero. Use `firstFault` on individual recordings to diagnose a candidate.

When an optional move stops short, the search uses both ends of that trip to bound the speed needed at later deadlines. It adds the time allowed by each intervening input and clamps both reference points after each resize. It skips ahead as soon as a deadline rules out a range of speeds.

In the example, increasing the speed by one pixel per tick moves the list two pixels farther down but buys just one pixel of return travel until the list reaches the bottom. The search can skip the failing speeds between ten and 60.

The search can still examine consecutive speeds if neither endpoint rules out a range. The sum of the content width and height bounds the search. At that speed every move with a positive tick allowance can reach its destination. Zero-tick inputs never move.

# Check a spotlight and a camera lens
%%%
tag := "layout-scene-lighting"
%%%

Place a lamp at the camera origin facing positive Z. At five units, half the peak intensity reaches a sign. A closed panel between the light and the sign blocks the direct contribution.

Import `Gamelib.Presentation.SceneLighting`.

```lean
namespace LayoutExamples.Preview
open Gamelib

def lamp : Spotlight :=
  {position := ⟨0,0,0⟩,axis := {axis := ⟨0,0,1⟩},cutoff := 3/5,intensity := 4,radius := 5}
def panel : Box3 := ⟨⟨-1,-1,3⟩,⟨1,1,3⟩⟩
def sign : Vector3 := ⟨0,0,5⟩
def lens : RenderLens :=
  {focal := 2,aperture := 1,focus := 5,near := 2,far := 12,exposure := 1/2}

#guard lamp.sample [] sign == 2
#guard lamp.sample [panel] sign == 0
#guard lens.expose (Spotlight.illumination [lamp] (1/8) [panel] sign) == 1/16
#guard lens.project? sign == some (0,0)
#guard lens.project? ⟨0,0,1⟩ == none
#guard lens.blur? 5 == some 0
#guard lens.blur? 10 == some (1/3)
end LayoutExamples.Preview
```

{name Gamelib.Spotlight.sample}`Spotlight.sample` measures direct light before material shading. Under shadow only the ambient term remains. {name Gamelib.RenderLens.project?}`RenderLens.project?` clips depth and returns coordinates on a virtual image plane. {name Gamelib.RenderLens.blur?}`RenderLens.blur?` gives the diameter of the blur circle in the lens length unit.

# Move smoke between rooms and steer sparks
%%%
tag := "layout-smoke"
%%%

Two sparks each emit one unit of smoke. A vent moves half the smoke into the next room. In the source room one unit remains, so each spark picks up half the wind velocity before the particles attract one another.

Import `Gamelib.Presentation.Smoke`.

```lean
namespace LayoutExamples.Vent
open Gamelib Smoke

def sparks : List (Particle.Body Nat) :=
  [⟨0,{},2⟩,⟨1,{origin := ⟨2,0,0⟩},2⟩]
def vent : Link Nat := ⟨0,1,{advection := 1/2,diffusion := 0}⟩
def cells := step ∅ [vent] (fun _ => 0) (fun _ => ⟨4,0,0⟩)
  (fun _ => {value := 1}) sparks (1/2) ([] : List (Nat × Box3)) (fun _ _ => [])

#guard cells.1[1]? == some {value := 1}
#guard cells.2.map (·.motion.velocity.x) == [3,1]
#guard cells.2.map (·.motion.origin.x) == [3,3]
end LayoutExamples.Vent
```

{name Gamelib.Smoke.Flux.conserve}`Flux.conserve` proves that one transfer preserves the sum of the two masses. {name Gamelib.Smoke.transport}`Smoke.transport` runs links in list order. Smoke entering a room can leave through a later link in the same tick. For {name Gamelib.Smoke.step}`Smoke.step`, supply the wind field and a function that assigns each starting position to a cell. Here both particles start in cell 0.
