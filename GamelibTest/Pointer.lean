import Gamelib.Verification.Observation
import Gamelib.Interaction.PointerArea
import Gamelib.Interaction.Pointer

namespace GamelibTest.Pointer
open Gamelib

-- At first the overlay consumes both clicks. Only the last pixel opens the tray
-- after the overlay disappears.
private def panel : Panel Nat Nat Bool Nat := ⟨⟨10,20,4,2⟩,[
  { id := 0, frame := ⟨10,20,4,2⟩,
    handle := fun k pt => if k && pt == (13,21) then some 2 else some 0 },
  { id := 1, frame := ⟨10,20,4,2⟩, visible := (· == 0), handle := fun _ _ => some 1 }]⟩

private def game : Gamelib.System Nat Nat Nat := ⟨0,fun s a =>
  if a == s + 1 then some ⟨a,[a]⟩ else none⟩

private def required (s : Nat) : List (ActionProbe Nat Bool Nat Nat Nat) :=
  if s == 2 then [⟨0,true,2,(1,1),fun _ => true⟩] else []

#guard panel.pointerInputs [] == []
#guard (panel.pointerInputs [false,true,true]).map (fun i => (i.control,i.value)) ==
  [(false,(10,20)),(true,(13,21))]
#guard ({ panel with viewport := ⟨10,20,0,2⟩ }.pointerInputs [true]).isEmpty
#guard ({ panel with viewport := ⟨10,20,4,0⟩ }.pointerInputs [true]).isEmpty
#guard panel.findPointerIssue game [false] required 2 matches .unreachable
#guard panel.findPointerIssue game [true] required 1 matches .cutoff
#guard panel.findPointerIssue game [true] required 2 matches
  .found [⟨(),true,(10,20)⟩,⟨(),true,(13,21)⟩]
#guard panel.findPointerIssue game [] required 2 matches .unreachable
#guard panel.findPointerIssue game [] (fun _ => required 2) 0 matches .found []

-- Unbound and disabled overlays still block the widget underneath.
private def blocked : Panel Nat Bool Unit Nat := ⟨⟨0,0,2,1⟩,[
  { id := 0, frame := ⟨0,0,2,1⟩, handle := fun _ _ => some 0 },
  { id := 1, frame := ⟨0,0,1,1⟩, enabled := id, handle := fun _ _ => none }]⟩

#guard (blocked.pointerInputs [()]).map Input.value == [(0,0),(1,0)]
#guard [false,true].all fun s =>
  (blocked.pointerInputs [()]).map (blocked.binding.resolve s) == [none,some 0]

-- A click can miss, stop at a disabled widget or hit a widget without a handler.
private def toggle : Gamelib.System Bool Nat Nat := ⟨false,fun s a => some ⟨!s,[a,1]⟩⟩
private def point (x : Nat) : Input Unit Unit Point2 := ⟨(),(),(x,0)⟩
#guard blocked.clickOutcome toggle Change.signals false (point 0) == .disabled 1
#guard blocked.clickOutcome toggle Change.signals true (point 0) == .unbound 1
#guard blocked.clickOutcome toggle Change.signals true (point 2) == .miss
#guard blocked.clickOutcome toggle Change.signals true (point 1) == .activate 0 0 [0,1]
#guard blocked.firstClickMismatch toggle Change.signals (fun _ =>
    [(point 1,.activate 0 0 [0,1]),(point 1,.activate 0 0 [1,0]),(point 0,.miss)]) false ==
  some ⟨point 1,.activate 0 0 [1,0],.activate 0 0 [0,1]⟩

-- The setup control cannot trigger the final action. The last pixel is a
-- separate probe, and the previous press's event must not enter its result.
private def lastPixel : Input Unit Bool Point2 := ⟨(),true,(13,21)⟩
private def wants (target : Nat) (s : Nat) :
    List (Input Unit Bool Point2 × Panel.ClickOutcome Nat Nat (Nat × List Nat)) :=
  if s == 1 then [(lastPixel,.activate target 2 (2,[2]))] else []
private def clicksAt (target limit : Nat) :=
  panel.diagnoseClickMismatch game (fun out => (out.state,out.signals))
    (wants target) (panel.pointerInputs [false]) limit

#guard clicksAt 0 1 == .unreachable
#guard clicksAt 1 0 == .cutoff
#guard clicksAt 1 1 == .found [⟨(),false,(10,20)⟩] 1
  ⟨lastPixel,.activate 1 2 (2,[2]),.activate 0 2 (2,[2])⟩
#guard panel.clickOutcome game Change.signals 2 lastPixel == .rejected 0 2
#guard panel.diagnoseClickMismatch game Change.signals
    (fun _ => [(lastPixel,.miss)]) [] 0 ==
  .found [] 0 ⟨lastPixel,.miss,.activate 1 1 [1]⟩

-- Compare shortest failures against every pointer input. Six bits select
-- lower-layer actions and six select the upper layer's bound positions.
private def compare (mask : Nat) :=
  let index := fun (pt : Point2) => pt.1 + 3*pt.2
  let view : Rect := ⟨0,0,3,2⟩
  let p : Panel Nat Nat Unit Nat := ⟨view,[
    { id := 0, frame := view, handle := fun _ pt =>
        if mask.testBit (index pt) then some 2 else some 0 },
    { id := 1, frame := view, visible := (· == 0), handle := fun _ pt =>
        if mask.testBit (6 + index pt) then some 1 else none }]⟩
  let tests := fun s => if s == 2 then
    [({widget := 0,control := (),expected := 0,size := (1,1)} : ActionProbe Nat Unit Nat Nat Nat)]
    else []
  let all := (List.range 6).map fun n => (⟨(),(),(n%3,n/3)⟩ : Input Unit Unit Point2)
  let small := p.pointerInputs [()]
  let required := fun s => [s+1]
  let bad := fun s =>
    let actions := all.filterMap (p.binding.resolve s)
    actions.any (fun a => (game.step s a).isNone) || !actions.contains (s+1)
  (p.diagnosePointerMismatch game required small 2).route ==
    p.findPointerMismatch game required small 2 &&
  p.findPointerMismatch game required small 2 ==
    (p.binding.controller game id).findRoute all 2 bad &&
    small.length ≤ 4 &&
    (all.all fun i => small.any fun j =>
      [0,1,2].all fun s => p.binding.resolve s i == p.binding.resolve s j) &&
    ([0,1,2].all fun s => [0,1,2,3].all fun a =>
      let attempt := game.step s a
      let expected := match all.find? (fun i => p.binding.resolve s i == some a), attempt with
        | none, some _ => some (Panel.PointerMismatch.unbound a)
        | some i, none => some (.rejected a i)
        | _, _ => none
      p.pointerMismatch small s a attempt == expected) &&
    p.findPointerIssue game [()] tests 2 == p.findActionIssue game tests all 2

example : (List.range 4096).all compare = true := by native_decide

private def layout : RegionPanel Nat Nat Bool Nat := ⟨panel.viewport,[
  {id := 0, frame := panel.viewport, fallback := fun _ => some 0,
    regions := [(⟨13,21,1,1⟩,fun k => if k then some 2 else some 0)]},
  {id := 1, frame := panel.viewport, visible := (· == 0), fallback := fun _ => some 1}]⟩

#guard layout.pointerInputs [false,true,true] == panel.pointerInputs [false,true,true]
#guard layout.findPointerIssue game [true] required 2 == panel.findPointerIssue game [true] required 2
#guard layout.findPointerIssue game [true] required 1 matches .cutoff
#guard layout.findPointerIssue game [false] required 2 matches .unreachable
#guard layout.pointerInputs [] == []
#guard ({layout with viewport := ⟨10,20,0,2⟩}.pointerInputs [true]).isEmpty
#guard ({layout with viewport := ⟨10,20,4,0⟩}.pointerInputs [true]).isEmpty

-- At state one, the final pixel accepts action two only with the second control.
private def audit (keys : List Bool) :=
  layout.panel.pointerMismatch (E := Nat) (layout.pointerInputs keys)

#guard layout.panel.pointerFor (layout.pointerInputs [false,true]) 1 2 ==
  some ⟨(),true,(13,21)⟩
#guard game.findInputIssue (audit [false]) [1,2] 1 == .cutoff
#guard game.findInputIssue (audit [false]) [1,2] 2 == .found [1,2]
#guard game.firstInputIssue (audit [false]) 0 [1,2] == some (.unbound 2)
#guard game.firstInputIssue (audit []) 0 [1] == some (.unbound 1)
#guard game.firstInputIssue (audit [true]) 0 [1,0] ==
  some (.rejected 0 ⟨(),true,(10,20)⟩)
#guard game.firstInputIssue (audit [true]) 0 [1,2] == none
#guard game.firstInputIssue (audit [true]) 0 [2] == none
#guard blocked.pointerFor (blocked.pointerInputs [()]) false 0 == some ⟨(),(),(1,0)⟩

-- Rejected bindings take priority over the missing action, even when unlisted.
private def sample := layout.pointerInputs [false]
#guard layout.panel.findPointerMismatch game (fun _ => [1,2]) sample 0 == .cutoff
#guard layout.panel.findPointerMismatch game (fun _ => [1,2]) sample 1 ==
  .found [⟨(),false,(10,20)⟩]
#guard layout.panel.firstPointerMismatch game (fun _ => [2]) sample 1 ==
  some (.rejected 0 ⟨(),false,(10,20)⟩)
#guard layout.panel.findPointerMismatch game (fun _ => []) sample 1 ==
  .found [⟨(),false,(10,20)⟩]
#guard layout.panel.findPointerMismatch game (fun _ => [1]) [] 0 == .found []
#guard layout.panel.findPointerMismatch game (fun _ => []) [] 3 == .unreachable
#guard layout.panel.firstPointerMismatch game (fun _ => [0,2,2]) [] 1 == some (.unbound 2)

#guard layout.panel.diagnosePointerMismatch game (fun _ => [1,2]) sample 1 ==
  .found [⟨(),false,(10,20)⟩] 1 (.rejected 0 ⟨(),false,(10,20)⟩)
#guard layout.panel.diagnosePointerMismatch game (fun _ => [1]) [] 0 ==
  .found [] 0 (.unbound 1)
#guard layout.panel.diagnosePointerMismatch game (fun _ => []) [] 0 == .unreachable
#guard layout.panel.diagnosePointerMismatch game (fun _ => []) sample 0 == .cutoff

-- Only the keyboard can leave the opening screen. A later pointer error cannot
-- be reached by an accepted click sequence.
private def hidden : RegionPanel Nat Nat Bool Nat :=
  {layout with widgets := layout.widgets.take 1 |>.map fun w => {w with visible := (· != 0)}}
#guard hidden.panel.findPointerMismatch game (fun _ => [2]) (hidden.pointerInputs [false]) 3 ==
  .unreachable
#guard game.findInputIssue (fun s a out => if a == 1 then none else
    hidden.panel.pointerMismatch (hidden.pointerInputs [false]) s a out)
  [1,2] 2 == .found [1,2]

-- Neither axis of an empty viewport requires a coordinate list.
#guard ({panel with viewport := ⟨0,0,0,1000000000⟩}).pointerInputs [true] == []
#guard ({panel with viewport := ⟨0,0,1000000000,0⟩}).pointerInputs [true] == []

-- The first region handles every click. Repeated controls and the remaining
-- edges must preserve the first representative for each response.
private def dense : RegionPanel Nat Unit Nat Nat :=
  let view := Rect.mk 5 8 160 160
  let cuts := (List.range 80).map fun i =>
    (Rect.mk (5+2*i) (8+2*i) 1 1, fun _ : Nat => some i)
  ⟨view,[{id := 0,frame := view,regions := (view,some)::cuts}]⟩

#guard dense.pointerInputs [3,1,3,2,1] == [⟨(),3,(5,8)⟩,⟨(),1,(5,8)⟩,⟨(),2,(5,8)⟩]

private def branches : RegionWidget Nat Unit Unit Nat :=
  {id := 0,frame := ⟨1,1,6,2⟩,regions := [
    (⟨0,0,3,3⟩,fun _ => none),
    (⟨3,1,2,2⟩,fun _ => some 1),
    (⟨1,1,4,2⟩,fun _ => some 2),
    (⟨7,1,1,1⟩,fun _ => some 3)],fallback := fun _ => some 4}

#guard branches.branchPoints == [some (1,1),some (3,1),none,none,some (5,1)]
#guard branches.prune.regions.length == 2
#guard branches.sourceBranches == [0,1,4]
#guard branches.sourceBranches[branches.prune.branch (5,1)]? == some 4
#guard ({branches with frame := ⟨0,0,0,2⟩}).sourceBranches == [4]
#guard ({branches with regions := []}).sourceBranches == [0]
#guard dense.widgets.head?.map (·.sourceBranches) == some [0,81]
example : dense.prune.prune = dense.prune := by simp
#guard branches.prune.toWidget.handle () (1,1) == none
#guard branches.prune.toWidget.handle () (5,1) == some 4
#guard ({branches with frame := ⟨0,0,0,2⟩}).branchPoints == List.replicate 5 none
#guard dense.prune.widgets.map (·.regions.length) == [1]
#guard dense.prune.pointerInputs [3,1,3,2,1] == dense.pointerInputs [3,1,3,2,1]

private def compareBranches (mask : Nat) (backwards : Bool) :=
  let boxes : List Rect := [⟨1,1,2,2⟩,⟨3,1,2,2⟩,⟨0,0,4,4⟩,⟨4,0,4,2⟩,
    ⟨4,2,2,2⟩,⟨2,2,0,2⟩,⟨4,2,2,2⟩,⟨1,1,6,2⟩]
  let chosen := boxes.zipIdx.filterMap fun (r,i) =>
    if mask.testBit i then some (r,fun _ : Unit => if i == 0 then none else some i) else none
  let w := {branches with regions := if backwards then chosen.reverse else chosen}
  let pixels := w.frame.points
  let hits := w.branchPoints
  let kept := w.prune
  let live := fun i => pixels.any fun pt => w.branch pt == i
  let sources := w.sourceBranches
  sources == ((List.range w.regions.length).filter live ++ [w.regions.length]) &&
    kept.sourceBranches == List.range (kept.regions.length + 1) &&
    hits.length == w.regions.length + 1 &&
    (hits.zipIdx.all fun (point,i) => match point with
      | none => !live i
      | some pt => w.frame.contains pt && w.branch pt == i) &&
    kept.regions.length == ((List.range w.regions.length).filter live).length &&
    pixels.all fun pt =>
      sources[kept.branch pt]? == some (w.branch pt) &&
      w.toWidget.handle () pt == kept.toWidget.handle () pt

#guard (List.range 256).all fun mask => [false,true].all (compareBranches mask)

private def large : RegionPanel Nat Unit Unit Nat :=
  ⟨⟨1,1,1000000,1000000⟩,[
    {id := 0, frame := ⟨1,1,1000000,1000000⟩, fallback := fun _ => some 3,
      regions := [(⟨0,0,2,2⟩,fun _ => none),
        (⟨1,1,3,1⟩,fun _ => some 1),(⟨1000000,1000000,2,2⟩,fun _ => some 2)]}]⟩

#guard (large.pointerInputs [()]).map Input.value == [(1,1),(2,1),(4,1),(1000000,1000000)]
#guard (large.pointerInputs [()]).map (large.panel.binding.resolve ()) ==
  [none,some 1,some 3,some 2]

#guard large.actionArea () 0 () 3 (999999,999998) == some ⟨1,2,999999,999998⟩
#guard (large.actionArea () 0 () 3 (1000000,999999)).isNone
#guard large.actionArea () 0 () 2 (1,1) == some ⟨1000000,1000000,1,1⟩
#guard (large.actionArea () 0 () 2 (0,1)).isNone
#guard (large.actionArea () 9 () 3 (1,1)).isNone
#guard ({large with widgets := large.widgets ++ large.widgets}.actionArea () 0 () 3 (1,1)).isNone
#guard (layout.actionArea 0 0 true 2 (1,1)).isNone
#guard (layout.actionArea 1 1 true 1 (1,1)).isNone
#guard layout.actionArea 1 0 false 0 (4,2) == some panel.viewport

-- A strip with a different action on one control joins its neighbors on the other.
private def split : RegionPanel Nat Bool Bool Nat := ⟨⟨4,2,8,3⟩,[
  {id := 0, frame := ⟨4,2,8,3⟩,fallback := fun _ => some 0,
    regions := [(⟨6,2,1,3⟩,fun k => if k then none else some 0)]},
  {id := 1, frame := ⟨10,3,1,1⟩, visible := id, enabled := fun _ => false,
    fallback := fun _ => some 0}]⟩

#guard split.actionArea false 0 false 0 (8,3) == some split.viewport
#guard split.actionArea false 0 true 0 (5,3) == some ⟨7,2,5,3⟩
#guard (split.actionArea true 0 true 0 (5,3)).isNone
#guard (split.actionArea true 1 false 0 (1,1)).isNone
#guard split.actionArea true 0 false 0 (6,3) == some ⟨4,2,6,3⟩

-- Vary two overlapping regions and a moving overlay, including empty and clipped regions.
private def compareRegions (code : Nat) :=
  let rect := fun n => Rect.mk (n%4) (n/4) (n%3) (1 + n%2)
  let view : Rect := ⟨1,1,4,3⟩
  let p : RegionPanel Nat Nat Bool Nat := ⟨view,[
    {id := 0, frame := view, fallback := fun _ => some 0,
      regions := [(rect (code%16),fun _ => none),
        (rect (code/16%16),fun k => if k then some 2 else some 1)]},
    {id := 1, frame := ⟨1+code/256%4,1+code/1024%3,1,1⟩,
      visible := (· == 0), fallback := fun _ => some 1}]⟩
  let controls := [false,true]
  p.actionArea 0 0 false 0 (2,2) == p.panel.actionArea 0 0 false 0 (2,2) &&
    p.actionArea 1 0 true 2 (1,1) == p.panel.actionArea 1 0 true 2 (1,1) &&
    p.pointerInputs controls == p.panel.pointerInputs controls &&
    p.findPointerIssue game controls required 2 == p.panel.findPointerIssue game controls required 2

example : (List.range 3072).all compareRegions = true := by native_decide

#guard split.panel.largestExposed false 0 (2,1) == some (3,⟨4,2,6,3⟩)
#guard split.panel.largestExposed true 0 (2,1) == some (3,⟨4,2,6,3⟩)
#guard split.largestActionArea false 0 false 0 (2,1) == some (3,⟨4,2,6,3⟩)
#guard split.largestActionArea false 0 true 0 (2,1) == some (2,⟨7,2,4,2⟩)
#guard split.largestActionArea true 0 true 0 (2,1) == some (1,⟨4,2,2,1⟩)
#guard split.panel.largestActionArea true 0 true 0 (2,1) == some (1,⟨4,2,2,1⟩)
#guard (split.largestActionArea true 1 true 0 (1,1)).isNone
#guard (split.largestActionArea false 1 true 0 (1,1)).isNone
#guard (split.largestActionArea false 0 true 0 (0,1)).isNone
#guard (split.largestActionArea false 0 true 0 (1,0)).isNone
#guard (split.largestActionArea false 0 true 0 (1,4)).isNone
#guard (split.largestActionArea false 0 true 2 (1,1)).isNone
#guard large.largestActionArea () 0 () 3 (1,1) == some (999999,⟨1,2,999999,999999⟩)

private def plain : PointerTarget Nat Bool Bool Nat := ⟨split,false,0,false,0⟩
private def narrow := {plain with control := true}
private def covered := {plain with state := true}
#guard plain.sharedArea [covered,narrow] split.viewport (3,3) == some ⟨7,2,3,3⟩
#guard (plain.sharedArea [covered,narrow] split.viewport (4,3)).isNone
#guard narrow.largestSharedArea [covered] split.viewport (1,1) == some (3,⟨7,2,3,3⟩)
#guard plain.sharedArea [] ⟨3,1,3,3⟩ (2,2) == some ⟨4,2,2,2⟩
#guard (plain.sharedArea [] split.viewport (0,2)).isNone
#guard (plain.largestSharedArea [{plain with widget := 1}] split.viewport (1,1)).isNone
#guard (plain.sharedArea [{plain with layout := {split with widgets := split.widgets ++ split.widgets}}]
  split.viewport (1,1)).isNone

private def huge : PointerTarget Nat Unit Unit Nat := ⟨large,(),0,(),3⟩
#guard huge.largestSharedArea [huge] large.viewport (1,1) == some (999999,⟨1,2,999999,999999⟩)

-- Each mask gives the pixels intercepted by a different widget with the same action.
private def small : Rect := ⟨5,8,3,2⟩
private def masked (mask : Nat) : PointerTarget Nat Unit Unit Nat :=
  let blocks := ((List.range 6).filter mask.testBit).map fun i =>
    ({id := i+1,frame := ⟨5+i%3,8+i/3,1,1⟩,fallback := fun _ => some 0} :
      RegionWidget Nat Unit Unit Nat)
  ⟨⟨small,{id := 0,frame := small,fallback := fun _ => some 0} :: blocks⟩,(),0,(),0⟩

private def compareShared (a b : Nat) :=
  let test := fun (pt : Point2) =>
    let index := pt.1 - 5 + 3 * (pt.2 - 8)
    !(a.testBit index || b.testBit index)
  (masked a).sharedArea [masked b] small (2,1) == small.findPatch (2,1) test &&
    (masked a).largestSharedArea [masked b] small (1,1) == small.largestPatch (1,1) test

example : ((List.range 64).all fun a => (List.range 64).all (compareShared a)) = true :=
  by native_decide

-- Each accepted input adds another overlay. State 3 is unreachable.
private def tray : RegionPanel Nat Nat Bool Nat := ⟨⟨0,0,6,2⟩,[
  {id := 0,frame := ⟨0,0,6,2⟩,fallback := fun k => some (if k then 1 else 0)},
  {id := 1,frame := ⟨0,0,2,2⟩,visible := (· ≥ 1)},
  {id := 2,frame := ⟨4,0,2,2⟩,visible := (· ≥ 2)},
  {id := 3,frame := ⟨0,0,6,2⟩,visible := (· ≥ 3)}]⟩
private def openTray : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a => if a == 1 then some ⟨min 2 (s+1),[]⟩ else none⟩
private def measure := tray.largestReachableArea openTray [true] 0 false 0 (2,1)

#guard measure 0 == .throughLimit (some (2,⟨0,0,4,2⟩))
#guard measure 1 == .throughLimit (some (2,⟨2,0,4,2⟩))
#guard measure 2 == .exact (some (1,⟨2,0,2,1⟩))
#guard measure 8 == measure 2
#guard tray.largestReachableArea openTray [false] 0 false 0 (2,1) 0 ==
  .exact (some (2,⟨0,0,4,2⟩))
#guard tray.largestReachableArea openTray [] 0 false 0 (2,1) 0 ==
  .exact (some (2,⟨0,0,4,2⟩))
#guard tray.largestReachableArea openTray [true] 0 false 0 (3,1) 2 == .exact none
#guard tray.largestReachableArea openTray [true] 0 false 0 (7,1) 1 == .throughLimit none
#guard layout.largestReachableArea game [true] 1 true 1 (1,1) 2 == .exact none

-- Disabled overlays still cover the target but never enter focus order.
private def shielded : RegionPanel Nat Nat Bool Nat :=
  {tray with widgets := tray.widgets.map fun w => {w with enabled := fun _ => w.id == 0}}

#guard shielded.findPointerGap openTray [true] (3,2) 1 == some .cutoff
#guard shielded.findPointerGap openTray [true] (3,2) 2 ==
  some (.found [⟨(),true,(0,0)⟩,⟨(),true,(2,0)⟩])
#guard shielded.findPointerGap openTray [false] (3,2) 2 == some .unreachable
#guard shielded.findPointerGap openTray [true] (2,2) 2 == some .unreachable
#guard shielded.findPointerGap openTray [] (7,2) 0 == some (.found [])
#guard shielded.findPointerGap openTray [true] (0,2) 2 == none
#guard ({tray with widgets := tray.widgets ++ tray.widgets}).findPointerGap
  openTray [true] (1,1) 2 == none
#guard (tray.panel.pointerGapTest (3,2)).any fun test =>
  test 0 == none && test 1 == some 1 && test 2 == some 0

-- Compare against every pixel as both a candidate click and a possible patch origin.
private def gapScan (mask : Nat) (size : Point2) (limit : Nat) :=
  let base : RegionWidget Nat Nat Unit Nat :=
    {id := 0,frame := small,fallback := fun _ => some 1}
  let blocks := ((List.range 6).filter mask.testBit).map fun i =>
    {base with
      id := i+1, frame := ⟨5+i%3,8+i/3,1,1⟩,
      visible := fun s => s > i%2, enabled := fun _ => false}
  let p : RegionPanel Nat Nat Unit Nat := ⟨small,base::blocks⟩
  let keys := (List.range 6).map fun i =>
    Input.mk () () (small.offset (i%3,i/3))
  let expected := (p.panel.binding.controller openTray id).findRoute keys limit fun s =>
    (small.findPatch size fun pt => p.panel.hit s pt == some 0).isNone
  let length := fun (r : RouteResult (Input Unit Unit Point2)) =>
    match r with
    | .found path => RouteResult.found [path.length]
    | .unreachable => .unreachable
    | .cutoff => .cutoff
    | .invalidCertificate => .invalidCertificate
  (p.findPointerGap openTray [()] size limit).map length == some (length expected)

#guard (List.range 64).all fun m =>
  [1,2,3].all fun w => [1,2].all fun h => [0,1,2].all (gapScan m (w,h))

private def watch := tray.findAreaIssue 0 false 0 ⟨2,0,4,2⟩ openTray
#guard watch [true] 1 == .cutoff
#guard watch [false] 2 == .unreachable
#guard watch [true] 2 == .found [⟨(),true,(0,0)⟩,⟨(),true,(2,0)⟩] 2 (.pixel (4,0) (.blocked 2))
#guard tray.findAreaIssue 0 true 1 ⟨2,0,2,2⟩ openTray [true] 2 == .unreachable
#guard tray.findAreaIssue 0 true 0 tray.viewport openTray [] 0 ==
  .found [] 0 (.pixel (0,0) .wrongAction)
#guard split.areaIssue true 1 false 0 ⟨10,3,1,1⟩ == some (.pixel (10,3) .disabled)
#guard split.areaIssue false 0 true 0 split.viewport == some (.pixel (6,2) .unbound)
#guard split.areaIssue false 0 false 0 ⟨11,2,2,2⟩ == some (.pixel (12,2) .outside)
#guard split.areaIssue false 0 false 0 ⟨4,2,0,3⟩ == some .empty
#guard split.areaIssue false 0 false 0 ⟨4,2,8,0⟩ == some .empty
#guard ({split with widgets := []}).areaIssue true 0 false 0 split.viewport ==
  some (.pixel (4,2) .uncovered)
#guard ({split with widgets := split.widgets ++ split.widgets}).areaIssue true 0 false 0
  split.viewport == some .invalidPanel
#guard large.areaIssue () 0 () 3 ⟨1,2,1000000,999999⟩ ==
  some (.pixel (1000000,1000000) .wrongAction)

-- Check the coordinate and reason against a row-by-row scan, including clipped areas.
private def scan (mask n : Nat) :=
  let p := (masked mask).layout
  let box : Rect := ⟨4+n%5,7+n/5%4,1+n/20%4,1+n/80⟩
  let points := (List.range box.height).flatMap fun y =>
    (List.range box.width).map fun x => box.offset (x,y)
  let expected := points.findSome? fun pt =>
    (p.panel.diagnose () ⟨0,(),pt,0⟩).map (.pixel pt : AccessIssue Nat → AreaIssue Nat)
  p.areaIssue () 0 () 0 box == expected

example : ((List.range 64).all fun mask => (List.range 240).all (scan mask)) = true :=
  by native_decide

end GamelibTest.Pointer
