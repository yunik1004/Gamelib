import Gamelib.Interaction.Layout

open Gamelib
namespace GamelibTest.Layout

private def view : Rect := ⟨100,30,24,15⟩
private def margins : Insets := ⟨3,2,2,3⟩
#guard view.inset margins == some ⟨103,32,19,10⟩
#guard (Rect.mk 0 0 5 6).inset margins == none
#guard (Rect.mk 0 0 6 5).inset margins == none
#guard (Rect.mk 0 0 6 6).inset margins == some ⟨3,2,1,1⟩

private def box : FrameSpec := ⟨.center 6,.center 3,margins⟩
#guard box.minimum == some (11,8)
#guard box.place view == some ⟨109,35,6,3⟩
#guard box.place ⟨0,0,11,8⟩ == some ⟨3,2,6,3⟩
#guard box.place ⟨0,0,11,7⟩ == none
#guard box.place ⟨0,0,10,8⟩ == none
#guard ({box with horizontal := .trailing 0}).minimum == none
#guard ({box with vertical := .leading 0}).place view == none
#guard (FrameSpec.mk .fill .fill margins).place view == view.inset margins
#guard (FrameSpec.mk (.trailing 1) (.leading 2) margins).place view == some ⟨121,32,1,2⟩
#guard (FrameSpec.mk (.leading 4) (.trailing 1) margins).place view == some ⟨103,41,4,1⟩

private def panel : Panel Nat Bool Unit Unit where
  viewport := view
  widgets := [
    {id := 1,frame := ⟨103,32,19,10⟩,handle := fun _ _ => some ()},
    {id := 2,frame := ⟨103,32,20,10⟩,enabled := fun _ => false,handle := fun _ _ => none},
    {id := 3,frame := ⟨102,32,1,1⟩,visible := id,handle := fun _ _ => none}]

#guard panel.valid
#guard panel.outsideSafe false margins == [2]
#guard panel.outsideSafe true margins == [2,3]
#guard panel.outsideSafe true {} == []
#guard panel.outsideSafe true {bottom := 15} == [1,2,3]

private def rows : StackLayout := {gap := 2}
private def cols : StackLayout := ⟨.horizontal,3⟩
#guard rows.required [2,5,4] == 15
#guard rows.place view [2,5,4] == some [⟨100,30,24,2⟩,⟨100,34,24,5⟩,⟨100,41,24,4⟩]
#guard cols.place view [8,13] == some [⟨100,30,8,15⟩,⟨111,30,13,15⟩]
#guard cols.place view [8,14] == none
#guard rows.place view [2,0,4] == none
#guard rows.place ⟨0,0,0,15⟩ [1] == none
#guard rows.place ⟨0,0,0,0⟩ [] == some []
#guard rows.fitGap view [] == some 2
#guard rows.fitGap view [15] == some 2
#guard rows.fitGap view [16] == none
#guard rows.fitGap view [0] == none
#guard rows.fitGap view [1,1] == some 2
#guard rows.fitGap view [5,5,2] == some 1
#guard cols.fitGap view [8,16] == some 0
#guard cols.fitGap view [8,17] == none

#guard
  let sizes := List.replicate 100000 1
  let frame : Rect := ⟨0,0,2,299998⟩
  rows.required sizes == frame.height &&
    rows.fitGap {frame with height := frame.height - 1} sizes == some 1 &&
    (rows.place frame sizes).map List.length == some 100000

-- Compare gap selection with trying each permitted spacing on small viewports.
private def compareGaps (axis : StackAxis) (n : Nat) :=
  let stack : StackLayout := ⟨axis,n % 6⟩
  let rect : Rect := ⟨7,9,n / 6 % 11,n / 66 % 11⟩
  let sizes := [n / 726 % 4,n / 2904 % 4,1]
  let valid := (List.range (stack.gap+1)).filter fun g =>
    ({stack with gap := g}).place rect sizes |>.isSome
  stack.fitGap rect sizes == valid.getLast?

#guard [StackAxis.horizontal,.vertical].all fun a => (List.range 11616).all (compareGaps a)

private abbrev Notice := Booking Unit Nat
private def notice (id start : Nat) : Notice := ⟨(),id,⟨start,start+2,by omega⟩⟩
private def hud (mask : Nat) : TimedLayout Unit Nat Bool :=
  { safe := ⟨0,0,4,2⟩
    options := fun b => [false,true].filter fun c => mask.testBit (2*b.task+c.toNat)
    frame := fun b c => ⟨if c then 2 else b.task%2,0,2,2⟩ }

private def a := notice 0 0
private def b := notice 1 1
private def c := notice 2 2
#guard (hud 63).collision? (a,true) (b,false) == some (1,2,0)
#guard (hud 63).collision? (a,false) (b,true) == none
#guard (hud 63).collision? (a,false) (c,false) == none
#guard (hud 63).check [a,b,c] [false,true,false]
#guard !(hud 63).check [a,b] [true,false]
#guard !(hud 63).check [a] []
#guard !(hud 63).check [] [true]
#guard (hud 63).check [] []
-- The first pair by index collides later than the last pair.
#guard (hud 63).firstIssue? [c,c,a,a] [false,false,false,false] == some (.incompatible 0 1)
#guard (hud 63).firstIssue? [a,b,c] [false,true,false] == none
#guard (hud 63).issues [] [] == []
#guard (hud 63).issues [a] [] == [.count 1 0]
#guard (hud 0).issues [] [true] == [.count 0 1]
#guard (hud 0).issues [a,b] [true] == [.count 2 1]
#guard (hud 63).issues [a,b,c] [false,true,false] == []
#guard (hud 63).issues [a,a,a,a] [false,false,false,false] ==
  [.incompatible 0 1,.incompatible 0 2,.incompatible 0 3,
   .incompatible 1 2,.incompatible 1 3,.incompatible 2 3]
#guard ((hud 63).place [a,a,a]).isNone
#guard ((hud 6).conflict [a,b]).map (·.map Booking.task) == some [0,1]
#guard ((hud 63).conflict [a,b,c]).isNone

-- A late start between two overlapping bookings must not hide their collision.
#guard (hud 63).issues [a,c,a] [false,false,false] == [.incompatible 0 2]
#guard (hud 63).firstIssue? [a,c,a] [false,false,false] == some (.incompatible 0 2)
#guard !(hud 63).check [a,c,a] [false,false,false]

private def sparse (n : Nat) :=
  let xs := (List.range n).map fun i => notice 0 (2*i)
  let cs := List.replicate n false
  let layout := hud 63
  (layout.place xs).map (List.map Prod.snd) == some cs &&
    (layout.placeOrConflict xs).toOption.map (List.map Prod.snd) == some cs &&
    (layout.conflict xs).isNone &&
    layout.check xs cs && (layout.issues xs cs).isEmpty &&
    (layout.firstIssue? xs cs).isNone &&
    layout.firstIssue? (xs ++ [notice 0 (2*n-1)]) (false :: cs) ==
      some (.incompatible (n-1) n)

#guard sparse 50000

private def edge (r : Rect) : TimedLayout Unit Nat Bool :=
  {hud 63 with frame := fun _ _ => r}
#guard ((edge ⟨3,0,2,1⟩).place [a]).isNone
#guard ((edge ⟨0,0,0,2⟩).place [a]).isNone
#guard ((edge ⟨0,2,4,0⟩).place [a]).isNone
#guard (edge ⟨0,0,4,2⟩).check [a] [false]
#guard (hud 63).collision? (notice 0 (10^30),true) (notice 1 (10^30+1),false) ==
  some (10^30+1,2,0)

private def agrees (result : Except (List Notice) (List (Notice × Bool)))
    (plan : Option (List (Notice × Bool))) (conflict : Option (List Notice)) :=
  let key := fun b : Notice => (b.task,b.slot.start,b.slot.stop)
  let entry := fun e : Notice × Bool => (key e.1,e.2)
  match result with
  | .ok ps => conflict.isNone &&
      plan.map (List.map entry) == some (ps.map entry)
  | .error core => plan.isNone && conflict.map (List.map key) == some (core.map key)

-- Skip an unsafe leading option, keep the first eligible one, and backtrack
-- when that placement would block the only option of the next booking.
private def preferred : TimedLayout Unit Nat Nat where
  safe := ⟨0,0,2,1⟩
  options item := if item.task == 0 then [2,0,1] else [0]
  frame _ x := ⟨x,0,1,1⟩

#guard (preferred.place [a,c]).map (List.map Prod.snd) == some [0,0]
#guard (preferred.place [a,b]).map (List.map Prod.snd) == some [1,0]

#guard (hud 63).placeOrConflict [] matches .ok []
#guard (hud 63).placeOrConflict [a,a,a] matches .error [_,_,_]
#guard (hud 0).placeOrConflict [a] matches .error [_]

-- Only the last notice has no allowed slot.
#guard ((hud 3).conflict (List.replicate 50000 a ++ [b])).map (List.map Booking.task) ==
  some [1]
#guard ((hud 3).conflict [b,a,a,a]).map (List.map Booking.task) == some [0,0,0]

private def pixelsFit (mask : Nat) (xs : List Notice) (slots : List Bool) :=
  let ps := xs.zip slots
  (ps.all fun (item,side) => mask.testBit (2*item.task+side.toNat)) &&
    (List.range 4).all fun t => (List.range 4).all fun x => (List.range 2).all fun y =>
      (ps.countP fun (item,side) =>
        item.slot.active t && ((hud mask).frame item side).contains (x,y)) ≤ 1

private def compareTimed (mask code : Nat) :=
  let xs := (List.range 3).map fun i => notice i (code / (3^i) % 3)
  let layout := hud mask
  let cases := (List.range 8).map fun bits => (List.range 3).map bits.testBit
  (cases.all fun cs =>
    let errors := layout.issues xs cs
    layout.firstIssue? xs cs == errors.head? &&
    errors.isEmpty == layout.check xs cs &&
    layout.check xs cs == pixelsFit mask xs cs) &&
    agrees (Assignment.solveOrConflict layout.clear layout.choices xs)
      (layout.place xs) (layout.conflict xs) &&
    agrees (layout.placeOrConflict xs) (layout.place xs) (layout.conflict xs) &&
    match layout.place xs with
    | none => !(cases.any (pixelsFit mask xs))
    | some ps => ps.map (·.1.task) == [0,1,2] && pixelsFit mask xs (ps.map Prod.snd)

#guard (List.range 64).all fun mask => (List.range 27).all (compareTimed mask)

private def pass (reverse lower : Bool) : PixelPath where
  first := ⟨0,(if reverse then 4 else 0,lower.toNat)⟩
  rest := [⟨4,(if reverse then 0 else 4,lower.toNat)⟩]

private def moving : MovingLayout Unit Nat Bool where
  safe := ⟨0,0,5,2⟩
  options b := if b.task == 0 then [false] else [false,true]
  path b lower := pass (b.task != 0) lower
  frame _ _ p := ⟨p.1,p.2,1,1⟩

private def left : Notice := ⟨(),0,Window.mk 0 5⟩
private def right : Notice := ⟨(),1,Window.mk 0 5⟩
private def spans (ws : List Window) := ws.map fun w => (w.start,w.stop)
#guard spans (moving.collisionRuns (left,false) (right,false)) == [(2,3)]
#guard !moving.check [left,right] [false,false]
#guard moving.check [left,right] [false,true]
#guard !moving.check [left,right] [false]
#guard moving.issues [left,right] [false,false] == [.incompatible 0 1]
#guard moving.firstIssue? [left,right,left] [false,false,true] == some (.unavailable 2)
#guard moving.firstIssue? [left,right] [false,false] == some (.incompatible 0 1)
#guard moving.issues [left,right] [false,true] == []
#guard moving.issues [left,right,left] [false,false,true] == [.unavailable 2]
#guard (moving.place [left,right]).map (·.map Prod.snd) == some [false,true]
#guard (({moving with safe := ⟨0,0,5,1⟩}).conflict [left,right]).map List.length == some 2
#guard (moving.collisionRuns (a,false) (right,false)).isEmpty
#guard (moving.collisionRuns (left,false) (notice 1 5,false)).isEmpty
#guard spans (({moving with safe := ⟨1,0,3,1⟩}).unsafeRuns (left,false)) == [(0,1),(4,5)]
#guard (({moving with safe := ⟨1,0,3,1⟩}).unsafeRuns (notice 0 1,false)).isEmpty
#guard (moving.unsafeRuns (notice 1 (10^30),true)).isEmpty

#guard moving.collision? (left,false) (right,false) == some (2,2,0)
#guard (moving.collision? (a,false) (right,false)).isNone
#guard (moving.collision? (left,false) (right,true)).isNone
#guard (moving.firstUnsafe? (left,false)).isNone
#guard ({moving with safe := ⟨0,0,4,2⟩}).firstUnsafe? (left,false) == some 4
#guard ({moving with safe := ⟨0,0,4,2⟩}).firstUnsafe? (notice 0 (10^30),false) == some (10^30)

private def wide := {moving with frame := fun _ _ p => Rect.mk p.1 p.2 5 3}
#guard wide.issues [left,right,left] [true,false,false] ==
  [.unavailable 0,.rejected 1,.rejected 2]
-- The top-left shared pixel moves left after the initial collision.
#guard wide.collision? (left,true) (right,false) == some (0,4,1)
#guard wide.collision? (notice 0 2,true) (right,false) == some (2,2,1)
#guard wide.collision? (right,false) (notice 0 2,true) == some (2,2,1)

private def motionCheck (n : Nat) :=
  let xs := [notice 0 (n%5),notice 1 (n/5%5),notice 2 (n/25%5)]
  let layout := {moving with safe := Rect.mk 0 0 (4+n/125%2) (1+n/250%2)}
  let slots := (List.range 4).map fun i => [false,i.testBit 0,i.testBit 1]
  let direct := fun cs : List Bool =>
    let ps := xs.zip cs
    (List.range 6).all fun t =>
      let active := ps.filter (·.1.slot.active t)
      active.all (fun p => layout.safe.fits (layout.frameAt p t)) &&
        (List.range 5).all fun x => (List.range 2).all fun y =>
          (active.countP fun p => (layout.frameAt p t).contains (x,y)) ≤ 1
  (slots.all fun cs =>
    let errors := layout.issues xs cs
    layout.firstIssue? xs cs == errors.head? &&
    errors.isEmpty == layout.check xs cs &&
    layout.check xs cs == direct cs) &&
    agrees (Assignment.solveOrConflict layout.clear layout.choices xs)
      (layout.place xs) (layout.conflict xs) &&
    agrees (layout.placeOrConflict xs) (layout.place xs) (layout.conflict xs) &&
    match layout.place xs with
    | none => !(slots.any direct)
    | some ps => slots.contains (ps.map Prod.snd) && direct (ps.map Prod.snd)

#guard (List.range 500).all motionCheck

end GamelibTest.Layout
