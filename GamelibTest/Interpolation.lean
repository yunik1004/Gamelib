import Gamelib.Space.Interpolation

namespace GamelibTest.Interpolation
open Gamelib Gamelib.CameraRig

private def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
private def subject : Target Nat := ⟨7,⟨8,1,1,1⟩,rig.screen⟩
private def panel : Rect := ⟨4,0,1,6⟩
private def first : Shot := ⟨{value := 1},(0,0)⟩
private def last : Shot := ⟨{value := 1},(8,0)⟩
private def zoomed : Shot := ⟨{value := 2},(16,0)⟩

private def times (a b : Shot) (r : Rect) :=
  (a.obstructions b [subject] [r]).map fun o => (o.span.enter,o.span.leave)

#guard rig.trackZoom [subject] [panel] first 1 [first.zoom] == some first
#guard rig.trackZoom [subject] [panel] last 1 [last.zoom] == some last
#guard rig.trackZoom [subject] [panel] zoomed 2 [zoomed.zoom] == some zoomed
#guard first.check rig [subject] [panel]
#guard last.check rig [subject] [panel]
#guard !rig.checkTransition first last [subject] [panel]
#guard !rig.checkTransition first zoomed [subject] [panel]
#guard rig.checkTransition first last [subject] [{panel with y := 2}]
#guard !rig.checkTransition first {last with origin := (11,0)} [] (Id := Nat) []
#guard !rig.checkTransition first last [{subject with window.x := 1}] []
#guard !rig.checkTransition first first [subject] [rig.screen]
#guard times first last panel == [(3/8,5/8)]
#guard times first zoomed panel == [(3/8,5/7)]
#guard times zoomed first panel == [(2/7,5/8)]
#guard times first last {panel with width := 0} == []
#guard times first last {panel with y := 2} == []
#guard times first first panel == []
#guard times first first rig.screen == [(0,1)]
#guard times first last {panel with x := 8} == [(0,1/8)]
#guard times first last {panel with x := 0} == [(7/8,1)]
#guard first.obstructions last [] (Id := Nat) [panel] == []
#guard first.obstructions last [subject] [] == []
#guard ((first.obstructions last [subject] [panel,{panel with x := 6}]).map
  fun o => (o.target.id,o.overlay.x,o.span.witness)) == [(7,4,1/2),(7,6,1/4)]

private def unitAt (i : Nat) := ScreenBox.ofRect ⟨i%3,i/3,1,1⟩

-- Compare interior samples to integer coordinates on a grid eight times as fine.
private def compare (n : Nat) :=
  let a := n%9
  let b := n/9%9
  let c := n/81
  let m : Tween := ⟨unitAt a,unitAt b⟩
  let fixed : Tween := ⟨unitAt c,unitAt c⟩
  let span := m.overlap fixed
  (List.range' 1 7).all fun i =>
    let x := (8-i)*(a%3) + i*(b%3)
    let y := (8-i)*(a/3) + i*(b/3)
    let box : Rect := ⟨x,y,8,8⟩
    let t := (i : Rat)/8
    (span.any fun s => s.enter < t && t < s.leave) ==
      box.overlaps ⟨8*(c%3),8*(c/3),8,8⟩

#guard (List.range 729).all compare

-- A short crossing can fit between all seven samples.
private def flick : Tween := ⟨⟨0,0,1,1⟩,⟨10000,0,10001,1⟩⟩
#guard ((flick.overlap (.fixed ⟨2,0,1,1⟩)).map fun s =>
  (s.enter,s.leave)) == some (1/10000,3/10000)

private def slide (x y : Nat) : Tween :=
  ⟨.ofRect ⟨x,0,1,1⟩,.ofRect ⟨y,0,1,1⟩⟩

private def crossing (a : Tween) (w : Window) (b : Tween) (v : Window) :=
  (a.overlapAt w b v).map fun c => (c.enter,c.leave,c.witness)

#guard crossing (slide 0 4) ⟨0,4,by decide⟩ (slide 8 0) ⟨1,3,by decide⟩ == some (11/5,13/5,12/5)
#guard crossing (slide 8 0) ⟨1,3,by decide⟩ (slide 0 4) ⟨0,4,by decide⟩ == some (11/5,13/5,12/5)
#guard crossing (slide 0 4) ⟨0,4,by decide⟩ (slide 2 2) ⟨2,5,by decide⟩ == some (2,3,5/2)
#guard crossing (slide 1 1) ⟨0,2,by decide⟩ (slide 1 1) ⟨2,5,by decide⟩ == none
#guard crossing (slide 1 1) ⟨0,2,by decide⟩ (slide 1 1) ⟨3,5,by decide⟩ == none
#guard crossing (slide 0 4) ⟨0,4,by decide⟩ (slide 1 5) ⟨0,4,by decide⟩ == none
#guard crossing (slide 1 1) ⟨10^30,10^30+3,by decide⟩ (slide 1 1) ⟨10^30+1,10^30+2,by decide⟩ ==
  some ((10 : Rat)^30+1,(10 : Rat)^30+2,(10 : Rat)^30+3/2)

-- At t = i/8, scale both unit squares by 32 to compare integer edges.
private def staggered (n : Nat) :=
  let x := n%5
  let y := n/5%5
  let u := n/25%5
  let v := n/125
  let hit := (slide x y).overlapAt ⟨0,4,by decide⟩ (slide u v) ⟨1,3,by decide⟩
  (List.range 33).all fun i =>
    let a := (32-i)*x+i*y
    let b := 2*((24-i)*u+(i-8)*v)
    let t := (i : Rat)/8
    (hit.any fun c => c.enter < t && t < c.leave) ==
      (8 < i && i < 24 && a < b+32 && b < a+32)

#guard (List.range 625).all staggered

private def moving : Booking Nat Tween := ⟨1,slide 0 4,Window.mk 0 4⟩
private def returning : Booking Nat Tween := ⟨2,slide 8 0,Window.mk 1 3⟩
private def hold (id x : Nat) (w : Window) : Booking Nat Tween := ⟨id,slide x x,w⟩
private def before := hold 3 2 (Window.mk 0 2)
private def after := hold 3 2 (Window.mk 2 4)

#guard Tween.collisionTime? moving returning == some (12/5)
#guard Tween.collisionTime? moving after == some 2
#guard Tween.collisionTime? after moving == some 2
#guard Tween.collisionTime? before after == none
#guard Tween.collisionTime? moving (hold 1 5 (Window.mk 4 6)) == none
#guard Tween.collisionTime? moving (hold 2 3 (Window.mk 0 2)) == none
#guard Tween.collisionTime? moving (hold 2 3 (Window.mk 2 4)) == some 3
#guard Tween.collisionTime? moving ⟨4,.fixed ⟨1,0,0,1⟩,Window.mk 0 4⟩ == none
#guard (Tween.collisions [before,after]).isEmpty
#guard (Tween.collisions [moving,moving,moving]).map (·.time) == [0,0,0]
#guard (Tween.collisions [moving,returning,before,after]).map
  (fun c => (c.first.owner,c.second.owner,c.time)) ==
  [(1,2,12/5),(1,3,3/2),(1,3,2),(2,3,5/2)]

-- The preceding segment ends exactly when the new one begins.
#guard (Tween.collisions [before,after,hold 4 2 (Window.mk 2 3)]).map
  (fun c => (c.first.slot.start,c.time)) == [(2,2)]

private def summary (c : Tween.Collision Nat) :=
  (c.first.owner,c.second.owner,c.time)

-- Input order takes priority over the time of the witness.
#guard (Tween.firstCollision? [moving,returning,before]).map summary == some (1,2,12/5)
#guard (Tween.firstCollision? [before,after,moving]).map summary == some (3,1,3/2)
#guard (Tween.firstCollision? [before,after]).isNone
#guard (Tween.firstCollision? [moving]).isNone
#guard (Tween.firstCollision? (I := Nat) []).isNone

private def compareScan (n : Nat) :=
  let pool := #[moving,returning,before,after]
  let xs := (List.range 4).map fun i => pool[n / 4^i % 4]'(Nat.mod_lt _ (by decide))
  let expected := xs.zipIdx.flatMap fun (a,i) =>
    (xs.drop (i+1)).filterMap fun b =>
      (Tween.collisionTime? a b).map fun t => (a.owner,b.owner,t)
  (Tween.firstCollision? xs).map summary == expected.head? &&
    (Tween.collisions xs).map summary == expected

#guard (List.range 256).all compareScan

private def sparse := (List.range 20000).map fun i =>
  hold i 0 ⟨i,i+1,by omega⟩
#guard (Tween.firstCollision? sparse).isNone
#guard (Tween.firstCollision? (sparse ++ [hold 20000 0 (Window.mk 19999 20000)])).map
  summary == some (19999,20000,19999)

#guard (Tween.collisions sparse).isEmpty
#guard (Tween.collisions (sparse ++ [hold 20000 0 (Window.mk 19999 20000)])).map
  summary == [(19999,20000,19999)]

-- Each pair shares a slot, and consecutive pairs only touch at the boundary.
private def paired := (List.range 10000).flatMap fun i =>
  let w := Window.mk i (i+1) (by omega)
  [hold (2*i) 0 w,hold (2*i+1) 0 w]

#guard (Tween.collisions paired).map summary ==
  (List.range 10000).map fun (i : Nat) => (2*i,2*i+1,(i : Rat))

end GamelibTest.Interpolation
