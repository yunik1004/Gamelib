import Gamelib.Space.Interpolation.Collisions

namespace GamelibTest.Interpolation
open Gamelib Gamelib.CameraRig

private def slide (x y : Nat) : Tween :=
  ⟨.ofRect ⟨x,0,1,1⟩,.ofRect ⟨y,0,1,1⟩⟩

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
