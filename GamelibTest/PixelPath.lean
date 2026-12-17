import Gamelib.Space.PixelPath

namespace GamelibTest.PixelPath
open Gamelib

private def first : Timed Nat Point2 := ⟨10,(0,0)⟩
private def route : PixelPath where
  first := first
  rest := [⟨14,(2,0)⟩,⟨16,(2,0)⟩,⟨20,(0,0)⟩]

#guard route.ticks == [12,14,18,20]
#guard route.position 9 == (0,0)
#guard route.position 17 == (2,0)
#guard route.position 18 == (1,0)
#guard route.position 21 == (0,0)
#guard match PixelPath.prepare first [⟨11,(1,2)⟩,⟨11,(0,1)⟩,⟨8,(1,2)⟩] with
  | .error pair => pair == (11,11)
  | _ => false
#guard match PixelPath.prepare first [⟨9,(0,1)⟩] with
  | .error pair => pair == (10,9)
  | _ => false
#guard match PixelPath.prepare first [] with
  | .ok p => p.ticks.isEmpty && p.position (10^30) == (0,0)
  | _ => false

private def sparse : PixelPath where
  first := first
  rest := [⟨10^12,(0,0)⟩,⟨2*10^12,(2,1)⟩,⟨2*10^12+1,(0,0)⟩]
#guard sparse.ticks == [15*10^11,2*10^12,2*10^12+1]

private def point (i : Nat) := (i%3,i/3%3)
private def check (n : Nat) :=
  let a := point n
  let b := point (n/9)
  let c := point (n/81)
  let left : PixelSlide := ⟨Window.mk 1 4,a,b⟩
  let right : PixelSlide := ⟨Window.mk 4 5,b,c⟩
  let expected := fun t => if t ≤ 4 then left.position t else right.position t
  let p : PixelPath := {first := ⟨1,a⟩, rest := [⟨4,b⟩,⟨5,c⟩]}
  let ticks := List.range 8
  let changes := p.changes id
  p.ticks == ticks.filter (fun t => expected t != expected (t-1)) &&
    changes.map (·.atTime) == p.ticks &&
    ticks.all fun t => p.position t == expected t && Timed.valueAt a changes t == expected t

#guard (List.range 729).all check

-- Each leg adds one update. Check every tick and rendered position in order.
#guard
  let keys := (List.range 50000).map fun i => Timed.mk (i+1) (i+1,0)
  match PixelPath.prepare ⟨0,(0,0)⟩ keys with
  | .error _ => false
  | .ok path => path.ticks == keys.map Timed.atTime && path.changes id == keys

private def tracks : List (PixelPath × (Point2 → Nat)) :=
  [(route,Prod.fst),(sparse,Prod.snd),(route,fun p => 5+p.1)]
private def scene := PixelPath.synchronize tracks id
#guard scene.1 == [0,0,5]
#guard scene.2.map (·.atTime) == [12,14,18,20,15*10^11,2*10^12,2*10^12+1]
#guard Timed.valueAt scene.1 scene.2 14 == [2,0,7]
#guard Timed.valueAt scene.1 scene.2 (2*10^12) == [0,1,5]

end GamelibTest.PixelPath
