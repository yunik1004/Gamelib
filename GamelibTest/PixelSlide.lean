import Gamelib.Space.PixelSlide

namespace GamelibTest.PixelSlide
open Gamelib

private def diagonal : PixelSlide := ⟨Window.mk 10 16,(7,3),(4,5)⟩
#guard diagonal.ticks == [12,13,14,16]
#guard diagonal.position 11 == (7,3)
#guard diagonal.position 13 == (6,4)
#guard diagonal.position 17 == (4,5)
#guard ({diagonal with destination := (7,3)}).ticks.isEmpty

private def slow : PixelSlide := ⟨Window.mk 0 (10^12),(0,2),(4,0)⟩
#guard slow.ticks == [25*10^10,50*10^10,75*10^10,10^12]
private def fast : PixelSlide := ⟨Window.mk 1 3,(10^30,0),(0,10^30)⟩
#guard fast.ticks == [2,3]
#guard fast.position 2 == (5*10^29,5*10^29)

private def check (n d : Nat) :=
  let a := (n%4,n/4%4)
  let b := (n/16%4,n/64%4)
  let path : PixelSlide := ⟨⟨2,d+3,by omega⟩,a,b⟩
  let render := fun p : Point2 => p.1 + 4*p.2
  let updates := path.changes render
  let times := List.range (d+6)
  let expected := times.filter fun t => path.position t != path.position (t-1)
  path.ticks == expected && times.all fun t =>
    Timed.valueAt (render a) updates t == render (path.position t)

#guard (List.range 256).all fun n => (List.range 6).all (check n)

end GamelibTest.PixelSlide
