import Gamelib.Core.Slider

open Gamelib

private def speed : Slider := ⟨-1,1/4,8,by decide +kernel⟩
private def range (a b : Rat) (h : a ≤ b := by decide +kernel) : Interval Rat := ⟨a,b,h⟩
private def bounds (r : Interval Rat) := (speed.positions r).map fun s => (s.first,s.last)
#guard bounds (range (-2) (-3/2)) == none
#guard bounds (range (-3) 2) == some (0,8)
#guard bounds (range (-1/3) (1/3)) == some (3,5)
#guard bounds (range (1/3) (1/3)) == none
#guard bounds (range 1 1) == some (8,8)
#guard bounds (range (5/4) 2) == none
#guard speed.closest (range (-1/3) (1/3)) 7 == some 5
#guard speed.closest (range (-1/3) (1/3)) 4 == some 4
#guard speed.closest (range (-1/3) (1/3)) 0 == some 3
#guard (Slider.unit 0).closest (range 0 0) 2 == some 0
#guard (Slider.unit 0).closest (range (1/5) 1) 0 == none
#guard (Slider.unit (10^12)).closest (range (1/3) (2/3)) 0 == some 333333333334

private def check (s : Slider) (r : Interval Rat) :=
  let allowed := (List.range (s.steps+1)).filter fun n => decide (r.contains (s.value n))
  let positions := (s.positions r).toList.flatMap fun x => List.range' x.first (x.last+1-x.first)
  positions == allowed && (List.range (s.steps+3)).all fun n =>
    s.closest r n == allowed.minOn? (fun k => n-k+(k-n))

#guard (List.range 11).all fun steps =>
  (List.range 10).all fun a => (List.range 8).all fun width =>
    let lo := (a : Rat)/5-1
    let hi := (a+width : Nat)/(5 : Rat)-1
    if h : lo ≤ hi then
      check ⟨-1/2,1/6,steps,by decide +kernel⟩ ⟨lo,hi,h⟩
    else false

private def unitRange := range 0 1
#guard (Slider.unit 8).nearest unitRange ((Slider.unit 10).value 3) .down == some 2
#guard (Slider.unit 8).within unitRange (3/10) (1/20) .up == some 2
#guard (Slider.unit 8).within unitRange (3/10) (1/21) .up == none
#guard (Slider.unit 8).within unitRange (1/4) 0 .down == some 2
#guard (Slider.unit 8).within unitRange (1/4) (-1) .down == none
#guard speed.nearest (range (-1) 1) (-5/8) .down == some 1
#guard speed.nearest (range (-1) 1) (-5/8) .up == some 2
#guard speed.nearest (range (-1/3) (1/3)) (-100) .up == some 3
#guard speed.nearest (range (-1/3) (1/3)) 100 .down == some 5
#guard speed.nearest (range (1/3) (1/3)) 0 .up == none
#guard (Slider.unit 0).nearest unitRange (1/2) .up == some 0
#guard (Slider.unit (10^12)).nearest unitRange (2/3) .down == some 666666666667

private def compareValues (s : Slider) (r : Interval Rat) :=
  let valid := (List.range (s.steps+1)).filter fun n => decide (r.contains (s.value n))
  (List.range 31).all fun i =>
    let target := (i : Rat)/12-1
    let dist := fun n => (s.value n - target).abs
    let close := valid.filter fun n => dist n ≤ 1/12
    s.nearest r target .down == valid.minOn? dist &&
      s.nearest r target .up == valid.reverse.minOn? dist &&
      s.within r target (1/12) .down == close.minOn? dist &&
      s.within r target (1/12) .up == close.reverse.minOn? dist

#guard (List.range 13).all fun steps =>
  let slider : Slider := ⟨-1/2,1/6,steps,by decide +kernel⟩
  [range (-2) 2,range (-1/4) (3/4),range (1/7) (1/7),range 0 0].all (compareValues slider)

private def previous := Slider.unit 8
private def revised := Slider.unit 4
#guard revised.sources unitRange previous .down 2 == some (4,5)
#guard revised.sources unitRange previous .up 2 == some (3,4)
#guard revised.sourcesWithin unitRange previous .down 2 (1/8) == some (4,5)
#guard revised.sourcesWithin unitRange previous .down 2 (1/9) == some (4,4)
#guard revised.sourcesWithin unitRange previous .down 2 (-1) == none
#guard revised.recover? unitRange previous .down 2 == none
#guard revised.recover? unitRange previous .down 4 == some 8
#guard previous.sources unitRange revised .down 3 == none
#guard revised.sources (range (1/3) (1/3)) previous .up 0 == none
#guard revised.sources (range (1/4) (3/4)) previous .down 1 == some (0,3)
#guard (Slider.unit 0).sources unitRange (Slider.unit (10^12)) .up 0 == some (0,10^12)
#guard revised.sources unitRange (Slider.unit (10^12)) .down 2 ==
  some (375000000001,625000000000)

private def expand (r : Option (Nat × Nat)) :=
  r.toList.flatMap fun (a,b) => List.range' a (b+1-a)

private def inverse (old next : Slider) (r : Interval Rat) (tie : Rounding) :=
  let inputs := List.range (old.steps+1)
  (List.range (next.steps+2)).all fun saved =>
    let valid := inputs.filter fun i => next.nearest r (old.value i) tie == some saved
    let close := inputs.filter fun i => next.within r (old.value i) (1/7) tie == some saved
    expand (next.sources r old tie saved) == valid &&
      expand (next.sourcesWithin r old tie saved (1/7)) == close &&
      next.recover? r old tie saved == (if valid.length == 1 then valid.head? else none)

#guard (List.range 9).all fun n => (List.range 9).all fun m =>
  [Rounding.down,.up].all fun tie =>
    inverse (Slider.unit n) (Slider.unit m) unitRange tie &&
      inverse ⟨-1,1/3,n,by decide +kernel⟩ ⟨-1/2,1/4,m,by decide +kernel⟩
        (range (-1/3) (2/3)) tie
