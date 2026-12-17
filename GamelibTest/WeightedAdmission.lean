import Gamelib.Time.WeightedAdmission

namespace GamelibTest.WeightedAdmission
open Gamelib

private abbrev Cue := Booking Bool Int
private def score (b : Cue) := b.task
private def cues : List Cue :=
  [⟨true,8,{start := 0, stop := 2}⟩,⟨true,4,{start := 1, stop := 3}⟩,
   ⟨true,4,{start := 2, stop := 4}⟩,⟨true,8,{start := 3, stop := 5}⟩,
   ⟨true,1,{start := 0, stop := 5}⟩,⟨false,100,{start := 0, stop := 2}⟩,
   ⟨true,-2,{start := 5, stop := 6}⟩,⟨true,0,{start := 6, stop := 7}⟩]

private def plan (n : Nat) := Booking.scheduleWithin score n true cues
#guard (plan 0).entries.isEmpty
#guard (plan 1).score == 16
#guard (plan 2).score == 24
#guard (plan 2).entries.map (·.slot.start) == [0,1,2,3]
#guard (Booking.channels true (plan 2).entries).length == 2
#guard (plan 3).score == 25
#guard (plan 3).entries.length == 5
#guard (Booking.scheduleWithin score 2 false cues).score == 100
#guard (Booking.scheduleWithin score 1 true []).entries.isEmpty

#guard (Booking.scheduleWithin (fun _ => 1) 3 true cues).score == 7
#guard (Booking.scheduleWithin (fun _ => 1) 3 false cues).score == 1

example : (plan 1).score = (Booking.schedule score true cues).score :=
  Booking.scheduleWithin_one_score score true cues

example : (plan 2).score ≤ (plan 3).score :=
  Booking.scheduleWithin_score_mono score true cues (by decide)

private def windows : List Window :=
  [{start := 0, stop := 1},{start := 0, stop := 2},{start := 0, stop := 3},
   {start := 1, stop := 2},{start := 1, stop := 3},{start := 2, stop := 3}]

private def check (n : Nat) :=
  let xs := (List.range 4).map fun i =>
    let code := n / 6^i % 6
    let w := windows[code]?.getD {start := 0,stop := 1}
    Booking.mk true (Int.ofNat ((n+i*3)%9) - 1) w
  let subsets := (List.range 16).map fun mask =>
    (xs.zipIdx.filter fun (_,i) => mask.testBit i).map Prod.fst
  let fits := fun k (ys : List Cue) =>
    (List.range 3).all fun t => (ys.filter fun b => b.slot.start ≤ t && t < b.slot.stop).length ≤ k
  [0,1,2,3].all fun k =>
    let chosen := Booking.scheduleWithin score k true xs
    let best := ((subsets.filter (fits k)).map fun ys => (ys.map score).sum).foldl max 0
    let byCount := Window.select Booking.slot k xs
    let unit := Booking.scheduleWithin (fun _ => 1) k true xs
    (k != 1 || chosen.score == (Booking.schedule score true xs).score) &&
      unit.score == Int.ofNat byCount.length &&
      (k == 0 || (Booking.scheduleWithin score (k-1) true xs).score ≤ chosen.score) &&
      chosen.score == best && chosen.score == (chosen.entries.map score).sum &&
      fits k chosen.entries && (Booking.channels true chosen.entries).length ≤ k

#guard (List.range 1296).all check

private def same := List.replicate 300 (Booking.mk true (3 : Int) {start := 1,stop := 10^15})
#guard (Booking.scheduleWithin score 3 true same).score == 9
#guard (Booking.scheduleWithin score 300 true same).entries.length == 300

-- Adjacent bursts touch at their endpoints. Each admits scores 25 through 32.
private def burst (offset : Nat) : List Cue :=
  (List.range 32).map fun i =>
    Booking.mk true (Int.ofNat (i+1)) ⟨offset+i,offset+i+33,by omega⟩

private def bursts := (List.range 100).flatMap fun i => burst (64*i)
#guard (Booking.scheduleWithin score 8 true bursts).score == 22800
#guard (Booking.scheduleWithin score 8 true bursts).entries.length == 800

end GamelibTest.WeightedAdmission
