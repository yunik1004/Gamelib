import Gamelib.Time.TimeTrial.Step

namespace GamelibTest.TimeTrialStep
open Gamelib

private def track : TimeTrial Nat := { gates := [1,2], laps := 2 }
private def start := track.start
private def done : TimeTrial.State Nat := ⟨[],0,[4,6]⟩

private def log : Timeline Nat (TimeTrial.Mark Nat) :=
  [⟨0,.gate 2⟩,⟨2,.gate 1⟩,⟨4,.finish⟩,⟨6,.gate 2⟩,⟨6,.finish⟩,
   ⟨6,.gate 1⟩,⟨9,.gate 2⟩,⟨10,.finish⟩,⟨12,.finish⟩]

#guard start.advance 0 [] == some start
#guard start.advance 7 [] == some { start with current := 7 }
#guard start.advance 12 log == some done
#guard start.advance 8 (log.take 6) == some ⟨[.gate 2,.finish],2,[6]⟩
#guard start.advance 6 (log.take 5) == some ⟨[.gate 1,.gate 2,.finish],0,[6]⟩
#guard start.advance 0 [⟨0,.gate 1⟩,⟨0,.gate 2⟩,⟨0,.finish⟩] ==
  some ⟨[.gate 1,.gate 2,.finish],0,[0]⟩
#guard start.advance 0 [⟨0,.finish⟩,⟨0,.gate 1⟩,⟨0,.gate 2⟩] ==
  some ⟨[.finish,.gate 1,.gate 2,.finish],0,[]⟩
#guard done.advance 20 [⟨3,.gate 1⟩] == some done
#guard (start.advance 12 log).any fun s =>
  let score : TimeTrial.Result := ⟨⟨some 5,some 9⟩,s.lapTimes⟩
  s.elapsed == 10 && score.laps == [6,4] && score.updated == ⟨some 4,some 9⟩

-- Validate the entire input, even events after the final lap.
#guard (start.advance 5 [⟨4,.gate 1⟩,⟨3,.gate 2⟩]).isNone
#guard (start.advance 11 log).isNone
#guard (start.advance 12 (log ++ [⟨11,.finish⟩])).isNone
#guard (done.advance 0 [⟨1,.finish⟩]).isNone

-- Split at every tick, including between hits that share the split tick.
#guard (List.range 13).all fun tick =>
  (List.range (log.length+1)).all fun n =>
    let left := log.take n
    let right := log.drop n
    if left.all (·.atTime ≤ tick) && right.all (tick ≤ ·.atTime) then
      let shifted := right.map fun e => { e with atTime := e.atTime - tick }
      ((start.advance tick left).bind (·.advance (12-tick) shifted)) == some done
    else true

private def hits : List (Crossing.Trigger (TimeTrial.Mark Nat)) :=
  [⟨.finish,-3,1,1⟩,⟨.gate 2,-3,1,0⟩,⟨.gate 1,-1,3,2⟩]

private def tickOf (t : Rat) := (8*t).floor.toNat

#guard start.sweep 8 tickOf .reach hits == some ⟨[.gate 1,.gate 2,.finish],2,[6]⟩
#guard start.sweep 8 tickOf .reach hits (some (3/4)) ==
  some ⟨[.gate 2,.finish,.gate 1,.gate 2,.finish],8,[]⟩
#guard start.sweep 3 tickOf .reach hits (some (3/4)) ==
  some ⟨[.gate 2,.finish,.gate 1,.gate 2,.finish],3,[]⟩
#guard (start.sweep 3 tickOf .reach hits).isNone
#guard (start.sweep 8 (fun t => 8 - tickOf t) .reach hits).isNone
#guard start.sweep 0 (fun _ => 0) .reach hits ==
  some ⟨[.gate 1,.gate 2,.finish],0,[0]⟩

#guard start.sweep 8 tickOf .exceed [⟨.gate 1,0,1,0⟩,⟨.gate 2,-1,0,0⟩] ==
  some ⟨[.gate 2,.finish,.gate 1,.gate 2,.finish],8,[]⟩

-- Flooring the fractional tick can create ties but cannot reverse two hits.
example {G : Type} [DecidableEq G] (s : TimeTrial.State G) (n : Nat)
    (mode : Crossing) (triggers : List (Crossing.Trigger (TimeTrial.Mark G))) (cut : Option Rat) :
    (s.sweep n (fun t => (n*t).floor.toNat) mode triggers cut).isSome := by
  apply s.sweep_isSome
  · intro a b _ le _
    exact Int.toNat_le_toNat (Rat.floor_monotone (Rat.mul_le_mul_of_nonneg_left le Rat.natCast_nonneg))
  · simp [← Rat.intCast_natCast,Rat.floor_intCast]

end GamelibTest.TimeTrialStep
