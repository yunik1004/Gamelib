import Gamelib.Time.VoicePlan

namespace GamelibTest.VoicePlan
open Gamelib Gamelib.VoicePool

private def clips : List (Booking Bool Bool) := [
  ⟨false,false,⟨0,10,by decide⟩⟩,
  ⟨true,true,⟨0,1,by decide⟩⟩,
  ⟨true,false,⟨0,3,by decide⟩⟩]

private def scene : Scenario Bool Bool where
  bus := true
  bookings := clips
  limit := 1

private def rank (preferred task : Bool) := if preferred == task then 1 else 0
private def choose (scenes : List (Scenario Bool Bool)) :=
  bestAcross scenes [true,false] rank

#guard choose [] == some (true,0)
#guard bestAcross [scene] [] rank == none
#guard choose [scene] == some (false,1)
#guard choose [{scene with limit := 2}] == some (true,0)
#guard choose [{scene with limit := 0}] == some (true,4)
#guard choose [{scene with minimum := fun _ => 1}] == none
#guard choose [{scene with minimum := fun _ => 2, limit := 2}] == none
#guard choose [{scene with target := fun _ => 4}] == some (false,5)
#guard choose [{scene with
  minimum := fun v => if v.index == 1 then 1 else 0,
  target := fun _ => 0}] == some (true,0)

private def protect (task : Bool) : Scenario Bool Bool :=
  { scene with frequency := 0, minimum := fun v => if v.task == task then 1 else 0 }

#guard choose [scene,protect true] == some (true,3)
#guard choose [protect true,scene,protect false] == none
#guard (scene.prepareScore (rank false)) == some 1
#guard (protect true).prepareScore (rank false) == none

private def silent : Scenario Bool Bool := {scene with bookings := []}

#guard choose (scene :: List.replicate 100000 silent ++ [scene]) == some (false,2)
#guard choose (List.replicate 100000 silent ++ [protect true,protect false]) == none

private def crowded : Scenario Bool Bool :=
  {scene with
    limit := 0, frequency := 3,
    bookings := List.replicate 100000 ⟨true,false,⟨0,2,by decide⟩⟩}

#guard crowded.prepareScore (rank false) == some 600000
#guard crowded.cost (rank false) == 600000

-- Both scenes have simultaneous starts. The higher priority task plays to
-- completion and the other loses its entire booking, even if the winner ends early.
private def check (a b m n : Nat) : Bool :=
  let required := fun (mask : Nat) (v : Voice Bool) =>
    if mask.testBit (if v.task then 1 else 0) then 1 else 0
  let first := {scene with frequency := a, minimum := required m}
  let second := {scene with
    frequency := b, minimum := required n,
    weight := fun v => if v.task then 5 else 1}
  let favorTrue := 3*a + 3*b
  let favorFalse := a + 5*b
  let canTrue := !m.testBit 0 && !n.testBit 0
  let canFalse := !m.testBit 1 && !n.testBit 1
  let expected :=
    if canTrue && (!canFalse || favorTrue ≤ favorFalse) then some (true,favorTrue)
    else if canFalse then some (false,favorFalse) else none
  choose [first,second] == expected && choose [second,first] == expected

#guard (List.range 5).all fun a => (List.range 5).all fun b =>
  (List.range 4).all fun m => (List.range 4).all fun n => check a b m n

end GamelibTest.VoicePlan
