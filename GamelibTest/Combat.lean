import Gamelib.Simulation.Combat

namespace GamelibTest.Combat
open Gamelib Gamelib.Combat

private def swing : Action := ⟨2,3,2,[⟨1,2,by decide⟩,⟨3,5,by decide⟩,⟨6,9,by decide⟩]⟩
private def sample (tick target x : Nat) : Timed Nat (Contact Nat) :=
  ⟨tick,target,⟨1,1,2,2⟩,⟨x,2,1,1⟩⟩

#guard (List.range 9).map (fun t => swing.phase t) ==
  [.startup,.startup,.active,.active,.active,.recovery,.recovery,.done,.done]
#guard (List.range 10).filter swing.canCancel == [1,3,4,6]
#guard swing.phase 2 (some 1) == .done
#guard swing.phase 3 (some 2) == .active
#guard swing.phase 5 (some 6) == .recovery
#guard swing.phase 6 (some 6) == .done
#guard swing.stop (some 8) == 7
#guard (Action.mk 0 0 0 [⟨0,1,by decide⟩]).phase 0 == .done
#guard (Action.mk 0 1 0 []).hits [sample 1 0 2,sample 0 0 2] == [sample 0 0 2]
#guard (Action.mk 1 0 1 []).hits [sample 1 0 2] == []

private def contacts :=
  [sample 4 1 1,sample 2 1 3,sample 1 2 2,sample 2 2 1,sample 2 3 2,
   sample 2 2 2,sample 2 2 1,sample 5 4 2,sample 3 1 2]
#guard swing.hits contacts == [sample 2 2 1,sample 2 3 2,sample 3 1 2]
#guard swing.hits contacts (some 1) == []
#guard swing.hits contacts (some 2) == swing.hits contacts
#guard swing.hits contacts (some 3) == [sample 2 2 1,sample 2 3 2]
#guard swing.hits contacts (some 4) == swing.hits contacts
#guard swing.hits contacts (some 6) == swing.hits contacts
#guard !swing.connects (sample 2 0 3)
#guard !swing.connects (⟨2,0,⟨1,1,2,2⟩,⟨2,2,0,1⟩⟩ : Timed Nat (Contact Nat))
#guard !swing.connects (⟨2,0,⟨1,1,2,2⟩,⟨2,3,1,1⟩⟩ : Timed Nat (Contact Nat))

-- A late sample for an earlier target cannot replace its original hit.
-- A cancellation at tick 3 drops the entire tie at that tick.
private def tied := [sample 4 1 2, sample 3 4 1, sample 2 1 1, sample 3 5 1,
  sample 2 1 2, sample 2 7 1, sample 3 1 1]
#guard swing.hits tied (some 3) == [sample 2 1 1, sample 2 7 1]
#guard swing.hits tied (some 4) == [sample 2 1 1, sample 2 7 1, sample 3 4 1, sample 3 5 1]
#guard swing.hits tied (some 2) != (swing.hits tied).takeWhile (fun x => x.atTime < 2)
example : swing.hits tied (some 3) = (swing.hits tied).takeWhile (fun x => x.atTime < 3) :=
  swing.hits_of_valid_cancel tied (by decide)

private def immediate : Action := ⟨0, 2, 0, [⟨0, 1, by decide⟩]⟩
#guard immediate.hits [sample 0 1 1] == [sample 0 1 1]
#guard immediate.hits [sample 0 1 1] (some 0) == []

-- Visit active ticks in order. Each hurtbox in this sample set is a single grid cell.
private def reference (xs : Timeline Nat (Contact Nat)) (cancel : Option Nat) :=
  let ticks := match cancel with
    | some 1 => []
    | some 3 => [2]
    | some 4 => [2,3]
    | _ => [2,3,4]
  ticks.foldl (fun out t =>
    xs.foldl (fun kept x =>
      if x.atTime == t && x.event.hitbox.contains x.event.hurtbox.origin &&
          !kept.any (fun prev => prev.event.target == x.event.target) then
        kept ++ [x]
      else kept) out) ([] : Timeline Nat (Contact Nat))

private def histories : Nat → List (Timeline Nat (Contact Nat))
  | 0 => [[]]
  | n+1 =>
    let tails := histories n
    [sample 2 1 1,sample 2 1 2,sample 2 2 1,sample 3 2 1,sample 4 1 2,sample 2 1 3].flatMap
      fun x => tails.map (x :: ·)

#guard ((List.range 5).flatMap histories).all fun xs =>
  [none,some 1,some 2,some 3,some 4,some 5].all fun c =>
    swing.hits xs c == reference xs c

#guard ((List.range 5).flatMap histories).all fun xs =>
  let resolved := swing.hits xs
  (List.range 9).all fun t =>
    let kept := if swing.canCancel t then resolved.takeWhile (fun x => x.atTime < t) else resolved
    swing.hits xs (some t) == kept

-- A late legal window must not force another scan of the windows per contact.
private def many : Action := { swing with cancels := List.replicate 10000 ⟨1,2,by decide⟩ ++ [⟨4,5,by decide⟩] }
private def waves := (List.range 50000).map fun i => sample 2 i 2
#guard many.hits (waves ++ waves) (some 4) == waves

end GamelibTest.Combat
