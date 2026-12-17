import Gamelib.Verification.Disclosure

namespace GamelibTest.Disclosure
open Gamelib.Disclosure

-- The event is public. Its subject is disclosed once, at the meeting.
private def permit (week target : Nat) := if week == 4 then some target else none
private def cue (week target : Nat) := if week < 3 then 0 else target
private def recap (week target : Nat) := if week < 4 then 0 else target

#guard firstLeak? permit cue [1,1,2] [1,2,3,4,5] == some ⟨[1,2],3,1,2⟩
#guard firstLeak? permit recap [1,2] [1,2,3,4,5] == none
#guard firstLeak? permit recap [1,2] [1,2,3,5] == some ⟨[1,2,3],5,1,2⟩
#guard firstLeak? permit cue [1,2] [4,3] == none
#guard firstLeak? permit cue [1,2] [1,1,3] == some ⟨[1,1],3,1,2⟩
#guard firstLeak? permit cue [1,2] [] == none
#guard firstLeak? permit cue [] [3] == none
#guard firstLeak? permit cue [1] [3] == none

-- Two scenarios, three checkpoints and every binary policy and output.
private def bit (mask t s : Nat) := mask.testBit (2*t+s)
private def compare (policy display : Nat) :=
  let times := [0,1,2]
  let expected := times.find? fun t =>
    bit display t 0 != bit display t 1 &&
      (List.range (t+1)).all fun u => bit policy u 0 == bit policy u 1
  (firstLeak? (bit policy) (bit display) [0,1] times).map Leak.step == expected

#guard (List.range 64).all fun p => (List.range 64).all (compare p)

private def guests := ["Ada","Bo","Cy","Di"]
private def clue (t : Nat) (s : String) :=
  if t == 1 then s == "Ada" || s == "Bo" else s == "Ada" || s == "Cy"

#guard possible clue id guests [1] "Ada" == ["Ada","Bo"]
#guard possible clue id guests [2] "Ada" == ["Ada","Cy"]
#guard possible clue id guests [1,2] "Ada" == ["Ada"]
#guard firstBelow? clue id guests [1,2] 2 == some (2,"Ada")
#guard firstBelow? clue id guests [1,1,2] 2 == some (3,"Ada")
#guard firstBelow? clue id guests [1,2] 3 == some (1,"Ada")
#guard firstBelow? clue id guests [1,2] 5 == some (0,"Ada")
#guard firstBelow? clue id guests [1,2] 1 == none
#guard firstBelow? clue id guests [1,2] 0 == none
#guard firstBelow? clue id [] [1,2] 3 == none
#guard firstBelow? clue id guests [] 4 == none
#guard firstBelow? clue id guests [] 5 == some (0,"Ada")

-- Scenarios 0 and 2 have the same secret. Repeated copies give no extra alternatives.
#guard firstBelow? (fun _ : Nat => fun s : Nat => s % 2) (· % 2) [0,0,1,2] [1] 2 == some (1,0)
#guard possible (fun _ : Nat => fun s : Nat => s % 2) (· % 2) [0,0,1,2] [1] 0 == [0]

private def checkThreshold (mask minimum : Nat) :=
  let scenarios := [0,1,2]
  let observed := fun t s => mask.testBit (3*t+s)
  let expected := (List.range 4).findSome? fun n =>
    let fewer := fun s => (scenarios.countP fun x =>
      (List.range n).all fun t => observed t x == observed t s) < minimum
    (scenarios.find? (fun s => decide (fewer s))).map (n,·)
  firstBelow? observed id scenarios [0,1,2] minimum == expected

#guard (List.range 512).all fun m => (List.range 5).all (checkThreshold m)

open Gamelib
private def prior : Distribution Nat := ⟨[(0,1),(1,1),(2,7),(3,7),(4,0)],by decide⟩
private def clues (t s : Nat) : Bool := s + t ≤ 3
private def identityOf (s : Nat) := s % 2
private def odds (steps : List Nat) (s : Nat) :=
  (posterior clues identityOf prior steps s).map fun d => d.probability (· == 0)

#guard odds [] 0 == some (1/2)
#guard odds [1] 0 == some (8/9)
#guard odds [1,2] 0 == some (1/2)
#guard odds [0] 4 == none
#guard posteriorProbability? clues identityOf prior [0] 4 (· == 0) == none
#guard posteriorProbability? clues identityOf prior [1,1] 3 (· == 0) == some 0
#guard posteriorProbability? clues identityOf prior [] 0 (· == 0) == some (1/2)

-- The secret can be a function. A single event needs no equality on secrets.
#guard posteriorProbability? clues (fun s n => s + n) prior [1] 0 (fun f => f 0 % 2 == 0)
  == some (8/9)
#guard firstRisk? clues identityOf prior [1,2] 0 (3/4) == some (1,.above 0 (8/9))
#guard firstRisk? clues identityOf prior [1,2] 0 (8/9) == none
#guard firstRisk? clues identityOf prior [1,2,3] 0 (8/9) == some (3,.above 0 1)
#guard firstRisk? clues identityOf prior [0] 4 (1/2) == some (1,.impossible)
#guard firstRisk? clues identityOf prior [] 0 (1/3) == some (0,.above 0 (1/2))
#guard firstRisk? clues identityOf prior [] 0 (1/2) == none

-- Compare the posterior against all sixteen equally likely tickets.
private def compareOdds (mask s : Nat) :=
  let see := fun (_ : Unit) (x : Nat) => mask.testBit x
  let kept := ((List.range 16).filterMap prior.draw?).filter fun x => see () x == see () s
  let hits := kept.countP fun x => identityOf x == 0
  let expected := if kept.isEmpty then none else some ((hits : Rat) / kept.length)
  ((posterior see identityOf prior [()] s).map fun d => d.probability (· == 0)) == expected &&
    posteriorProbability? see identityOf prior [()] s (· == 0) == expected

#guard (List.range 32).all fun m => (List.range 5).all (compareOdds m)

-- Route 0 stays within the inclusive cap. Route 3 identifies the guest immediately.
#guard firstExposure? clues identityOf prior [1,2] (8/9) == some (1,⟨3,1,1⟩)
#guard firstExposure? clues identityOf prior [1,2] (3/4) == some (1,⟨0,0,8/9⟩)
#guard firstExposure? clues identityOf prior [] (1/3) == some (0,⟨0,0,1/2⟩)
#guard firstExposure? clues identityOf prior [1,2,3] 1 == none
#guard firstExposure? clues identityOf prior [0] (1/2) == none

private def repeated : Distribution Nat :=
  ⟨[(8,0),(0,1),(1,2),(0,1),(2,2),(3,2)],by decide⟩
#guard firstExposure? (fun (_ : Unit) x => x == 3) identityOf repeated [()] (2/3) ==
  some (1,⟨3,1,1⟩)

-- Compare grouped histories with checking every supported route separately.
private def comparePaths (m n : Nat) (limit : Rat) :=
  let see := fun (mask x : Nat) => mask.testBit x
  let expected := (List.range 3).findSome? fun k =>
    ([0,1,2,3] : List Nat).findSome? fun s =>
      match firstRisk? see identityOf prior ([m,n].take k) s limit with
      | some (i,.above h p) => some (i,Exposure.mk s h p)
      | _ => none
  firstExposure? see identityOf prior [m,n] limit == expected

#guard (List.range 16).all fun m => (List.range 16).all fun n =>
  ([1/2,3/4,8/9] : List Rat).all (comparePaths m n)
end GamelibTest.Disclosure
