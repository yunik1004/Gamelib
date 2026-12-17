import Gamelib.Interaction.Rhythm.Playability

namespace GamelibTest.Rhythm.Playability
open Gamelib

private def intro : Tempo := {bpm := 120,ticksPerMinute := 480}
private def song := intro.toMap.change 1 240
private def timing (_ : Nat) : InputCue.Timing := {hold := 1,recovery := 2}
private def press (k : Nat) (b : Rat) : BeatCue Nat :=
  .press k (Tempo.around b 0) (Tempo.around b 0)
private def rest (k : Nat) (b : Rat) : BeatCue Nat := .rest k (Tempo.around b 0)

private def blocked (cs : List (BeatCue Nat)) (i : Nat) :=
  match BeatCue.planHeld song timing cs with
  | .error (.blocked row) => row == i
  | _ => false

#guard blocked [press 0 1, rest 1 1, press 0 2] 2
#guard blocked [press 0 1, rest 0 (3/2)] 1
#guard blocked [rest 0 (3/2), press 0 1] 1
#guard blocked [press 0 1, press 0 1, rest 0 1] 1

-- Invalid rows take precedence over timing conflicts in earlier prefixes.
#guard match BeatCue.planHeld song timing [press 0 1,press 0 1,rest 0 (5/4),press 1 (1/8)] with
  | .error (.invalid rows) => rows == [(2,[.noRestTick]),(3,[.noHitTick])]
  | _ => false

#guard (BeatCue.planHeld song timing []).toOption == some []
#guard (BeatCue.planHeld song timing [press 0 1,press 1 1,press 0 (5/2)]).toOption ==
  some [⟨4,0⟩,⟨4,1⟩,⟨7,0⟩]
#guard (BeatCue.planHeld song timing [press 0 1,rest 0 2]).toOption == some [⟨4,0⟩]

private def conflict (cs : List (BeatCue Nat)) :=
  (BeatCue.heldConflict song timing cs).toOption

#guard conflict [] == some none
#guard conflict [press 0 1,press 0 (5/2)] == some none
#guard conflict [press 0 1,rest 1 1,press 0 2,rest 0 1] == some (some [0,2])
#guard conflict [press 0 1,rest 1 1,rest 0 (3/2)] == some (some [0,2])
#guard conflict [rest 0 (3/2),press 0 1] == some (some [0,1])
#guard conflict [press 0 1,press 0 1,rest 0 (5/4)] == none

-- Ticks 4 through 7 fit two presses at distance three, but never three.
private def wide : BeatCue Nat :=
  .press 0 (Tempo.around (7/4) (3/4)) (Tempo.around (7/4) (3/4))
#guard conflict [wide,wide] == some none
#guard conflict [wide,press 1 1,wide,wide,rest 0 1] == some (some [0,2,3])

private def repairs (cs : List (BeatCue Nat)) :=
  (BeatCue.heldRepairs song timing cs).toOption

#guard repairs [] == some none
#guard repairs [wide,wide] == some none
#guard repairs [wide,press 1 1,wide,wide] == some (some [0,2,3])
#guard repairs [press 0 1,press 0 1] == some (some [0,1])
#guard repairs [press 0 1,rest 0 1,rest 0 1] == some (some [0])
#guard repairs [press 0 1,press 0 1,press 1 1,press 1 1] == some (some [])
#guard repairs [press 0 1,press 0 1,rest 0 (5/4)] == none

-- At a single beat, a second press or a press and a rest on one key
-- form a conflict. Two rests on the same key can coexist.
private def compareConflict (code : Nat) :=
  let entries := (List.range 5).map fun i => code / 4^i % 4
  let rows := entries.map fun n => if n < 2 then press n 1 else rest (n-2) 1
  let incompatible := fun a b : Nat => a%2 == b%2 && (a < 2 || b < 2)
  let first := entries.zipIdx.find? fun (b,i) => (entries.take i).any (incompatible b)
  let playable := fun es : List Nat =>
    es.zipIdx.all fun (b,i) => !((es.take i).any (incompatible b))
  let expected := if playable entries then none else
    some ((List.range 5).filter fun i => playable (entries.eraseIdx i))
  repairs rows == some expected &&
  match conflict rows, first with
  | some none, none => true
  | some (some [a,b]), some (n,i) =>
    a < b && b == i && entries[a]?.any (incompatible n)
  | _, _ => false

#guard (List.range 1024).all compareConflict

private def weighted (budget : Nat) (cs : List (BeatCue Nat)) :=
  (BeatCue.repairHeld song timing (· != 1) (fun i => if i == 0 then 3 else 1) budget cs).toOption

#guard weighted 0 [] == some (some [])
#guard weighted 0 [press 0 1,rest 0 (5/4)] == none
#guard weighted 2 [press 0 1,press 0 1] == some none
#guard weighted 3 [press 0 1,press 0 1] == some (some [0])
#guard weighted 2 [press 0 1,press 1 1,rest 0 1,rest 0 1] == some (some [2,3])
#guard weighted 4 [press 0 1,press 0 1,press 1 1,press 1 1] == some (some [0,3])
#guard (BeatCue.repairHeld song timing (fun _ => true) (fun _ => 0) 0
  [wide,wide,wide]).toOption == some (some [2])
#guard (BeatCue.repairHeld song timing (fun _ => false) (fun _ => 0) 10
  [wide,wide,wide]).toOption == some none

-- Leaving the first editable rest conflicts with the locked press.
-- Removing any subset of the other 48 rests cannot fix that branch.
private def many := press 0 1 :: rest 0 1 :: List.replicate 48 (rest 1 1)
#guard (BeatCue.repairHeld song timing (· > 1) (fun _ => 0) 0 many).toOption == some none
#guard (BeatCue.repairHeld song timing (· > 0) (fun _ => 0) 0 many).toOption ==
  some (some [1])
#guard (BeatCue.repairHeld song timing (fun _ => true) (fun _ => 0) 0
  (many.eraseIdx 1)).toOption == some (some [])

-- Invalid charts retain their original diagnostics even if deleting every
-- row is free. Duplicate deletion indices still refer to the original chart.
#guard match BeatCue.repairHeld song timing (fun _ => true) (fun _ => 0) 0
    [press 0 1,press 0 1,rest 0 (5/4),press 1 (1/8)] with
  | .error issues => issues == [(2,[.noRestTick]),(3,[.noHitTick])]
  | .ok _ => false

example {cs : List (BeatCue Nat)} {rows : List (InputCue Nat)}
    (valid : BeatCue.compile song cs = .ok rows) :
    BeatCue.compile song (BeatCue.removeRows cs [2,9,0,2]) =
      .ok (Assignment.removeRows rows [2,9,0,2]) :=
  BeatCue.compile_removeRows song valid _

-- Enumerate deletion masks independently. Row 1 is locked. Each key can
-- have either no presses or exactly one press and no rests.
private def checkCost (code : Nat) :=
  let entries := (List.range 4).map fun i => code / 4^i % 4
  let rows := entries.map fun n => if n < 2 then press n 1 else rest (n-2) 1
  let options := (List.range 16).filterMap fun mask =>
    let ids := (List.range 4).filter fun i => mask.testBit i
    let kept := entries.zipIdx.filterMap fun (n,i) => if mask.testBit i then none else some n
    let valid := [0,1].all fun k => kept.count k == 0 ||
      (kept.count k == 1 && kept.count (k+2) == 0)
    let price := ids.length + if mask.testBit 0 then 2 else 0
    if !mask.testBit 1 && valid && price ≤ 4 then some (ids,price) else none
  match weighted 4 rows with
  | none => false
  | some none => options.isEmpty
  | some (some ids) => options.any fun (js,p) =>
      ids == js && options.all fun (_,q) => p ≤ q

#guard (List.range 256).all checkCost

end GamelibTest.Rhythm.Playability
