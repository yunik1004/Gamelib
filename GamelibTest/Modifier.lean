import Gamelib.Core.Modifier

namespace GamelibTest.Modifier
open Gamelib Gamelib.Modifier

#guard run 8 [.add 4,.multiply (3/10)] == 18/5
#guard run 8 [.multiply (3/10),.add 4] == 32/5
#guard run (-3/2) [.round .down] == -2
#guard run (-3/2) [.round .up] == -1
#guard run 0 [.set 9,.atMost 7,.add 2] == 9
#guard run 0 [.set 9,.add 2,.atMost 7] == 7
#guard run 3 [.multiply (-2),.atLeast (-4)] == -4

#guard Rounding.down.apply (-5/3) == -2
#guard Rounding.up.apply (-5/3) == -1
#guard Rounding.down.scale (-5/6) 2 == -2
#guard runGroups 4 id [[.add 1],[],[.multiply (-1/2),.round .up]] == -2
#guard runGroups 4 id ([] : List (List Gamelib.Modifier)) == 4

private def tuning : Tuning := ⟨"cost","points",-10,3,4⟩
private def choices : List (Stage Nat) :=
  [[⟨1,[]⟩,⟨2,[.add 2]⟩],[⟨3,[.multiply (-2)]⟩,⟨4,[.add (-1)]⟩]]

#guard tuning.validWith choices
#guard !({tuning with minimum := -9}).validWith choices
#guard !({tuning with maximum := 3}).validWith choices
#guard !({tuning with initial := 8}).validWith [[Choice.mk 1 [.set 0]]]
#guard !tuning.validWith (choices ++ [[]])
#guard (bounds 3 ([] :: choices)).isNone
#guard (bounds 3 (choices ++ [[]])).isNone
#guard (bounds 3 ([] : List (Stage Nat))).map (·.low.value) == some 3
#guard match bounds 3 choices with
  | none => false
  | some b => b.low.trace.map (fun x => (x.1.id,x.2)) == [(2,5),(3,-10)] &&
    b.high.trace.map (fun x => (x.1.id,x.2)) == [(2,5),(4,4)]

private def change (i : Nat) : Gamelib.Modifier :=
  match i%8 with
  | 0 => .add (1/3)
  | 1 => .multiply (-3/2)
  | 2 => .multiply 0
  | 3 => .atLeast 1
  | 4 => .atMost (-1)
  | 5 => .round .up
  | 6 => .round .down
  | _ => .set (-5/3)

private def compareAll (i : Nat) : Bool :=
  let stage := fun n => [Choice.mk 0 [],Choice.mk 1 [change n,change (n+1)]]
  let stages := [stage i,stage (i/8),stage (i/64)]
  let all := outcomes (3/2) stages
  match bounds (3/2) stages with
  | none => false
  | some b =>
    all.contains b.low && all.contains b.high &&
    all.all (fun r => b.low.value ≤ r.value && r.value ≤ b.high.value) &&
    [b.low,b.high].all fun r =>
      r.trace.length == 3 && run (3/2) (r.trace.flatMap (·.1.changes)) == r.value

#guard (List.range 512).all compareAll

-- This table has 2^1000 paths.
#guard match bounds 0 (List.replicate 1000 [Choice.mk 0 [],Choice.mk 1 [.add 1]]) with
  | none => false
  | some b => b.low.value == 0 && b.high.value == 1000 && b.high.trace.length == 1000

-- Only the intermediate first-stage value unlocks the second-stage multiplier.
private def gated : Policy Bool Nat where
  initial := false
  next unlocked c := match c.id with
    | 1 => some true
    | 3 => if unlocked then some false else none
    | _ => some unlocked
  accept := (!·)

private def unlocks : List (Stage Nat) :=
  [[⟨0,[.set 0]⟩,⟨1,[.set 5]⟩,⟨2,[.set 10]⟩],[⟨3,[.multiply 10]⟩,⟨4,[]⟩]]

#guard match gated.bounds 0 unlocks with
  | none => false
  | some b => b.low.value == 0 && b.high.value == 50 &&
    b.high.trace.map (·.1.id) == [1,3] && gated.finish? b.high == some false
#guard (gated.outcomes 0 unlocks).length == 3
#guard (gated.bounds 0 [[⟨1,[]⟩]]).isNone
#guard (gated.bounds 0 [[⟨3,[]⟩]]).isNone
#guard (gated.bounds 0 [[],[]]).isNone
#guard (gated.bounds 0 []).isSome
#guard !tuning.validUnder gated [[⟨1,[]⟩]]
#guard !tuning.validUnder gated unlocks
#guard ({tuning with maximum := 50}).validUnder gated unlocks

private def budgeted (i : Nat) : Bool :=
  let stage := fun n => [Choice.mk 0 [],Choice.mk 1 [change n],Choice.mk 2 [change (n+1)]]
  let stages := [stage i,stage (i/8),stage (i/64)]
  let cap := i/512
  let policy := Policy.budget cap (fun c : Choice Nat => c.id)
  let all := (outcomes 3 stages).filter fun r => (r.trace.map (·.1.id)).sum ≤ cap
  match policy.bounds 3 stages with
  | none => false
  | some b =>
    all.contains b.low && all.contains b.high &&
    all.all (fun r => b.low.value ≤ r.value && r.value ≤ b.high.value) &&
    tuning.validUnder policy stages ==
      all.all (fun r => tuning.minimum ≤ r.value && r.value ≤ tuning.maximum)

#guard (List.range 3584).all budgeted

private def limited := Policy.budget 3 (fun c : Choice Nat => c.id)
#guard match limited.bounds 0 (List.replicate 1000 [⟨0,[]⟩,⟨1,[.add 1]⟩]) with
  | none => false
  | some b => b.low.value == 0 && b.high.value == 3 &&
    limited.finish? b.high == some 0 && limited.finish? b.low == some 3

end GamelibTest.Modifier
