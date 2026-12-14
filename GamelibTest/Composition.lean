import Gamelib

namespace GamelibTest.Composition
open Gamelib

private structure Route where
  id : Nat
  cost : Nat
  arrival : Nat
  stops : Nat

private def choose (deadline : Nat) (routes : List Route) :=
  let feasible := routes.filter (·.arrival ≤ deadline)
  let keys := [ascending Route.cost, ascending Route.arrival,
    ascending Route.stops, ascending Route.id]
  (feasible.mergeSort (preferBy keys)).head?.map Route.id

private def options : List Route :=
  [⟨0,1,11,0⟩,⟨1,9,5,0⟩,⟨2,3,10,0⟩,⟨3,3,9,2⟩,⟨5,3,9,1⟩,⟨4,3,9,1⟩]
#guard choose 10 options == some 4
#guard choose 10 options.reverse == some 4
#guard choose 11 options == some 0
#guard choose 4 options == none

-- The one-step route costs nine. Two steps cost three.
private def roads : Gamelib.System Nat Nat Nat := ⟨0,fun s a =>
  match s,a with
  | 0,2 => some ⟨2,[9]⟩
  | 0,1 => some ⟨1,[1]⟩
  | 1,2 => some ⟨2,[2]⟩
  | _,_ => none⟩
#guard roads.plan [1,2] 2 2 == some [2]
#guard (roads.replay [1,2]).map (·.signals.sum) == some 3

private def frames : Grid := { first := ⟨0,0,96,64⟩, columns := 4 }
private def sheet := Zones.grid [0,1,2,3,6] frames id (18,44)
#guard sheet.valid ⟨0,0,384,128⟩
#guard sheet.anchor 6 == (210,108)
#guard !sheet.valid ⟨0,0,384,64⟩
#guard !(Zones.grid [0] frames id (96,44)).valid ⟨0,0,384,128⟩

private def changeForm : Gate Nat :=
  { required := [0,1,2], alternatives := [[3],[4]] }
#guard changeForm.opened [0,1,2,4]
#guard !changeForm.opened [0,1,2]
#guard !changeForm.opened [0,2,3,4]

private def transfer : Exchange Bool := ⟨[(true,100)],[]⟩
#guard (transfer.settle (fun _ => 180)).map (· true) == some 80
#guard (transfer.settle (fun personal => if personal then 99 else 500)).isNone

private def enter (position speed : Nat) :=
  (Window.mk 1620 1650 (by decide)).active position && speed < 80
#guard enter 1620 79 && !enter 1650 79 && !enter 1630 80

private def halls : Network Nat := ⟨fun s => if s == 0 then [1] else []⟩
#guard (perceive halls 1 [⟨"b",0,1⟩,⟨"a",0,1⟩]).map (·.id) == some "a"
#guard (perceive halls 1 [⟨"a",0,0⟩]).isNone

-- Shared evidence suffices for independent deadlines.
private def answer : Response Bool :=
  ⟨(· == false),fun _ e => e,⟨0,2,by decide⟩⟩
private def events : Timeline Nat Bool := [⟨0,false⟩,⟨1,false⟩,⟨2,true⟩]
#guard answer.answered 2 events ⟨0,false⟩ && answer.answered 2 events ⟨1,false⟩
#guard !answer.answered 1 events ⟨0,false⟩

-- Unchanged track membership carries no information about playback position.
private def music : Presentation Bool Unit Unit Nat where
  catalog := ⟨[(0,[()])]⟩
  active := fun _ => [⟨(),0⟩]
#guard music.expected false () true == []
#guard music.expected true () false == []

private def left : Box3 := ⟨⟨0,0,0⟩,⟨1,1,1⟩⟩
private def right := left.shift ⟨1,0,0⟩
#guard left.touches right && !left.penetrates right

-- Distinct origins do not guarantee that two pieces occupy disjoint cells.
private def placements := allocations (fun i : Nat => [i]) [0,1]
private def occupied (xs : List (Nat × Nat)) := xs.flatMap fun (_,x) => [x,x+1]
#guard placements.length == 1
#guard placements.any fun xs => !(occupied xs).Nodup
#guard !(during ⟨0,10,by decide⟩ id [⟨2,false⟩])
#guard during ⟨0,10,by decide⟩ id [⟨10,true⟩]

end GamelibTest.Composition
