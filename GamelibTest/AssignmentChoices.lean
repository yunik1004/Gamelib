import Gamelib.Verification.Assignment.Choices.Validation

namespace GamelibTest.AssignmentChoices
open Gamelib.Assignment

-- Items need no equality instance. Only slot values are compared.
private def propose (slots : List Nat) :=
  choiceIssues (fun a b => decide (a.2 ≤ b.2)) (fun f => [f 0,f 1])
    (fun e => decide (e.2 ≤ 1)) [id,Nat.succ,id,Nat.succ] slots

#guard propose [1,1] == [.count 4 2]
#guard propose [2,2,0,0] == [.unavailable 0,.rejected 1,.unavailable 3]
#guard propose [1,1,0,1] == [.incompatible 0 2,.incompatible 1 2]
#guard propose [0,1,1,1] == []

-- Check all directed Boolean compatibility tables on four identical items.
private def agrees (mask word : Nat) :=
  let slots := (List.range 4).map word.testBit
  let pairs := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let expected := pairs.filterMap fun (i,j) =>
    if mask.testBit (2 * (word.testBit i).toNat + (word.testBit j).toNat)
    then none else some (ChoiceIssue.incompatible i j)
  let rel := fun a b : Unit × Bool => mask.testBit (2 * a.2.toNat + b.2.toNat)
  let options := fun _ : Unit => [true,false]
  let items := List.replicate 4 ()
  choiceIssues rel options (fun _ => true) items slots == expected &&
    firstChoiceIssue? rel options (fun _ => true) items slots == expected.head? &&
    checkChoices rel options (fun _ => true) items slots == expected.isEmpty

#guard (List.range 16).all fun mask => (List.range 16).all (agrees mask)

private def first (items slots : List Nat) :=
  firstChoiceIssue? (fun a b => a.1 != b.1) (fun _ => [0,1])
    (fun e => e.2 == 0) items slots

#guard first [] [] == none
#guard first [0,0] [2] == some (.count 2 1)
#guard first [0,0,1] [0,0,2] == some (.unavailable 2)
#guard first [0,0,1] [0,1,2] == some (.rejected 1)
#guard first [0,1,2,2] [0,0,0,0] == some (.incompatible 2 3)
#guard first [0,1,2,3] [0,0,0,0] == none

-- Enumerating all conflicts here would produce 4,999,950,000 entries.
#guard let xs := List.replicate 100000 0
       first xs xs == some (.incompatible 0 1)

end GamelibTest.AssignmentChoices
