import Gamelib.Presentation.Merge

namespace GamelibTest.Merge
open Gamelib

private def item (id : Nat) (value := 0) (links : List (Mount Nat Nat) := []) :
    Part Nat Nat Nat := ⟨⟨id,"",value⟩,links⟩
private def matchesValue (n : Nat) (a : Asset Nat Nat) := a.content == n
private def base : Assembly Nat Nat Nat := [item 1,item 2]
private def run (l r : Assembly Nat Nat Nat) := base.mergeChanges l r matchesValue []
private def left : Assembly Nat Nat Nat := [item 1 5 [⟨1,2⟩],item 2]
private def right : Assembly Nat Nat Nat := [⟨⟨1,"new",0⟩,[⟨2,3⟩]⟩,item 2,item 3]
private def both : Assembly Nat Nat Nat := [⟨⟨1,"new",5⟩,[⟨1,2⟩,⟨2,3⟩]⟩,item 2,item 3]
#guard (run left right).toOption == some both
#guard (run [item 2,item 1] [item 1 4,item 2]).toOption == some [item 2,item 1 4]
#guard (run [item 2] [item 1,item 2 8]).toOption == some [item 2 8]
#guard (run (base ++ [item 3]) (base ++ [item 4])).toOption == some (base ++ [item 3,item 4])

private def error? {α β : Type} : Except α β → Option α
  | .error e => some e
  | .ok _ => none

#guard error? (run left [item 2]) == some (.conflicts [.part 1])
#guard error? (run [item 2] left) == some (.conflicts [.part 1])
#guard error? (run (base ++ [item 3]) (base ++ [item 3 7])) == some (.conflicts [.part 3])
#guard error? (run left [item 1 6 [⟨1,3⟩],item 2,item 3]) ==
  some (.conflicts [.content 1,.slot 1 1])
#guard error? (run right [⟨⟨1,"old",5⟩,[]⟩,item 2]) == some (.conflicts [.intent 1])
#guard error? (run left [item 1,item 2 0 [⟨1,1⟩]]) ==
  some (.rejected [.invalid (.cycle [1,2,1])])
#guard error? (run left [item 1]) == some (.rejected [.invalid (.missing 1 1 2)])
#guard error? (base.mergeChanges left right matchesValue [⟨1,[2],[9],none⟩]) ==
  some (.rejected [.atPath 1 [2] (.rejected 3 9)])
private def bad : Assembly Nat Nat Nat := [item 1,item 1]
#guard error? (bad.mergeChanges base base matchesValue []) == some (.invalidBase [.duplicate 1])
#guard error? (run bad base) == some (.invalidLeft [.duplicate 1])
#guard error? (run base bad) == some (.invalidRight [.duplicate 1])

-- Zero means vacant. Digits one and two point to the two leaves.
private def link (s d : Nat) : List (Mount Nat Nat) := if d == 0 then [] else [⟨s,d+1⟩]
private def layout (n : Nat) : Assembly Nat Nat Nat :=
  [item 1 (n/9) (link 0 (n%3) ++ link 1 (n/3%3)),item 2,item 3]

private def expected (b l r : Nat) : Option Nat :=
  if l == r || r == b then some l else if l == b then some r else none

private def check (b l r : Nat) : Bool :=
  let result := (layout b).mergeChanges (layout l) (layout r) matchesValue []
  let x := expected (b%3) (l%3) (r%3)
  let y := expected (b/3%3) (l/3%3) (r/3%3)
  let z := expected (b/9) (l/9) (r/9)
  match x,y,z,result with
  | some i,some j,some k,.ok out =>
    out.child 1 0 == (link 0 i).head?.map Mount.child &&
    out.child 1 1 == (link 1 j).head?.map Mount.child &&
    out.needs 1 [] (· == k) && out.length == 3
  | some _,some _,some _,_ => false
  | _,_,_,.error (.conflicts (_ :: _)) => true
  | _,_,_,_ => false

example : ((List.range 18).all fun b => (List.range 18).all fun l =>
    (List.range 18).all (check b l)) = true := by native_decide

-- The resolver receives the ID and values in base, left, right order.
private def resolveValue (id b l r : Nat) : Option Nat :=
  if (id,b,l,r) == (1,0,5,6) then some 11 else none
private def six : Assembly Nat Nat Nat := [item 1 6,item 2]
#guard (base.mergeChangesWith left six resolveValue matchesValue []).toOption ==
  some [item 1 11 [⟨1,2⟩],item 2]
#guard error? (base.mergeChangesWith six left resolveValue matchesValue []) ==
  some (.conflicts [.content 1])
#guard error? (base.mergeChangesWith left six resolveValue matchesValue [⟨1,[],[5],none⟩]) ==
  some (.rejected [.atPath 1 [] (.rejected 1 5)])
private def always (_ _ _ _ : Nat) := some 999
#guard (base.mergeChangesWith left [item 1 5,item 2] always matchesValue []).toOption == some left
#guard (base.mergeChangesWith six [item 1 0 [⟨1,2⟩],item 2] always matchesValue []).toOption ==
  some [item 1 6 [⟨1,2⟩],item 2]
#guard error? (base.mergeChangesWith left [item 2] always matchesValue []) ==
  some (.conflicts [.part 1])
#guard error? (base.mergeChangesWith left [item 1 6 [⟨1,3⟩],item 2,item 3]
    always matchesValue []) == some (.conflicts [.slot 1 1])

private abbrev Look := Visual Nat Nat Nat
private abbrev Sound := Audio Nat Nat Nat
private def single {D : Type} (d : D) : Assembly Nat Nat D := [⟨⟨1,"",d⟩,[]⟩]
private def look (n : Nat) : Look := ⟨n%3,n/3%3,n/9⟩
private def sound (n : Nat) : Sound := ⟨n%3,n/3%3,n/9⟩

private def checkFields (b l r : Nat) : Bool :=
  let target := do
    let x ← expected (b%3) (l%3) (r%3)
    let y ← expected (b/3%3) (l/3%3) (r/3%3)
    let z ← expected (b/9) (l/9) (r/9)
    return x + 3*y + 9*z
  let visuals := (single (look b)).mergeChangesWith (single (look l)) (single (look r))
    (fun _ => Visual.mergeFields?) VisualRule.accepts []
  let sounds := (single (sound b)).mergeChangesWith (single (sound l)) (single (sound r))
    (fun _ => Audio.mergeFields?) (fun (_ : Unit) _ => true) []
  visuals.toOption == target.map (single ∘ look) &&
    sounds.toOption == target.map (single ∘ sound)

example : ((List.range 27).all fun b => (List.range 27).all fun l =>
    (List.range 27).all (checkFields b l)) = true := by native_decide

end GamelibTest.Merge
