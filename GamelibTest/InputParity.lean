import Gamelib.Verification.InputParity

namespace GamelibTest.InputParity
open Gamelib

-- Both actions give identical feedback and return to the first widget.
private def game : Gamelib.System Unit Bool Nat := ⟨(),fun _ _ => some ⟨(),[4,2]⟩⟩
private def layout (swap : Bool) : Panel Nat Unit Unit Bool where
  viewport := ⟨0,0,4,1⟩
  widgets := [0,1].map fun i =>
    {id := i,frame := ⟨2*i,0,2,1⟩,handle := fun _ _ => some (i == 1 && !swap)}

private def plan : FocusPlan Nat Unit String Bool where
  moves _ := [⟨0,"next",1⟩]
  activate _ i k := if k == "ok" then some (i == 1) else none
  restore _ _ _ _ := 0

private def atX (x : Nat) : Input Unit Unit Point2 := ⟨(),(),(x,0)⟩
private def pairs (_ : Unit) (i : Nat) := [("ok",atX (2*i)),("ok",atX (2*i+1))]
private def audit (swap : Bool) (depth : Nat) :=
  ((layout swap).diagnoseInputMismatch game plan pairs 0 ["next"] depth).toOption

#guard audit false 1 == some .unreachable
#guard audit true 0 == some .cutoff
#guard audit true 1 == some (.found ["next"] ((),1)
  ⟨"ok",atX 2,.activate true 0,.activate 1 false ()⟩)
#guard (layout true).diagnoseInputMismatch game plan pairs 2 [] 0 matches .error (.unavailable 2)
#guard (layout true).firstInputMismatch game plan
    (fun _ _ => [("ok",atX 0),("ok",atX 2),("next",atX 1)]) ((),0) ==
  some ⟨"ok",atX 2,.activate false 0,.activate 1 false ()⟩
#guard (layout false).firstInputMismatch game plan (fun _ _ => [("next",atX 0)]) ((),0) ==
  some ⟨"next",atX 0,.move 1,.activate 0 false ()⟩
#guard (layout false).firstInputMismatch game plan (fun _ _ => [("ok",atX 4)]) ((),0) ==
  some ⟨"ok",atX 4,.activate false 0,.miss⟩
#guard (layout false).firstInputMismatch (E := Nat) {game with step := fun _ _ => none} plan pairs ((),0) ==
  some ⟨"ok",atX 0,.error .rejected,.rejected 0 false⟩

-- Enumerate independent bindings, enabled actions, focus, click coordinates
-- and restore destinations. Out-of-range restores invalidate the key.
private def compare : Bool := Id.run do
  for kb in [:4] do
    for mouse in [:4] do
      for allowedMask in [:4] do
        for restore in [:3] do
          let g : Gamelib.System Unit Bool Nat := {game with
            step := fun _ a =>
              if allowedMask.testBit a.toNat then some ⟨(),[4,2]⟩ else none}
          let p : Panel Nat Unit Unit Bool := {layout false with widgets := (layout false).widgets.map fun w =>
            {w with handle := fun _ _ => some (mouse.testBit w.id)}}
          let f : FocusPlan Nat Unit String Bool := {plan with
            activate := fun _ i _ => some (kb.testBit i)
            restore := fun _ _ _ _ => restore}
          for i in [:2] do
            for x in [:5] do
              let a := kb.testBit i
              let want := x / 2 == i && a == mouse.testBit i &&
                allowedMask.testBit a.toNat && restore < 2
              let actual := p.firstInputMismatch g f (fun _ _ => [("ok",atX x)]) ((),i)
              if actual.isNone != want then return false
  return true

#guard compare
end GamelibTest.InputParity
