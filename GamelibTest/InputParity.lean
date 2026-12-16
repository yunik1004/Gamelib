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

-- Only clicks can open the dialog. Closing it restores the second button.
private def dialog : Panel Nat Bool Unit Bool where
  viewport := ⟨0,0,6,1⟩
  widgets := [0,1,2].map fun i =>
    {id := i,frame := ⟨2*i,0,2,1⟩,visible := fun s => i != 2 || s,
     handle := fun _ _ => some (i == 1)}
private def toggle : Gamelib.System Bool Bool Nat :=
  ⟨false,fun s a => if a == s then none else some ⟨a,if a then [1,2] else [3]⟩⟩
private def modal : FocusPlan Nat Bool String Bool where
  moves _ := []
  activate s _ k := if s && k == "close" then some false else none
  inScope s i := !s || i == 2
  restore _ _ _ after := if after then 2 else 1
private abbrev Event := PanelInput String Unit
private def openBox : Event := .click (atX 2)
private def play (inputs : List Event) := do
  let ui ← (dialog.mixedController toggle modal 0).toOption
  let out ← ui.replay inputs
  return (out.state,out.signals)

#guard play [] == some ((false,0),[])
#guard play [openBox,.key "close",openBox,.click (atX 5)] == some ((false,1),[1,2,3,1,2,3])
#guard play [openBox,.click (atX 0)] == none
#guard ((dialog.binding.controller toggle id).step true (atX 0)).isSome
#guard play [.click (atX 0)] == none
#guard play [.click (atX 6)] == none
#guard play [openBox,.key "unknown"] == none
#guard dialog.mixedController toggle modal 2 matches .error (.unavailable 2)
#guard {dialog with widgets := dialog.widgets ++ dialog.widgets}.mixedController toggle modal 0
  matches .error .invalidPanel
#guard (dialog.mixedStep toggle {modal with restore := fun _ i _ _ => i} (false,0) openBox).isNone
#guard ((layout false).mixedStep game {plan with restore := fun _ i _ _ => i}
  ((),0) (.click (atX 3))).map (·.state.2) == some 1

-- An overlay consumes the click even if it has no active handler.
private def cover (enabled : Bool) : Panel Nat Bool Unit Bool :=
  {dialog with widgets := dialog.widgets ++
    [{id := 3,frame := ⟨2,0,1,1⟩,enabled := fun _ => enabled,
      handle := fun _ _ => if enabled then none else some true}]}
#guard ((cover false).mixedStep toggle modal (false,0) openBox).isNone
#guard ((cover true).mixedStep toggle modal (false,0) openBox).isNone
#guard ((cover false).mixedStep toggle modal (false,0) (.click (atX 3))).isSome

private def requirements (s : Bool) (_ : Nat) :=
  if s then [("close",atX 4)] else []
private def faulty := {modal with activate := fun s _ _ => if s then some true else none}
private def search (f : FocusPlan Nat Bool String Bool) (inputs : List Event) (depth : Nat) :=
  (dialog.mixedController toggle f 0).toOption.map fun ui =>
    ui.findStateIssue (dialog.firstInputMismatch toggle f requirements) inputs depth

#guard search modal [openBox,.key "close"] 2 == some .unreachable
#guard search faulty [.key "close"] 1 == some .unreachable
#guard search faulty [openBox] 0 == some .cutoff
#guard search faulty [openBox] 1 == some (.found [openBox] (true,2)
  ⟨"close",atX 4,.error .rejected,.activate 2 false ()⟩)

end GamelibTest.InputParity
