import Gamelib.Interaction.DragDrop

open Gamelib Gamelib.DragDrop
namespace DragDropTest

def box (i x : Nat) : Widget Nat Nat Unit Unit :=
  { id := i, frame := ⟨x,0,10,10⟩, handle := fun _ _ => none }

def panel : Panel Nat Nat Unit Unit :=
  ⟨⟨0,0,30,10⟩,[{ box 0 0 with visible := fun s => s != 3 },
    box 1 10,box 2 20,{ box 3 15 with enabled := fun _ => false }]⟩

def rules : Policy Nat Nat Nat where
  draggable s i := i == 0 && s != 4
  drop _ _ target point := if target == 0 then none else some point.1

def game : System Nat Nat Nat :=
  ⟨0,fun s x => if x == 11 then none else some ⟨s+1,[s,x]⟩⟩

def held : Option (Capture Nat Nat) := some ⟨1,0,(4,5),(100,100)⟩
def release (s x : Nat) := step panel rules game s held 1 (.release (x,0))
#guard (release 0 10).outcome == .committed 10
#guard (release 0 11).outcome == .rejected 11
#guard (release 0 15).outcome == .invalid
#guard (release 0 24).outcome == .invalid
#guard (release 0 25).outcome == .committed 25
#guard (release 0 30).outcome == .invalid
#guard (release 0 9).outcome == .invalid
#guard (release 3 10).outcome == .invalid
#guard (release 4 10).outcome == .invalid
#guard (step panel rules game 0 held 2 .cancel).held == held
#guard (step panel rules game 0 held 1 .cancel).held == none
#guard (step panel rules game 0 held 2 (.release (10,0))).outcome == .ignored
#guard (step panel rules game 0 held 1 (.press (3,4))).held == held
#guard (step panel rules game 0 held 1 (.move (1,0))).held.map
  (fun c => c.preview (0,0)) == some (-3,-5)

def inputs : List (Nat × Phase) :=
  [(1,.press (4,5)),(1,.move (100,100)),(2,.release (10,0)),(1,.release (11,0)),
   (1,.release (10,0)),(2,.press (0,0)),(2,.cancel),(2,.release (25,0)),
   (1,.press (0,0)),(1,.release (25,0)),(2,.press (0,0)),(2,.release (10,0))]
#guard actions panel rules game 0 none inputs == [25,10]
#guard ((controller panel rules game).replay inputs).map
  (fun r => (r.state,r.signals)) == some ((2,none),[0,25,1,10])

end DragDropTest
