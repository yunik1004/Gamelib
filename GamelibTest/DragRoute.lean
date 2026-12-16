import Gamelib.Interaction.DragRoute

open Gamelib Gamelib.DragDrop
namespace DragRouteTest

def box (i x : Nat) : Widget Nat Nat Unit Unit :=
  { id := i, frame := ⟨x,0,8,8⟩, handle := fun _ _ => none }

-- The first placement moves the slot. The second reveals a badge over the return target.
def panel : Panel Nat Nat Unit Unit :=
  ⟨⟨0,0,40,8⟩,[box 0 0,{ box 1 8 with visible := fun s => s == 0 },
    { box 2 16 with visible := fun s => s != 0 },box 3 24,
    { box 4 28 with visible := fun s => s == 2, enabled := fun _ => false }]⟩

def grab (_ : Nat) (i : Nat) := i == 0
def drop (_ : Nat) (_ target : Nat) :=
  if target == 0 then none else some (if target == 3 then 0 else 1)
def rules := Policy.byTarget grab drop
def edges := some (Cuts.byTarget grab drop)
def game : System Nat Nat Nat :=
  ⟨0,fun s a => if a > 1 then none else some ⟨if a == 0 then 0 else min 2 (s+1),[s,a]⟩⟩

def place : Request Nat Nat := ⟨0,1,(8,8),(8,8)⟩
def reset : Request Nat Nat := ⟨0,0,(8,8),(8,8)⟩
def small := { reset with dropSize := (4,8) }
def required (_ : Nat) := some reset
def search := findIssue panel rules game edges

#guard search [reset,place] required 1 == .cutoff
#guard search [reset,place] required 2 == .found [place,place]
#guard search [reset] required 4 == .unreachable
#guard search [place,small] (fun _ => some small) 3 == .unreachable
#guard search [place] (fun s => if s == 2 then none else required s) 3 == .unreachable
#guard search [place] (fun _ => some { place with action := 2 }) 0 == .found []
#guard search [place] (fun _ => some { place with source := 1 }) 0 == .found []
#guard issue panel rules game edges required 2 == some .noDrop
#guard issue panel rules game edges required 1 == none
#guard ((gestures panel rules game edges).replay [place,place,reset]).isNone
#guard findIssue panel rules game none [place] required 2 == .found [place,place]

def recorded := (gestures panel rules game edges).replay [place,place]
#guard recorded.map (·.signals) == some
  [((),.press (4,4)),((),.release (12,4)),((),.press (4,4)),((),.release (20,4))]
#guard (recorded.bind fun recd => (controller panel rules game).replay recd.signals).map
  (fun c => (c.state,c.signals)) == some ((2,none),[0,1,1,1])

end DragRouteTest
