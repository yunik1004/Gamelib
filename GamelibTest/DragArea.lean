import Gamelib.Interaction.DragArea

open Gamelib Gamelib.DragDrop
namespace DragAreaTest

def box (i x width : Nat) : Widget Nat Bool Unit Unit :=
  { id := i, frame := ⟨x,0,width,3⟩, handle := fun _ _ => none }

def layout (n x width : Nat) : Panel Nat Bool Unit Unit :=
  ⟨⟨0,0,n+n,3⟩,[box 0 0 n,box 1 n n,{ box 2 x width with enabled := fun _ => false }]⟩

def grab (_ : Bool) (id : Nat) := id == 0
def place (_ : Bool) (_ target : Nat) := if target == 1 then some 7 else none
def rules := Policy.byTarget grab place
def game : System Bool Nat Unit :=
  ⟨false,fun full _ => if full then none else some ⟨true,[]⟩⟩

def check (p : Panel Nat Bool Unit Unit) (a b : Point2) :=
  findAreas p rules game false 0 7 a b (some (Cuts.byTarget grab place))

#guard check (layout 5 3 4) (3,3) (3,3) matches .ok ⟨⟨0,0,3,3⟩,⟨7,0,3,3⟩⟩
#guard check (layout 5 3 4) (4,3) (3,3) matches .error .noGrab
#guard check (layout 5 3 4) (3,3) (4,3) matches .error .noDrop
#guard check (layout 5 3 4) (0,1) (3,3) matches .error .noGrab
#guard check (layout 5 3 4) (1,1) (3,0) matches .error .noDrop
#guard findAreas (layout 5 0 10) rules game true 0 7 (1,1) (1,1) matches .error .rejected
#guard check (layout (10^12) (10^12-1) 2) (10^12-1,3) (10^12-1,3) matches .ok _

def zone : Rect := ⟨7,1,2,2⟩
def precise : Policy Nat Bool Nat :=
  ⟨grab,fun s i j p => if zone.contains p then place s i j else none⟩
def cuts : Cuts precise :=
  ⟨[zone],fun _ _ _ _ _ eq => by simp [precise,eq zone (by simp)]⟩

#guard findAreas (layout 5 0 1) precise game false 0 7 (4,3) (2,2) matches
  .ok ⟨_,⟨7,1,2,2⟩⟩
#guard findAreas (layout 5 0 1) precise game false 0 7 (4,3) (2,2) (some cuts) matches
  .ok ⟨_,⟨7,1,2,2⟩⟩
#guard findAreas (layout 5 8 1) precise game false 0 7 (4,3) (2,2) matches .error .noDrop

-- Enumerate candidate rectangle origins and replay all pairs inside both rectangles.
def brute (p : Panel Nat Bool Unit Unit) (a b : Point2) : Bool :=
  let candidates := fun size : Point2 => (p.viewport.points.map fun pt =>
    Rect.mk pt.1 pt.2 size.1 size.2).filter p.viewport.fits
  (candidates a).any fun g => (candidates b).any fun d =>
    g.points.all fun u => d.points.all fun v =>
      actions p rules game false none [((),.press u),((),.release v)] == [7]

#guard (List.range 6).all fun x => (List.range 4).all fun w =>
  let p := layout 3 x w
  [(1,1),(2,1),(3,3)].all fun a => [(1,1),(2,1),(3,3)].all fun b =>
    let expected := brute p a b
    (check p a b).toOption.isSome == expected &&
      (findAreas p rules game false 0 7 a b).toOption.isSome == expected

end DragAreaTest
