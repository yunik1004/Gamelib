import Gamelib.Core.Foundation
namespace Gamelib.Motion

abbrev Point := Int × Int
structure Box where
  halfX : Nat
  halfY : Nat
  deriving Repr

def overlaps (a : Box) (p : Point) (b : Box) (q : Point) : Bool :=
  (p.1-q.1).natAbs < a.halfX+b.halfX && (p.2-q.2).natAbs < a.halfY+b.halfY

def approach (x goal : Int) (stride : Nat) :=
  if x < goal then min goal (x + stride) else max goal (x - stride)

theorem no_overshoot (x goal : Int) (stride : Nat) :
    min x goal ≤ approach x goal stride ∧ approach x goal stride ≤ max x goal := by
  unfold approach
  split <;> omega

/-- Waypoints use orthogonal segments. Unused motion expires on arrival. -/
structure Walker where
  pos : Point
  pending : List Point
  horizontal : Bool := true
  deriving Repr

def Walker.step (w : Walker) (stride : Nat) : Walker :=
  match w.pending with
  | [] => w
  | q::qs =>
    let alongX := w.pos.1 != q.1
    let p := if alongX then (approach w.pos.1 q.1 stride,w.pos.2)
             else (w.pos.1,approach w.pos.2 q.2 stride)
    ⟨p, if p == q then qs else q::qs, alongX⟩
end Gamelib.Motion
