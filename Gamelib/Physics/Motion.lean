namespace Gamelib.Motion

abbrev Point := Int × Int
structure Box where
  halfX : Nat
  halfY : Nat
  deriving Repr

structure Body where
  box : Box
  center : Point

def Box.hasArea (b : Box) : Bool := b.halfX > 0 && b.halfY > 0

/-- Contact requires positive intersection area. Edges and empty boxes do not collide. -/
def overlaps (a : Box) (p : Point) (b : Box) (q : Point) : Bool :=
  a.hasArea && b.hasArea &&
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
    let facing := if p == w.pos then w.horizontal else alongX
    ⟨p, if p == q then qs else q::qs, facing⟩

theorem Walker.stationary_facing (w : Walker) (stride : Nat)
    (h : (w.step stride).pos = w.pos) : (w.step stride).horizontal = w.horizontal := by
  cases w with
  | mk p remaining facing =>
    cases remaining with
    | nil => rfl
    | cons q qs =>
      simp only [step] at h ⊢
      simp only [h, beq_self_eq_true, ite_true]
end Gamelib.Motion
