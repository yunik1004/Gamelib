import Gamelib.Physics.Motion

namespace Gamelib.Motion

structure Contact where
  normal : Point
  depth : Nat
  deriving Repr, DecidableEq

def Contact.offset (c : Contact) (margin : Nat := 0) : Point :=
  (c.normal.1 * (c.depth + margin : Nat), c.normal.2 * (c.depth + margin : Nat))

def Contact.inward (c : Contact) (relative : Point) : Bool :=
  c.normal.1 * relative.1 + c.normal.2 * relative.2 < 0

/-- Minimum axial displacement of a out of b. Break ties on x, then positive direction. -/
def Body.contact (a b : Body) : Option Contact :=
  let dx := a.center.1 - b.center.1
  let dy := a.center.2 - b.center.2
  let x := a.box.halfX + b.box.halfX - dx.natAbs
  let y := a.box.halfY + b.box.halfY - dy.natAbs
  if !overlaps a.box a.center b.box b.center then none
  else if x ≤ y then some ⟨(if dx < 0 then -1 else 1,0),x⟩
  else some ⟨(0,if dy < 0 then -1 else 1),y⟩

def Body.separate (a b : Body) (margin : Nat := 0) : Body :=
  match a.contact b with
  | none => a
  | some hit =>
    let d := hit.offset margin
    { a with center := (a.center.1 + d.1, a.center.2 + d.2) }

theorem Body.separated (a b : Body) (margin : Nat) :
    overlaps a.box (a.separate b margin).center b.box b.center = false := by
  unfold separate
  cases eq : a.contact b with
  | none =>
    unfold contact at eq
    dsimp only at eq
    split at eq
    · rename_i h
      simpa using h
    · split at eq <;> contradiction
  | some c =>
    unfold contact at eq
    dsimp only at eq
    split at eq
    · contradiction
    · split at eq <;> cases eq <;> simp [Contact.offset,overlaps] <;> split <;> omega

end Gamelib.Motion
