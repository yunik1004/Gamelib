import Gamelib.Time.Spacetime
namespace Gamelib

/-- Signed fixed-point coordinates. The project chooses the unit. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

namespace Vec3
instance : Add Vec3 := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
instance : Sub Vec3 := ⟨fun a b => ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩⟩
@[simp] theorem add_x (a b : Vec3) : (a+b).x = a.x+b.x := rfl
@[simp] theorem add_y (a b : Vec3) : (a+b).y = a.y+b.y := rfl
@[simp] theorem add_z (a b : Vec3) : (a+b).z = a.z+b.z := rfl
def lower (a b : Vec3) : Vec3 := ⟨min a.x b.x,min a.y b.y,min a.z b.z⟩
def upper (a b : Vec3) : Vec3 := ⟨max a.x b.x,max a.y b.y,max a.z b.z⟩
def before (a b : Vec3) : Prop := a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.z ≤ b.z
instance (a b : Vec3) : Decidable (a.before b) := by unfold before; infer_instance
def distanceSq (a b : Vec3) : Nat :=
  let d := a-b
  (d.x*d.x + d.y*d.y + d.z*d.z).toNat
def within (a b : Vec3) (radius : Nat) : Bool := a.distanceSq b ≤ radius*radius
end Vec3

/-- Closed axis-aligned bounds include planar meshes and touching surfaces. -/
structure Box3 where
  lo : Vec3
  hi : Vec3
  deriving DecidableEq, Repr

namespace Box3
def valid (b : Box3) := decide (b.lo.before b.hi)
def contains (b : Box3) (p : Vec3) := decide (b.lo.before p ∧ p.before b.hi)
def encloses (a b : Box3) := b.valid && a.contains b.lo && a.contains b.hi
def size (b : Box3) := b.hi-b.lo
def shift (b : Box3) (d : Vec3) : Box3 := ⟨b.lo+d,b.hi+d⟩
def merge (a b : Box3) : Box3 := ⟨a.lo.lower b.lo,a.hi.upper b.hi⟩
def intersection (a b : Box3) : Box3 := ⟨a.lo.upper b.lo,a.hi.lower b.hi⟩
def touches (a b : Box3) := (a.intersection b).valid
def penetrates (a b : Box3) : Bool :=
  let s := (a.intersection b).size
  s.x > 0 && s.y > 0 && s.z > 0

theorem in_intersection (a b : Box3) (p : Vec3) :
    (a.intersection b).contains p = true ↔ a.contains p ∧ b.contains p := by
  simp only [contains, decide_eq_true_eq]
  simp [intersection,Vec3.before,Vec3.upper,Vec3.lower]
  omega

theorem shift_iff (a : Box3) (d p : Vec3) :
    (a.shift d).contains (p+d) = a.contains p := by
  apply Bool.eq_iff_iff.mpr
  simp only [contains, decide_eq_true_eq]
  simp [shift,Vec3.before]

end Box3

/-- Place a local pivot exactly on a world-space socket. -/
structure Attachment3 where
  localPivot : Vec3
  socket : Vec3
  deriving Repr

def Attachment3.world (a : Attachment3) (p : Vec3) := p - a.localPivot + a.socket
def Attachment3.place (a : Attachment3) (b : Box3) := b.shift (a.socket - a.localPivot)

theorem Attachment3.aligned (a : Attachment3) : a.world a.localPivot = a.socket := by
  obtain ⟨⟨x,y,z⟩,⟨i,j,k⟩⟩ := a
  change Vec3.mk (x-x+i) (y-y+j) (z-z+k) = _
  simp

end Gamelib
