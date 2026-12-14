import Gamelib.Presentation.Representation
namespace Gamelib

abbrev Point2 := Nat × Nat

/-- Include the top and left edges and exclude the bottom and right edges. -/
structure Rect where
  x : Nat
  y : Nat
  width : Nat
  height : Nat
  deriving Repr, DecidableEq

namespace Rect
def contains (r : Rect) (p : Point2) : Bool :=
  decide (r.x ≤ p.1 ∧ p.1 < r.x + r.width ∧ r.y ≤ p.2 ∧ p.2 < r.y + r.height)

def fits (outer inner : Rect) : Bool :=
  inner.width > 0 && inner.height > 0 &&
  outer.x ≤ inner.x && inner.x + inner.width ≤ outer.x + outer.width &&
  outer.y ≤ inner.y && inner.y + inner.height ≤ outer.y + outer.height

def overlaps (a b : Rect) : Bool :=
  max a.x b.x < min (a.x+a.width) (b.x+b.width) &&
  max a.y b.y < min (a.y+a.height) (b.y+b.height)

def offset (r : Rect) (p : Point2) : Point2 := (r.x+p.1,r.y+p.2)
def center (r : Rect) := r.offset (r.width/2,r.height/2)

theorem shared {a b : Rect} {p : Point2} (ha : a.contains p) (hb : b.contains p) :
    a.overlaps b := by
  simp [contains,overlaps] at *
  omega

theorem contained {a b : Rect} {p : Point2} (h : a.fits b) (hp : b.contains p) :
    a.contains p := by
  simp [fits,contains] at *
  omega
end Rect

structure Grid where
  first : Rect
  columns : Nat
  positive : columns > 0 := by decide
  gap : Point2 := (0,0)

def Grid.cell (g : Grid) (index : Nat) : Rect :=
  let r := g.first
  { r with
    x := r.x + index % g.columns * (r.width + g.gap.1)
    y := r.y + index / g.columns * (r.height + g.gap.2) }

structure Zones (Id : Type) where
  ids : List Id
  area : Id → Rect
  anchor : Id → Point2

namespace Zones
variable {I : Type} (z : Zones I)

def grid (ids : List I) (g : Grid) (index : I → Nat) (pivot : Point2) : Zones I :=
  ⟨ids,fun i => g.cell (index i),fun i => (g.cell (index i)).offset pivot⟩

def indexed [DecidableEq I] (ids : List I) (g : Grid) (pivot : Point2) : Zones I :=
  grid ids g (fun i => ids.idxOf i) pivot

def layout : Layout I Point2 := ⟨z.ids,fun i p => (z.area i).contains p⟩
def hit (p : Point2) := z.ids.find? fun i => (z.area i).contains p
def snap (p : Point2) := (z.hit p).map z.anchor

def valid [DecidableEq I] (viewport : Rect) : Bool :=
  z.ids.Nodup && z.ids.all fun i =>
    viewport.fits (z.area i) && (z.area i).contains (z.anchor i) &&
    z.ids.all fun j => i == j || !(z.area i).overlaps (z.area j)

theorem unique [DecidableEq I] {viewport : Rect} (h : z.valid viewport)
    {a b : I} (ha : a ∈ z.ids) (hb : b ∈ z.ids) {p : Point2}
    (pa : z.layout.bounds a p) (pb : z.layout.bounds b p) : a = b := by
  have shared := Rect.shared (a := z.area a) (b := z.area b) (p := p) pa pb
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simpa [shared] using (h.2 a ha).2 b hb

theorem within [DecidableEq I] {viewport : Rect} (h : z.valid viewport) :
    z.layout.contained (fun p => viewport.contains p) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  intro i hi p hp
  exact Rect.contained (h.2 i hi).1.1 hp
end Zones
end Gamelib
