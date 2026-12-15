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

/-- Split around the intersection, retaining only positive-area pieces. -/
def subtract (r b : Rect) : List Rect :=
  let pieces := if r.overlaps b then
    let x := max r.x b.x
    let y := max r.y b.y
    let u := min (r.x+r.width) (b.x+b.width)
    let v := min (r.y+r.height) (b.y+b.height)
    [Rect.mk r.x r.y r.width (y-r.y),⟨r.x,v,r.width,r.y+r.height-v⟩,
      ⟨r.x,y,x-r.x,v-y⟩,⟨u,y,r.x+r.width-u,v-y⟩]
  else [r]
  pieces.filter fun a => 0 < a.width && 0 < a.height

theorem subtract_iff (r b : Rect) (p : Point2) :
    (∃ a ∈ r.subtract b, a.contains p) ↔ r.contains p ∧ ¬b.contains p := by
  have keep (xs : List Rect) :
      (∃ a ∈ xs.filter (fun a => 0 < a.width && 0 < a.height), a.contains p) ↔
      ∃ a ∈ xs, a.contains p := by
    simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨a,⟨m,_⟩,h⟩
      exact ⟨a,m,h⟩
    · rintro ⟨a,m,h⟩
      exact ⟨a,⟨m,by simp [contains] at h; omega⟩,h⟩
  unfold subtract
  rw [keep]
  split
  · simp [contains,overlaps] at *
    omega
  · rename_i disjoint
    simp only [List.mem_singleton,exists_eq_left]
    exact ⟨fun h => ⟨h,fun hb => disjoint (shared h hb)⟩,And.left⟩

/-- Remove a union of rectangles before expanding any remaining grid points. -/
def uncovered (r : Rect) (blocks : List Rect) :=
  blocks.foldr (fun b pieces => pieces.flatMap (·.subtract b))
    (if r.width = 0 ∨ r.height = 0 then [] else [r])

theorem uncovered_iff (r : Rect) (blocks : List Rect) (p : Point2) :
    (∃ a ∈ r.uncovered blocks, a.contains p) ↔
      r.contains p ∧ ∀ b ∈ blocks, ¬b.contains p := by
  induction blocks with
  | nil => unfold uncovered; split <;> simp [contains] <;> omega
  | cons b bs ih =>
    rw [uncovered,List.foldr_cons]
    change (∃ a ∈ (r.uncovered bs).flatMap (·.subtract b), a.contains p) ↔ _
    simp only [List.mem_flatMap,List.forall_mem_cons]
    constructor
    · rintro ⟨a,⟨c,m,inC⟩,hit⟩
      obtain ⟨hc,hb⟩ := (subtract_iff c b p).mp ⟨a,inC,hit⟩
      exact ⟨(ih.mp ⟨c,m,hc⟩).1,hb,(ih.mp ⟨c,m,hc⟩).2⟩
    · rintro ⟨h,hb,hs⟩
      obtain ⟨c,m,hc⟩ := ih.mpr ⟨h,hs⟩
      obtain ⟨a,inC,hit⟩ := (subtract_iff c b p).mpr ⟨hc,hb⟩
      exact ⟨a,⟨c,m,inC⟩,hit⟩

def points (r : Rect) : List Point2 :=
  (List.range' r.y r.height).flatMap fun y => (List.range' r.x r.width).map (·,y)

theorem mem_points (r : Rect) (p : Point2) : p ∈ r.points ↔ r.contains p := by
  obtain ⟨x,y⟩ := p
  simp [points,List.mem_flatMap,contains,and_assoc,and_left_comm,and_comm]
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
