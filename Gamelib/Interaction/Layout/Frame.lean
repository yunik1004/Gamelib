import Gamelib.Interaction.Interface

namespace Gamelib

/-- Edge distances in the same units as the viewport. -/
structure Insets where
  left : Nat := 0
  top : Nat := 0
  right : Nat := 0
  bottom : Nat := 0
  deriving Repr, DecidableEq

/-- Return the interior only when both axes retain at least one pixel. -/
def Rect.inset (r : Rect) (m : Insets) : Option Rect :=
  if m.left + m.right < r.width ∧ m.top + m.bottom < r.height then
    some ⟨r.x + m.left, r.y + m.top, r.width - m.left - m.right, r.height - m.top - m.bottom⟩
  else none

theorem Rect.inset_contains (r : Rect) (m : Insets) (p : Point2) :
    (∃ s, r.inset m = some s ∧ s.contains p) ↔
      r.x + m.left ≤ p.1 ∧ p.1 + m.right < r.x + r.width ∧
      r.y + m.top ≤ p.2 ∧ p.2 + m.bottom < r.y + r.height := by
  unfold inset
  split <;> simp [contains] <;> omega

theorem Rect.inset_fits {r s : Rect} {m : Insets} (h : r.inset m = some s) : r.fits s := by
  unfold inset at h
  split at h
  · cases h
    simp [fits]
    omega
  · contradiction

/-- Fixed sizes count pixels. Centering leaves an odd spare pixel on the trailing side. -/
inductive AxisLayout where
  | fill
  | leading (size : Nat)
  | center (size : Nat)
  | trailing (size : Nat)
  deriving Repr, DecidableEq

namespace AxisLayout

def minimum : AxisLayout → Nat
  | .fill => 1
  | .leading n | .center n | .trailing n => n

private def span (available : Nat) : AxisLayout → Nat × Nat
  | .fill => (0,available)
  | .leading n => (0,n)
  | .center n => ((available-n)/2,n)
  | .trailing n => (available-n,n)

private theorem span_bounds (a : AxisLayout) (n : Nat)
    (pos : 0 < a.minimum) (le : a.minimum ≤ n) :
    0 < (a.span n).2 ∧ (a.span n).1 + (a.span n).2 ≤ n := by
  cases a <;> simp [minimum,span] at * <;> omega

end AxisLayout

structure FrameSpec where
  horizontal : AxisLayout := .fill
  vertical : AxisLayout := .fill
  margins : Insets := {}
  deriving Repr, DecidableEq

namespace FrameSpec

variable (f : FrameSpec)

/-- Zero fixed sizes make the specification impossible on every viewport. -/
def minimum : Option Point2 :=
  if 0 < f.horizontal.minimum ∧ 0 < f.vertical.minimum then
    some (f.margins.left + f.horizontal.minimum + f.margins.right,
          f.margins.top + f.vertical.minimum + f.margins.bottom)
  else none

/-- Place a frame relative to its parent's origin. Never shrink a fixed size. -/
def place (r : Rect) : Option Rect := do
  let s ← r.inset f.margins
  guard (0 < f.horizontal.minimum && f.horizontal.minimum ≤ s.width &&
         0 < f.vertical.minimum && f.vertical.minimum ≤ s.height)
  let x := f.horizontal.span s.width
  let y := f.vertical.span s.height
  return ⟨s.x + x.1,s.y + y.1,x.2,y.2⟩

theorem place_iff (r : Rect) :
    (f.place r).isSome ↔ ∃ size, f.minimum = some size ∧ size.1 ≤ r.width ∧ size.2 ≤ r.height := by
  unfold place minimum Rect.inset
  split <;> split <;> simp [guard] <;> try omega
  split <;> simp [failure] <;> omega

theorem place_fits {r b : Rect} (h : f.place r = some b) :
    ∃ s, r.inset f.margins = some s ∧ s.fits b := by
  unfold place at h
  cases hs : r.inset f.margins with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s,rfl,?_⟩
    simp [hs,guard] at h
    split at h
    · rename_i ok
      obtain ⟨⟨⟨px,lx⟩,py⟩,ly⟩ := ok
      have bx := f.horizontal.span_bounds s.width px lx
      have bys := f.vertical.span_bounds s.height py ly
      simp at h
      subst b
      simp [Rect.fits]
      omega
    · contradiction

end FrameSpec

/-- List visible widgets that cross a protected edge, including disabled widgets.
An empty interior rejects every visible widget. -/
def Panel.outsideSafe {I C K A : Type} (p : Panel I C K A) (ctx : C) (m : Insets) : List I :=
  let safe := p.viewport.inset m
  ((p.shown ctx).filter fun w => !(safe.any (·.fits w.frame))).map Widget.id

theorem Panel.mem_outsideSafe {I C K A : Type} (p : Panel I C K A) (ctx : C)
    (m : Insets) (id : I) :
    id ∈ p.outsideSafe ctx m ↔ ∃ w ∈ p.widgets, w.visible ctx ∧ w.id = id ∧
      ¬∃ s, p.viewport.inset m = some s ∧ s.fits w.frame := by
  unfold outsideSafe
  cases p.viewport.inset m <;> simp [shown,and_assoc,and_comm,and_left_comm]

end Gamelib
