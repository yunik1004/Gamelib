import Gamelib.Space.Zoom.Projection
import Gamelib.Physics.Motion

/-! Check subject windows and fixed panels at one screen displacement. -/

namespace Gamelib.CameraShake
open Motion
open CameraRig

variable {Id : Type} (shot : Shot) (targets : List (Target Id)) (panels : List Rect)

/-- Apply a pixel offset after zoom, preserving fractional and negative edges. -/
def shifted (d : Point) (world : Rect) : ScreenBox :=
  let b := shot.projectBox world
  ⟨b.left + d.1,b.top + d.2,b.right + d.1,b.bottom + d.2⟩

def Inside (b : ScreenBox) (w : Rect) : Prop :=
  w.x ≤ b.left ∧ b.left < b.right ∧ b.right ≤ (w.x : Rat) + w.width ∧
  w.y ≤ b.top ∧ b.top < b.bottom ∧ b.bottom ≤ (w.y : Rat) + w.height

inductive Issue (Id : Type) where
  | outside (target : Target Id)
  | covered (target : Target Id) (panel : Rect)
  deriving Repr, DecidableEq

private instance (b : ScreenBox) (w : Rect) : Decidable (Inside b w) := by
  unfold Inside
  infer_instance

private instance (a b : ScreenBox) : Decidable (a.Overlaps b) := by
  unfold ScreenBox.Overlaps
  infer_instance

/-- Check each assigned window and every fixed panel at one displacement. -/
def issues (d : Point) : List (Issue Id) :=
  targets.flatMap fun target =>
    let b := shifted shot d target.world
    (if Inside b target.window then [] else [Issue.outside target]) ++
      (panels.filter fun panel => decide (b.Overlaps (.ofRect panel))).map (.covered target)

theorem mem_outside (d : Point) (target : Target Id) :
    .outside target ∈ issues shot targets panels d ↔
      target ∈ targets ∧ ¬Inside (shifted shot d target.world) target.window := by
  simp [issues,List.mem_flatMap,List.mem_map]

theorem mem_covered (d : Point) (target : Target Id) (panel : Rect) :
    .covered target panel ∈ issues shot targets panels d ↔
      target ∈ targets ∧ panel ∈ panels ∧
      (shifted shot d target.world).Overlaps (.ofRect panel) := by
  simp [issues,List.mem_flatMap,List.mem_map]

def Clear (d : Point) : Prop :=
  ∀ target ∈ targets, Inside (shifted shot d target.world) target.window ∧
    ∀ panel ∈ panels, ¬(shifted shot d target.world).Overlaps (.ofRect panel)

theorem issues_empty_iff (d : Point) :
    issues shot targets panels d = [] ↔ Clear shot targets panels d := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h target ht
    exact ⟨Classical.byContradiction fun bad => h _ ((mem_outside shot targets panels d target).mpr ⟨ht,bad⟩),
      fun panel hp hit => h _ ((mem_covered shot targets panels d target panel).mpr ⟨ht,hp,hit⟩)⟩
  · rintro clear (target | ⟨target,panel⟩) h
    · obtain ⟨ht,bad⟩ := (mem_outside ..).mp h
      exact bad (clear target ht).1
    · obtain ⟨ht,hp,hit⟩ := (mem_covered ..).mp h
      exact (clear target ht).2 panel hp hit

/-- Stop at the first subject outside its window or behind a panel. -/
def isClear (d : Point) : Bool :=
  targets.all fun target =>
    let b := shifted shot d target.world
    decide (Inside b target.window) &&
      panels.all fun panel => !decide (b.Overlaps (.ofRect panel))

theorem isClear_iff (d : Point) :
    isClear shot targets panels d ↔ Clear shot targets panels d := by
  simp [isClear,Clear]

theorem isClear_eq (d : Point) :
    isClear shot targets panels d = (issues shot targets panels d).isEmpty := by
  apply Bool.eq_iff_iff.mpr
  rw [isClear_iff,List.isEmpty_iff,issues_empty_iff]

end Gamelib.CameraShake
