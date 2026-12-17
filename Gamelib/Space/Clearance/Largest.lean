import Gamelib.Core.Threshold.Witness
import Gamelib.Space.Clearance.Patch

namespace Gamelib.Rect

def scaledSize (base : Point2) (n : Nat) : Point2 := (n * base.1, n * base.2)

/-- The largest positive integral multiple of the supplied dimensions. -/
def LargestSpec (base : Point2) (valid : Point2 → Rect → Prop) : Option (Nat × Rect) → Prop
  | none => ∀ k, 0 < k → ∀ area, ¬ valid (scaledSize base k) area
  | some (n,area) => 0 < n ∧ valid (scaledSize base n) area ∧
      ∀ k, 0 < k → ∀ other, valid (scaledSize base k) other → k ≤ n

/-- Relaxing a patch requirement cannot reduce the largest feasible scale.
A failed search counts as scale zero. -/
theorem LargestSpec.scale_le {base : Point2} {strict loose : Point2 → Rect → Prop}
    {a b : Option (Nat × Rect)} (ha : LargestSpec base strict a)
    (hb : LargestSpec base loose b) (relax : ∀ size area, strict size area → loose size area) :
    (a.map Prod.fst).getD 0 ≤ (b.map Prod.fst).getD 0 := by
  cases a with
  | none => exact Nat.zero_le _
  | some a =>
    cases b with
    | none => exact False.elim (hb a.1 ha.1 a.2 (relax _ _ ha.2.1))
    | some b => exact hb.2.2 a.1 ha.1 a.2 (relax _ _ ha.2.1)

private def scaleLimit (view : Rect) (base : Point2) :=
  min (view.width / base.1) (view.height / base.2)

/-- Search positive integer scales with a custom fixed-size patch finder.
For each size it must return a patch if one exists for the same point test.
The result uses the finder's tie order at the largest feasible scale. -/
def largestPatchWith (view : Rect) (base : Point2) (find : Point2 → Option Rect) :
    Option (Nat × Rect) :=
  (Threshold.greatestWith? (fun n => find (scaledSize base (n+1)))
    (view.scaleLimit base - 1)).map fun (n,r) => (n+1,r)

/-- Scaling returns the same witness as a direct search at the winning size. -/
theorem largestPatchWith_found {view : Rect} {base : Point2} {find : Point2 → Option Rect}
    {n : Nat} {r : Rect} (found : view.largestPatchWith base find = some (n,r)) :
    find (scaledSize base n) = some r := by
  simp only [largestPatchWith,Threshold.greatestWith_eq,Option.map_eq_some_iff,
    Option.bind_eq_some_iff,Prod.exists,Prod.mk.injEq] at found
  grind

theorem largestPatchWith_spec (view : Rect) (base : Point2) (test : Point2 → Bool)
    (find : Point2 → Option Rect)
    (spec : ∀ size, match find size with
      | some area => view.Patch size test area
      | none => ∀ area, ¬ view.Patch size test area) :
    LargestSpec base (fun size => view.Patch size test) (view.largestPatchWith base find) := by
  let fits := fun n => ∃ area, view.Patch (scaledSize base (n+1)) test area
  let attempt := fun n => find (scaledSize base (n+1))
  have check : ∀ n, (attempt n).isSome ↔ fits n := by
    intro n
    have ok := spec (scaledSize base (n+1))
    unfold attempt
    cases h : find (scaledSize base (n+1)) <;> rw [h] at ok
    · exact iff_of_false (by simp) (fun ⟨a,valid⟩ => ok a valid)
    · exact iff_of_true rfl ⟨_,ok⟩
  have bounds : ∀ n, fits n → n ≤ view.scaleLimit base - 1 := by
    rintro n ⟨r,w,h,inside,_⟩
    simp [Rect.fits] at inside
    simp only [scaledSize] at w h
    have posX := (Nat.mul_pos_iff_of_pos_left (Nat.succ_pos n)).mp
      (show 0 < (n+1)*base.1 by omega)
    have posY := (Nat.mul_pos_iff_of_pos_left (Nat.succ_pos n)).mp
      (show 0 < (n+1)*base.2 by omega)
    have le : n+1 ≤ view.scaleLimit base := Nat.le_min.mpr
      ⟨(Nat.le_div_iff_mul_le posX).mpr (by omega),(Nat.le_div_iff_mul_le posY).mpr (by omega)⟩
    omega
  have down : ∀ {a b}, fits b → a ≤ b → fits a := by
    rintro a b ⟨r,w,h,inside,pass⟩ le
    simp only [scaledSize] at w h
    simp [Rect.fits] at inside
    have wx := Nat.mul_le_mul_right base.1 (Nat.succ_le_succ le)
    have hy := Nat.mul_le_mul_right base.2 (Nat.succ_le_succ le)
    have posX := (Nat.mul_pos_iff_of_pos_left (Nat.succ_pos b)).mp (show 0 < (b+1)*base.1 by omega)
    have posY := (Nat.mul_pos_iff_of_pos_left (Nat.succ_pos b)).mp (show 0 < (b+1)*base.2 by omega)
    simp only [Nat.succ_eq_add_one] at wx hy
    refine ⟨⟨r.x,r.y,(a+1)*base.1,(a+1)*base.2⟩,rfl,rfl,by simp [Rect.fits]; omega,?_⟩
    intro pt hit
    apply pass
    simp [contains] at hit ⊢
    omega
  have best := Threshold.greatestWith_spec fits attempt check down (view.scaleLimit base - 1)
  unfold largestPatchWith
  dsimp only
  cases h : Threshold.greatestWith? attempt (view.scaleLimit base - 1) <;>
    rw [h] at best
  · rintro (_|k) positive area valid
    · contradiction
    exact best k (bounds k ⟨area,valid⟩) ⟨area,valid⟩
  · rename_i pair
    obtain ⟨n,area⟩ := pair
    obtain ⟨hit,_,_,maximal⟩ := best
    have ok := spec (scaledSize base (n+1))
    unfold attempt at hit
    simp only [Option.map_some,hit] at ok ⊢
    refine ⟨Nat.succ_pos _,ok,?_⟩
    rintro (_|k) positive other valid
    · contradiction
    exact Nat.succ_le_succ (maximal k (bounds k ⟨other,valid⟩) ⟨other,valid⟩)

/-- Search integer multiples of base with an arbitrary point test. -/
def largestPatch (view : Rect) (base : Point2) (test : Point2 → Bool) :=
  view.largestPatchWith base (fun size => view.findPatch size test)

theorem largestPatch_spec (view : Rect) (base : Point2) (test : Point2 → Bool) :
    LargestSpec base (fun size => view.Patch size test) (view.largestPatch base test) :=
  view.largestPatchWith_spec base test _ (fun size => view.findPatch_spec size test)

end Gamelib.Rect
