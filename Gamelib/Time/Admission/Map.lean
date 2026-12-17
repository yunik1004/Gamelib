import Gamelib.Time.Admission.Selection

/-! Preserve selected positions when mapping request payloads. -/

namespace Gamelib.Window

open Admission.Internal

variable {A : Type} (slot : A → Window) (limit : Nat)

variable {B : Type} (f : B → A)

private theorem step_map (x : B) (xs : List B) :
    step slot limit (f x) (xs.map f) = (step (slot ∘ f) limit x xs).map f := by
  have ins : insertByStop slot (f x) (xs.map f) = (insertByStop (slot ∘ f) x xs).map f := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons,insertByStop,Function.comp_apply,ih]
      split <;> rfl
  have liveMap (ys : List B) (t : Nat) : live slot (ys.map f) t = live (slot ∘ f) ys t := by
    rw [live,List.takeWhile_map,List.length_map]
    rfl
  simp only [step,ins,liveMap,Function.comp_apply]
  split <;> simp only [List.map_tail]

private theorem choose_map (xs : List B) :
    choose slot limit (xs.map f) = (choose (slot ∘ f) limit xs).map f := by
  have fold (ys : List B) : (ys.map f).foldr (step slot limit) [] =
      (ys.foldr (step (slot ∘ f) limit) []).map f := by
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons,List.foldr_cons,List.foldr_cons,ih,step_map]
  unfold choose
  rw [← List.map_mergeSort (f := f)
    (s := fun a b => decide ((slot a).start ≤ (slot b).start))
    (r := fun a b : B => decide ((slot (f a)).start ≤ (slot (f b)).start))
    (fun _ _ _ _ => rfl),← List.map_reverse,fold]
  rfl

/-- Mapping items before selection preserves the chosen positions, even if the map
sends several items to the same value. Use the mapped windows in both schedules. -/
theorem select_map (xs : List B) :
    select slot limit (xs.map f) = (select (slot ∘ f) limit xs).map f := by
  simp only [select,List.zipIdx_map,choose_map]
  rw [← List.map_mergeSort (f := Prod.map f (id : Nat → Nat))
    (s := fun a b => decide (a.2 ≤ b.2))
    (r := fun a b : B × Nat => decide (a.2 ≤ b.2))
    (fun _ _ _ _ => rfl),List.map_map,List.map_map]
  rfl

end Gamelib.Window
