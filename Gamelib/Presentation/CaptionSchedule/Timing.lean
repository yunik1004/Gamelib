import Gamelib.Presentation.Captions.Basic
import Gamelib.Presentation.CaptionTiming.Window

namespace Gamelib.Caption.Panel
variable {C : Type} (lead linger : Nat)

/-- Keep each occurrence and its content in order. The input slots are
mandatory intervals, with lead and linger allowances at their edges. -/
def Retimed : List (Caption C) → List (Caption C) → Prop
  | [], [] => True
  | x :: xs, y :: ys => y.booking = x.booking ∧ y.content = x.content ∧
      Within x.slot lead linger y.slot ∧ Retimed xs ys
  | _, _ => False

/-- A content lookup preserves booking order and timing allowances. -/
theorem Retimed.map {D : Type} {xs ys : List (Caption C)} {lead linger : Nat}
    (ok : Retimed lead linger xs ys) (f : C → D) :
    Retimed lead linger (xs.map (Caption.map f)) (ys.map (Caption.map f)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact ok
  | cons x xs ih =>
    cases ys with
    | nil => exact ok
    | cons y ys =>
      rw [Retimed] at ok
      exact ⟨ok.1,congrArg f ok.2.1,ok.2.2.1,ih ok.2.2.2⟩

instance instDecidableRetimed [DecidableEq C] :
    (xs ys : List (Caption C)) → Decidable (Retimed lead linger xs ys)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | x :: xs, y :: ys =>
    letI := instDecidableRetimed xs ys
    inferInstanceAs (Decidable (y.booking = x.booking ∧ y.content = x.content ∧
      Within x.slot lead linger y.slot ∧ Retimed lead linger xs ys))

end Gamelib.Caption.Panel
