import Gamelib.Presentation.Template
import Gamelib.Tactic.Core
import Gamelib.Tactic.Space

namespace GamelibTest.Checked
open Gamelib

private def assets : Catalog Nat Bool := ⟨[(1,[true]),(2,[false]),(2,[true])]⟩
private def slot : SlotRef assets true := { id := 1 }
private def small : Check Nat := ⟨"under limit",(· < 5)⟩
private def bag : Inventory Nat 1 := { items := [slot.id] }
#guard (bag.add 2).isNone
#guard ((Inventory.add (n := 1) { items := [] } 3).map (·.items)) == some [3]
#guard (reference [1,2] 1).val == 1
#guard (small.certify 4).val == 4
#guard (small.validate 5).isNone

example : True := by
  fail_if_success let _ : SlotRef assets false := { id := 1 }
  fail_if_success let _ : SlotRef assets true := { id := 2 }
  fail_if_success let _ : Inventory Nat 1 := { items := [1,2] }
  fail_if_success let _ := reference [1,2] 3
  fail_if_success let _ := small.certify 5
  fail_if_success let _ := Distribution.percent [(true,99)]
  fail_if_success let _ := (⟨2⟩ : Quantity Bool) + (⟨3⟩ : Quantity Unit)
  trivial

private def base : Template Nat Nat := ⟨(· + 1)⟩
private def variant := (base.derive fun _ x => x*2).adapt String.length
private def params := Distribution.percent [("a",25),("ab",75)]
#guard variant.sample params [0,24,25,99,100] == [4,4,6,6,4]
#guard (variant.generate params).probability (· == 4) == 1/4
#guard (variant.checked small "ab").isNone
example (f : Motion.Frame) (p : Motion.Point) (r : Check Motion.Point) :
    (r.validate (f.localPoint (f.world p))).isSome = r.test p := by
  simp only [game_simps]

example (f : Motion.Frame) (p : Motion.Point) (r : Check Motion.Point) :
    (r.validate (f.world (f.localPoint p))).isSome = r.test p := by
  simp only [game_simps]

end GamelibTest.Checked
