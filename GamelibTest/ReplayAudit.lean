import Gamelib.Verification.ReplayAudit

namespace GamelibTest.ReplayAudit
open Gamelib

private def game : System Nat Bool Nat where
  initial := 0
  step s jump :=
    if s ≥ 3 then none else some ⟨s + (if jump then 2 else 1),[s]⟩

private def late : ReplayAudit Nat Bool Nat String where
  step _ _ out := if out.state ≥ 3 then some "late" else none
private def early : ReplayAudit Nat Bool Nat Nat where
  step _ _ out := if out.state == 2 then some 2 else none
private def initial : ReplayAudit Nat Bool Nat Nat where
  initial s := some s
  step _ _ _ := none

private def keys := [false,true]
#guard (late.combine early).findIssue game keys 0 == .cutoff
#guard (late.combine early).findIssue game keys 2 == .found [true]
#guard (late.combine early).diagnose game [true,false] == some (.inr 2)
#guard (late.combine early).diagnose game [false,true] == some (.inl "late")
#guard (late.combine initial).findIssue game [] 0 == .found []
#guard (late.combine initial).diagnose game [false,true] == some (.inr 0)
#guard (initial.combine initial).diagnose game [] == some (.inl 0)
#guard (early.combine early).diagnose game [true] == some (.inl 2)
#guard ((late.combine early).combine initial).diagnose game [] == some (.inr 0)
#guard (late.combine early).diagnose {game with initial := 3} [true] == none
#guard (late.combine early).findIssue {game with initial := 3} keys 0 == .unreachable

-- Exhaust every pair of predicates on the four possible target states.
private def compare : Bool := Id.run do
  let paths := [[],[false],[true],[false,false],[false,true],[true,false],[true,true],
    [false,false,false],[false,false,true]]
  let check := fun (mask : Nat) => (⟨fun _ => none,fun _ _ (out : Change Nat Nat) =>
    if mask.testBit (out.state-1) then some out.state else none⟩ : ReplayAudit Nat Bool Nat Nat)
  for i in [:16] do
    for j in [:16] do
      let combined := (check i).combine (check j)
      let bad := fun xs => ((check i).diagnose game xs).isSome || ((check j).diagnose game xs).isSome
      for xs in paths do
        if (combined.diagnose game xs).isSome != bad xs then return false
      match combined.findIssue game keys 3,paths.find? bad with
      | .found xs,some ys => if !bad xs || xs.length != ys.length then return false
      | .unreachable,none => pure ()
      | _,_ => return false
  return true

#guard compare

end GamelibTest.ReplayAudit
