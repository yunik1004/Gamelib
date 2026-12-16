import Gamelib.Simulation.Bulletin
import Gamelib.Logic.Decision
import Gamelib.Time.Agenda

namespace GamelibTest.Bulletin
open Gamelib

private abbrev Schedule := List (Agenda.Entry Nat Nat Nat)
private def visit (time place : Nat) (who : List Nat) : Agenda.Visit Nat Nat :=
  ⟨⟨time,time+1,by omega⟩,place,who⟩

private def board : Bulletin Schedule Nat (Nat × Nat) where
  keys := [2,1,2,3]
  read entries id := do
    let v ← entries.lookup id
    guard (v.resources.contains 0)
    return (v.slot.start,v.place)

private def before : Schedule :=
  [(1,visit 3 8 [0]),(2,visit 4 9 [0]),(3,visit 5 8 [2])]
private def after : Schedule :=
  [(1,visit 3 8 [1]),(2,visit 7 3 [1,0]),(3,visit 5 8 [0]),(4,visit 9 9 [0])]
private def notices := board.diff before after

#guard notices == [⟨2,some (4,9),some (7,3)⟩,⟨1,some (3,8),none⟩,⟨3,none,some (5,8)⟩]
#guard board.diff before [(2,visit 4 9 [0,7]),(1,visit 3 8 [0])] == []
#guard board.diff after before == notices.map fun n => ⟨n.key,n.after,n.before⟩
#guard (notices.foldlM Bulletin.applyNotice (board.view after)).isNone
#guard (Bulletin.applyNotice (board.view before) ⟨1,some (3,8),some (3,8)⟩).isNone

private def reasons : Decision (Bulletin.Notice Nat (Nat × Nat)) String :=
  [onValue "removed" (fun n => n.after.isNone) "removed",
   onValue "added" (fun n => n.before.isNone) "added",
   onValue "time" (fun n => n.before.map Prod.fst != n.after.map Prod.fst) "time",
   onValue "place" (fun _ => true) "place"]

#guard notices.filterMap (Decision.run reasons) == ["time","removed","added"]

private def source : Gamelib.System Nat Nat Nat :=
  ⟨0,fun _ a => if a < 27 then some ⟨a,[a]⟩ else none⟩
private def read (s k : Nat) : Option Nat :=
  match s / 3^k % 3 with
  | 0 => none
  | n => some n
private def panel : Bulletin Nat Nat Nat := ⟨[2,1,2,0],read⟩
#guard ((panel.system source).replay [1,27]).isNone

private def check (a b c : Nat) : Bool :=
  let expected := fun x y => [2,1,0].filter fun k => read x k != read y k
  match (panel.system source).runFrom a [b,c] with
  | none => false
  | some out =>
    out.state == c && out.signals.map Bulletin.Notice.key == expected a b ++ expected b c &&
    match out.signals.foldlM Bulletin.applyNotice (panel.view a) with
    | none => false
    | some last => [0,1,2,3].all fun k => last k == panel.view c k

#guard (List.range 27).all fun a => (List.range 27).all fun b => (List.range 27).all (check a b)

private def raised : List (Bulletin.Notice Nat Nat) := [⟨0,none,some 1⟩]
private def cleared : List (Bulletin.Notice Nat Nat) := [⟨0,some 1,none⟩]

-- Dropping a complete raise/clear cycle leaves the final display unchanged.
#guard ((panel.system source).replay [1,0]).any fun out =>
  out.state == 0 && out.signals == raised ++ cleared
#guard panel.auditBatches source 0 [1,0] [[],[]] == .mismatch ⟨0,some raised,some []⟩
#guard panel.auditBatches source 0 [1,0] [raised,cleared] == .matched
#guard panel.auditBatches source 0 [1,1,0] [raised,cleared,[]] ==
  .mismatch ⟨1,some [],some cleared⟩
#guard panel.auditBatches source 0 [1,1] [raised] == .mismatch ⟨1,some [],none⟩
#guard panel.auditBatches source 0 [] [[]] == .mismatch ⟨0,none,some []⟩
#guard panel.auditBatches source 0 [] [] == .matched
#guard panel.auditBatches source 0 [1,27] [[],[]] == .rejected

private def silent : Gamelib.System Nat Nat Nat :=
  ⟨0,fun _ n => some ⟨n,[]⟩⟩

#guard ((panel.withNotices silent).replay [1,1,0]).any fun out =>
  out.signals == [.inr raised,.inr [],.inr cleared]

private def checkBatches (a b c : Nat) : Bool :=
  let expected := fun x y => ([2,1,0].filter fun k => read x k != read y k).map
    fun k => Bulletin.Notice.mk k (read x k) (read y k)
  let first := expected a b
  let second := expected b c
  ((panel.withNotices source).runFrom a [b,c]).any (fun out =>
    out.state == c && out.signals == [.inl b,.inr first,.inl c,.inr second]) &&
  panel.auditBatches source a [b,c] [first,second] == .matched &&
  panel.auditBatches source a [b,c] [first] == .mismatch ⟨1,some second,none⟩ &&
  panel.auditBatches source a [b,c] [first,second,[]] == .mismatch ⟨2,none,some []⟩

example : ((List.range 27).all fun a =>
    (List.range 27).all fun b => (List.range 27).all (checkBatches a b)) = true := by
  native_decide

end GamelibTest.Bulletin
