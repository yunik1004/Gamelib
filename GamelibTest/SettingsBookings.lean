import Gamelib.Time.Settings.Bookings

namespace GamelibTest.SettingsBookings
open Gamelib

private def holds : List (Booking Nat Nat) :=
  [⟨1,3,Window.mk 2 6⟩,⟨0,1,Window.mk 0 4⟩,⟨1,3,Window.mk 2 6⟩]

private def rows (plan : List (Booking Nat Nat)) :=
  plan.map fun b => (b.owner,b.task,b.slot.start,b.slot.stop)

private def updates : Timeline Nat Bool :=
  [⟨6,false⟩,⟨4,true⟩,⟨2,true⟩,⟨2,false⟩,⟨5,true⟩]

private def prepared := Timed.prepare true updates
#guard rows (prepared.selectBy (fun enabled _ _ => enabled) holds) ==
  [(1,3,4,5),(1,3,5,6),(0,1,0,2),(1,3,4,5),(1,3,5,6)]
#guard rows (prepared.selectBy (fun enabled owner _ => !enabled && owner == 1) holds) ==
  [(1,3,2,4),(1,3,2,4)]
#guard (prepared.selectBy (fun _ _ _ => false) holds).isEmpty
#guard (prepared.selectBy (fun _ _ _ => true) ([] : List (Booking Unit Unit))).isEmpty

-- Compare with the partition definition independently of the compiled selection.
private def agrees (n : Nat) :=
  let changes : Timeline Nat Nat := [⟨n%7,n/7%4⟩,⟨n/28%7,n/196%4⟩]
  let index := Timed.prepare 0 changes
  let keep := fun (s owner task : Nat) => decide (s+owner ≥ task)
  let expected := holds.flatMap fun b =>
    (b.slot.partition (changes.map Timed.atTime)).filterMap fun w =>
      if keep (Timed.valueAt 0 changes w.start) b.owner b.task then
        some (b.owner,b.task,w.start,w.stop)
      else none
  rows (index.selectBy keep holds) == expected

#guard (List.range 784).all agrees

-- One long booking keeps a fragment for each repeated assignment.
private def dense :=
  let history : Timeline Nat Bool := (List.range 100000).map fun i => ⟨i+1,true⟩
  Booking.selectBy true history (fun on _ _ => on)
    [⟨1,2,Window.mk 0 100001⟩]
#guard dense.length == 100001
#guard dense.zipIdx.all fun (b,i) => b.slot.start == i && b.slot.stop == i+1

example {S I T : Type} (initial : S) (changes : Timeline Nat S)
    (keep : S → I → T → Bool) (xs ys : List (Booking I T)) :
    let index := Timed.prepare initial changes
    index.selectBy keep xs ++ index.selectBy keep ys =
      Booking.selectBy initial changes keep (xs ++ ys) := by
  dsimp only
  rw [← Timed.SettingIndex.selectBy_append,Timed.SettingIndex.selectBy_prepare]

end GamelibTest.SettingsBookings
