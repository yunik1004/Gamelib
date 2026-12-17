import Gamelib.Verification.Save.Conversion

namespace GamelibTest.SaveConversion
open Gamelib

-- The reader accepts legacy records below 100 that the current writer never emits.
private def source : SaveCodec Nat Nat :=
  ⟨(100 + ·),fun d => if d = 0 then none else some (d % 100)⟩

private def update : Migration Nat Unit Unit Nat Unit Unit :=
  ⟨fun s => if s = 1 then none else some (s - 2),idList,idList,fun s t => t > 0 && t+2 == s⟩
where
  idList (u : Unit) := [u]

private def target : SaveCodec Nat Nat :=
  ⟨(10 + ·),fun d => if d ≤ 11 then none else some ((d - 10) % 3)⟩

private def convert (d : Nat) :=
  match update.checkedConvert source target d with
  | .ok value => Sum.inr value
  | .error issue => Sum.inl issue

#guard convert 0 == .inl .unreadableSource
#guard convert 1 == .inl (.unsupported 1)
#guard convert 2 == .inl (.progress 2 0)
#guard convert 3 == .inl (.unreadableTarget 11)
#guard convert 4 == .inr 12
#guard convert 104 == .inr 12
#guard convert 5 == .inl (.changedTarget 13 3 0)
#guard update.convertSave source target 2 == some 10
#guard update.convertSave source target 3 == some 11
#guard update.convertSave source target 5 == some 13

example : update.checkedWrite target 4 = .ok 12 :=
  (update.checkedWrite_ok_iff target 4 12).mpr ⟨2,rfl,rfl,rfl,rfl⟩

example : update.checkedWrite target 5 = .error (.changedTarget 13 3 0) := rfl

-- Neither the source state nor the encoded values need decidable equality.
example (m : Migration (Nat → Bool) Unit Unit Nat Unit Unit)
    (old : SaveCodec (Nat → Bool) (Nat → Nat)) (new : SaveCodec Nat (Bool → Nat))
    (data : Nat → Nat) (result : Bool → Nat)
    (ok : m.checkedConvert old new data = .ok result) :
    m.convertSave old new data = some result :=
  m.convertSave_of_checkedConvert old new ok

end GamelibTest.SaveConversion
