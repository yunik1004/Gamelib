import Gamelib.Verification.Save.Recovery
import Gamelib.Verification.Save.Envelope
import Gamelib.Verification.Save.Slots

namespace GamelibTest.SaveRecovery
open Gamelib

private abbrev Record := SaveCodec.Envelope Nat Nat Nat
private def codec : SaveCodec Nat Nat :=
  ⟨id,fun room => if room < 8 then some room else none⟩
private def validate := codec.readEnvelope 2 (· % 7)
private def good : Record := ⟨2,4,4⟩
private def broken : Record := ⟨2,5,0⟩
private def obsolete : Record := ⟨1,7,0⟩
private def invalid : Record := ⟨2,9,2⟩

private def load (durable temporary : Option Record) :=
  (SaveSlot.mk durable temporary).recover validate

#guard load none none == .empty
#guard load (some good) none == .loaded 4
#guard load (some broken) (some good) == .loaded 4
#guard load (some good) (some broken) == .fallback (.checksum 5 0) 4
#guard load (some invalid) none == .rejected none (some .unreadable)
#guard load none (some obsolete) == .rejected (some (.version 2 1)) none
#guard load (some invalid) (some obsolete) ==
  .rejected (some (.version 2 1)) (some .unreadable)

#guard (SaveSlot.mk (some 4) (some 9)).recover codec.readChecked == .fallback 9 4
#guard (SaveSlot.mk (some 8) (some 9)).recover codec.readChecked == .rejected (some 9) (some 8)

private def slots := ({} : SaveSlots Bool Record).writes
  [(true,good,.persisted),(false,invalid,.persisted),(true,broken,.sessionOnly),
   (false,obsolete,.sessionOnly),(true,invalid,.failed)]
#guard (slots.get true).read == some broken
#guard (slots.get true).recover validate == .fallback (.checksum 5 0) 4
#guard (slots.get false).recover validate == .rejected (some (.version 2 1)) (some .unreadable)
#guard (slots.restart.get true).recover validate == .loaded 4
#guard (slots.restart.get false).recover validate == .rejected none (some .unreadable)

-- No equality instance is required for the state or the error.
example (slot : SaveSlot Nat) (decode : Nat → Except (Nat → Nat) (Bool → Nat))
    (e : Nat → Nat) (s : Bool → Nat) (h : slot.recover decode = .fallback e s) :
    slot.restart.recover decode = .loaded s :=
  slot.restart_of_fallback decode h

variable {K D E S : Type} [DecidableEq K] (slots : SaveSlots K D) (key : K)
  (decode : D → Except E S) (xs ys : List (K × D × SaveSlot.Outcome))

private theorem load_after_restart (s : S) :
    ((slots.writes xs).restart.get key).recover decode = .loaded s ↔
    ((((SaveSlots.forKey key xs).reverse.find? (fun entry => entry.2 == .persisted)).map
      Prod.fst).or (slots.get key).durable).map decode = some (.ok s) := by
  rw [SaveSlot.recover_loaded_iff,SaveSlots.get_restart_writes,SaveSlot.read_restart_writes]

-- Other keys may persist updates while this slot receives only failures or session copies.
private theorem stable_recovery {e : E} {s : S}
    (fallback : ((slots.writes xs).get key).recover decode = .fallback e s)
    (unchanged : ∀ item ∈ ys, item.1 = key → item.2.2 ≠ .persisted) :
    ((slots.writes (xs ++ ys)).restart.get key).recover decode = .loaded s := by
  have h : ((SaveSlots.forKey key ys).reverse.find? (fun entry => entry.2 == .persisted)) = none := by
    simp only [List.find?_eq_none,List.mem_reverse,SaveSlots.forKey,List.mem_filterMap]
    rintro pair ⟨⟨k,d,out⟩,mem,hit⟩
    by_cases eq : key = k
    · simp [eq] at hit
      subst pair
      simpa using unchanged _ mem eq.symm
    · simp [eq] at hit
  rw [SaveSlots.writes_append,SaveSlots.get_restart_writes,SaveSlot.restart_writes,h]
  exact SaveSlot.restart_of_fallback _ _ fallback

end GamelibTest.SaveRecovery
