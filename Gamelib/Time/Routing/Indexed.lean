import Gamelib.Core.Grouping.Conflicts
import Gamelib.Time.Routing.Audit

/-! Index repeated keys while auditing a proposed channel assignment. -/

namespace Gamelib.Booking

variable {I T C K : Type} [DecidableEq C] [DecidableEq K] [Hashable K]
  (allowed : Booking I T → List C) (key : Booking I T → K)
  (items : List (Booking I T)) (slots : List C)

/-- Check eligibility, overlaps and channel changes. Group the paired prefix
by key and skip runs on the same channel when collecting moves. -/
def auditStableIndexed : RoutingReport :=
  { auditRouting allowed items slots with
    moved := conflictingPairsBy (fun p => key p.1) Prod.snd (items.zipWith Prod.mk slots) }

/-- All fields agree with the direct audit, including the order of moved
pairs and the lengths reported for mismatched inputs. -/
theorem auditStableIndexed_eq :
    auditStableIndexed allowed key items slots = auditStable allowed key items slots := by
  rw [auditStableIndexed,conflictingPairsBy_eq]
  rfl

theorem auditStableIndexed_iff :
    (auditStableIndexed allowed key items slots).ok ↔
      items.length = slots.length ∧ StableRouting allowed key items (items.zip slots) := by
  rw [auditStableIndexed_eq,auditStable_iff]

/-- Check a proposal without building an error report. After checking ordinary
routing, retain the first channel per key and stop at the first change. -/
def checkStableIndexed :=
  checkRouting allowed items slots &&
    consistentBy (fun p => key p.1) Prod.snd (items.zipWith Prod.mk slots)

theorem checkStableIndexed_iff :
    checkStableIndexed allowed key items slots ↔
      items.length = slots.length ∧ StableRouting allowed key items (items.zip slots) := by
  simp only [← List.zip_eq_zipWith,checkStableIndexed,Bool.and_eq_true,checkRouting_iff,consistentBy_iff,
    StableRouting,and_assoc]

theorem checkStableIndexed_eq :
    checkStableIndexed allowed key items slots = (auditStableIndexed allowed key items slots).ok :=
  Bool.eq_iff_iff.mpr ((checkStableIndexed_iff ..).trans (auditStableIndexed_iff ..).symm)

end Gamelib.Booking
