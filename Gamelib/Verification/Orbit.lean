import Gamelib.Verification.Orbit.Basic
import Gamelib.Verification.Orbit.Totals
import Gamelib.Verification.Orbit.Reserve
import Gamelib.Verification.Orbit.Shortage

/-! Deterministic timelines, cumulative changes, reserves and first shortages. -/

namespace Gamelib.Orbit

/-- Reusing the reserve gives the same funding decision as finding the first
shortage for each opening stock. -/
theorem canFund_eq_firstShortage {S R : Type} (next : S → Except R S) (start : S)
    [DecidableEq S] [Hashable S] (value : S → Int) (limit stock : Nat) :
    let t := (prepare next start limit).totals value
    t.reserve.canFund? stock = match t.firstShortage stock with
      | .atTick _ => some false
      | .safe => some true
      | .cutoff => none := by
  have funding := canFund_spec next start value limit stock
  have shortage := firstShortage_spec next start value limit stock
  have unknown := (canFund_eq_none_iff next start value limit stock).trans
    (firstShortage_cutoff_iff next start value limit stock).symm
  dsimp only at shortage ⊢
  generalize ((prepare next start limit).totals value).reserve.canFund? stock = ans at funding unknown ⊢
  generalize ((prepare next start limit).totals value).firstShortage stock = first at shortage unknown ⊢
  cases ans with
  | none => rw [unknown.mp rfl]
  | some b =>
    cases b <;> cases first <;> try rfl
    · obtain ⟨n,neg⟩ := funding
      exact absurd neg (shortage n)
    · cases unknown.mpr rfl
    · exact absurd shortage.1 (Int.not_lt.mpr (funding.2 _))
    · cases unknown.mpr rfl

end Gamelib.Orbit
