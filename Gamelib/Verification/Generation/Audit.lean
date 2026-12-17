import Gamelib.Verification.Generation.Screen
import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Compact
import Gamelib.Core.Probability.Rates

/-! Summarize the signatures of passing draws without enumerating pairs. -/

namespace Gamelib

structure GeneratorAudit (A : Type) where
  rejected : List (A × List String)
  acceptance : Rat
  kinds : Nat
  diversity : Rat
  deriving Repr, DecidableEq

variable {A K : Type} [DecidableEq K]

namespace Distribution

private def different (groups : Distribution K) :=
  let squares := groups.entries.foldl (fun n p => n + p.2 * p.2) 0
  1 - ((squares : Nat) : Rat) / ((totalWeight groups.entries : Rat)^2)

private theorem same_eq (groups : Distribution K)
    (unique : (groups.entries.map Prod.fst).Nodup) :
    (groups.productWith groups Prod.mk).probability (fun p => p.2 == p.1) =
      let weights := groups.entries.map Prod.snd
      (((weights.map (fun w => w*w)).sum : Nat) : Rat) / ((weights.sum : Rat)^2) := by
  let mass : Rat := (groups.entries.map Prod.snd).sum
  have nz : mass ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr groups.positive)
  rw [probability_productWith]
  dsimp only
  rw [Rat.pow_succ,Rat.pow_one,← Rat.mul_div_cancel (a := groups.expectation _) (show mass * mass ≠ 0 from
    Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr groups.positive) (Rat.natCast_pos.mpr groups.positive)))]
  rw [← Rat.mul_assoc]
  unfold mass
  rw [expectation_total]
  unfold weightedSum
  rw [List.map_map]
  suffices ∀ xs : List (K × Nat), xs ⊆ groups.entries →
      (xs.map fun p => groups.probability (· == p.1) * (p.2 : Rat)).sum * mass =
        (((xs.map fun p => p.2 * p.2).sum : Nat) : Rat) by
    exact congrArg (fun n => n / (mass * mass)) (this _ (fun _ h => h))
  intro xs
  induction xs with
  | nil => simp [Rat.zero_mul]
  | cons p xs ih =>
    intro sub
    obtain ⟨k,n⟩ := p
    have hit : groups.probability (· == k) = (n : Rat) / mass :=
      groups.probability_entry unique (sub List.mem_cons_self)
    simp only [List.map_cons,List.sum_cons,Rat.add_mul,hit,Rat.natCast_add,Rat.natCast_mul,
      ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
    rw [Rat.mul_assoc,Rat.mul_comm (n : Rat) mass,← Rat.mul_assoc,Rat.div_mul_cancel nz]

private theorem different_eq (d : Distribution K) :
    different d.compact = (d.productWith d Prod.mk).probability (fun p => !(p.2 == p.1)) := by
  have same := same_eq d.compact d.compact_nodup
  rw [probability_productWith,expectation_compact] at same
  simp only [probability_compact] at same
  rw [List.sum_eq_foldl, List.foldl_map, List.foldl_map] at same
  unfold different totalWeight
  dsimp only
  rw [← same,← probability_productWith d d Prod.mk (fun p => p.2 == p.1)]
  have split := (d.productWith d Prod.mk).probability_add_complement (fun p => p.2 == p.1)
  rw [← split,Rat.add_comm,Rat.add_sub_cancel]

end Distribution

/-- Reuse checked rows to compare different notions of variety. -/
def GeneratorScreen.audit (screen : GeneratorScreen A) (signature : A → K) : GeneratorAudit A :=
  match screen.accepted with
  | none => ⟨screen.rejected,screen.acceptance,0,0⟩
  | some valid =>
    let groups := (valid.map signature).compact
    ⟨screen.rejected,screen.acceptance,groups.entries.length,Distribution.different groups⟩

namespace Distribution
variable (d : Distribution A) (rules : List (Check A)) (signature : A → K)

/-- Report failed checks, passing probability, distinct signatures and the probability
that two independent passing draws have different signatures. -/
def audit {A K : Type} (d : Distribution A) [DecidableEq K] (rules : List (Check A))
    (signature : A → K) : GeneratorAudit A :=
  (d.screen rules).audit signature

theorem audit_acceptance :
    (d.audit rules signature).acceptance = d.probability (Check.passes rules) := by
  unfold audit GeneratorScreen.audit
  split <;> exact d.screen_acceptance rules

theorem audit_rejected :
    (d.audit rules signature).rejected = (d.screen rules).rejected := by
  unfold audit GeneratorScreen.audit
  split <;> rfl

theorem audit_kinds :
    (d.audit rules signature).kinds = match (d.screen rules).accepted with
    | none => 0
    | some valid => (valid.map signature).rates.length := by
  unfold audit GeneratorScreen.audit
  cases (d.screen rules).accepted <;> simp [rates]

theorem audit_diversity :
    (d.audit rules signature).diversity = match (d.screen rules).accepted with
    | none => 0
    | some valid =>
      (valid.productWith valid Prod.mk).probability (fun p => !(signature p.2 == signature p.1)) := by
  unfold audit GeneratorScreen.audit
  cases (d.screen rules).accepted with
  | none => rfl
  | some valid =>
    dsimp only
    rw [different_eq,probability_productWith,probability_productWith,expectation_map]
    simp only [probability,expectation_map]

end Distribution
end Gamelib
