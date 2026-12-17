import Gamelib.Presentation.Attribution.Evidence
import Gamelib.Presentation.Attribution.Ownership
import Gamelib.Verification.Matching.Basic

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

private theorem alwaysLinked (xs : List (Nat × Nat)) : xs.Pairwise (fun _ _ => True) :=
  List.pairwise_iff_getElem.mpr (by intros; trivial)

/-- Compare owner indices at their recorded ticks. An empty offset list permits every pair. -/
def causeLink (trace : Timeline Nat (Cue (Option E) C I)) :
    List Offset → Matching.PairCheck
  | [] => fun _ _ => true
  | offsets => offsetCheck trace offsets

/-- A complete explanation that also respects every relative timing constraint. -/
def ExplainsWith (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) (xs : List (E × Nat)) :=
  plan.Explains through trace xs ∧ (∀ o ∈ offsets, o.valid plan.rules.length) ∧
    (xs.map Prod.snd).zipIdx.Pairwise (fun a b => causeLink trace offsets a b)

instance instDecidableExplainsWith (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) (xs : List (E × Nat)) :
    Decidable (plan.ExplainsWith through trace offsets xs) := by
  unfold ExplainsWith
  infer_instance

theorem explainsWith_nil (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    plan.ExplainsWith through trace [] = plan.Explains through trace := by
  funext xs
  simp [ExplainsWith,causeLink,alwaysLinked]

end Gamelib.CuePlan
