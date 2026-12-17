import Gamelib.Presentation.Attribution.Search

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

private def agreed : List E → Option E
  | [] => none
  | x :: xs => if xs.all (· == x) then some x else none

private theorem agreed_iff {row : List E} (nonempty : row ≠ []) (e : E) :
    agreed row = some e ↔ ∀ k ∈ row, k = e := by
  cases row with
  | nil => contradiction
  | cons x xs =>
    simp [agreed,List.all_eq_true]
    grind

/-- Fill only causes on which every valid assignment agrees. An inconsistent
recording returns none. Ambiguous causes remain absent in the returned trace. -/
def fillCausesWith (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) :=
  (plan.causeSupportWith through trace offsets).map fun rows =>
    trace.zipWith (fun c row => {c with event := {c.event with cause := agreed row}}) rows

theorem fillCausesWith_spec {through : Nat} {trace filled : Timeline Nat (Cue (Option E) C I)}
    {offsets : List Offset} (ok : plan.fillCausesWith through trace offsets = some filled) :
    filled.length = trace.length ∧ ∀ i (hi : i < trace.length),
      ∃ c, filled[i]? = some {trace[i] with event := {trace[i].event with cause := c}} ∧
        ∀ e, c = some e ↔ ∀ xs, plan.ExplainsWith through trace offsets xs → (xs.map Prod.fst)[i]? = some e := by
  obtain ⟨rows,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  have spec := plan.causeSupportWith_spec through trace offsets
  rw [h] at spec
  obtain ⟨⟨w,valid⟩,len,mem⟩ := spec
  refine ⟨by simp [len],?_⟩
  intro i hi
  have bound : i < rows.length := by rwa [len]
  have existsAt (xs) (fits : plan.ExplainsWith through trace offsets xs) :
      ∃ e, (xs.map Prod.fst)[i]? = some e := by
    exact Option.isSome_iff_exists.mp (by simp [fits.1.2.1.length_eq,hi])
  obtain ⟨k,atK⟩ := existsAt w valid
  have nonempty : rows[i] ≠ [] := List.ne_nil_of_mem ((mem i bound k).mpr ⟨w,valid,atK⟩)
  refine ⟨agreed rows[i],?_,?_⟩
  · rw [List.getElem?_zipWith,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem bound]
  · intro e
    rw [agreed_iff nonempty]
    constructor
    · intro same xs fits
      obtain ⟨a,atA⟩ := existsAt xs fits
      exact (same a ((mem i bound a).mpr ⟨xs,fits,atA⟩)) ▸ atA
    · intro all a seen
      obtain ⟨xs,fits,atA⟩ := (mem i bound a).mp seen
      exact Option.some.inj (atA.symm.trans (all xs fits))

theorem fillCausesWith_none (through : Nat) (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) :
    plan.fillCausesWith through trace offsets = none ↔ ∀ xs, ¬ plan.ExplainsWith through trace offsets xs := by
  have spec := plan.causeSupportWith_spec through trace offsets
  unfold fillCausesWith
  cases h : plan.causeSupportWith through trace offsets <;> rw [h] at spec
  · exact iff_of_true rfl spec
  · obtain ⟨⟨xs,ok⟩,_⟩ := spec
    simp only [Option.map_some,reduceCtorEq,false_iff]
    exact fun bad => bad xs ok

theorem fillCausesWith_known {through : Nat} {trace filled : Timeline Nat (Cue (Option E) C I)}
    {offsets : List Offset} (ok : plan.fillCausesWith through trace offsets = some filled)
    {i : Nat} (hi : i < trace.length)
    {e : E} (known : trace[i].event.cause = some e) : filled[i]? = some trace[i] := by
  obtain ⟨c,atC,agrees⟩ := (plan.fillCausesWith_spec ok).2 i hi
  have eq : c = some e := by
    apply (agrees e).mpr
    intro xs fits
    have lt : i < xs.length := by simpa [fits.1.2.1.length_eq] using hi
    obtain ⟨⟨k,j⟩,atK⟩ : ∃ x, xs[i]? = some x := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨out,_,atOut,_,_,accepted,_⟩ := fits.1.output atK
    rw [List.getElem?_eq_getElem hi] at atOut
    cases atOut
    simp [known] at accepted
    simp [atK,accepted]
  rw [atC,eq,← known]

/-- Fill only causes on which every valid assignment agrees. An inconsistent
recording returns none. Ambiguous causes remain absent in the returned trace. -/
def fillCauses (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :=
  plan.fillCausesWith through trace []

theorem fillCauses_spec {through : Nat} {trace filled : Timeline Nat (Cue (Option E) C I)}
    (ok : plan.fillCauses through trace = some filled) :
    filled.length = trace.length ∧ ∀ i (hi : i < trace.length),
      ∃ c, filled[i]? = some {trace[i] with event := {trace[i].event with cause := c}} ∧
        ∀ e, c = some e ↔ ∀ xs, plan.Explains through trace xs → (xs.map Prod.fst)[i]? = some e := by
  simpa only [explainsWith_nil] using plan.fillCausesWith_spec (offsets := []) ok

theorem fillCauses_none (through : Nat) (trace : Timeline Nat (Cue (Option E) C I)) :
    plan.fillCauses through trace = none ↔ ∀ xs, ¬ plan.Explains through trace xs := by
  simpa only [fillCauses,explainsWith_nil] using plan.fillCausesWith_none through trace []

theorem fillCauses_known {through : Nat} {trace filled : Timeline Nat (Cue (Option E) C I)}
    (ok : plan.fillCauses through trace = some filled) {i : Nat} (hi : i < trace.length)
    {e : E} (known : trace[i].event.cause = some e) : filled[i]? = some trace[i] := by
  exact plan.fillCausesWith_known (offsets := []) ok hi known

end Gamelib.CuePlan
