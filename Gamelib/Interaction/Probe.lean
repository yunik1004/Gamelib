/-! Compare independent inputs against their expected responses at one fixed state. -/

namespace Gamelib.Probe

variable {K V D : Type} [DecidableEq V] (observe : K → V) (report : K → V → V → D)

/-- Stop at the first disagreement. Pass the input, expected response and actual
response to the reporter. Repeated inputs keep their original positions. -/
def firstMismatch (checks : List (K × V)) : Option D :=
  checks.findSome? fun (k,want) =>
    let actual := observe k
    if actual = want then none else some (report k want actual)

theorem firstMismatch_eq_none (checks : List (K × V)) :
    firstMismatch observe report checks = none ↔
      ∀ k want, (k,want) ∈ checks → observe k = want := by
  simp [firstMismatch,List.findSome?_eq_none_iff,Prod.forall]

theorem firstMismatch_eq_some_iff (checks : List (K × V)) (issue : D) :
    firstMismatch observe report checks = some issue ↔
      ∃ k want, observe k ≠ want ∧ report k want (observe k) = issue ∧
        ∃ prior rest, checks = prior ++ (k,want) :: rest ∧
          ∀ i v, (i,v) ∈ prior → observe i = v := by
  rw [firstMismatch,List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨prior,⟨k,want⟩,rest,eq,fail,passed⟩
    simp at fail
    exact ⟨k,want,fail.1,fail.2,prior,rest,eq,by simpa [Prod.forall] using passed⟩
  · rintro ⟨k,want,bad,rfl,prior,rest,rfl,passed⟩
    exact ⟨prior,(k,want),rest,rfl,by simp [bad],by simpa [Prod.forall] using passed⟩

end Gamelib.Probe
