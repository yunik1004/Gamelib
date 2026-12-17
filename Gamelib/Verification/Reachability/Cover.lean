import Gamelib.Verification.Reachability.Issues

/-! Transfer route guarantees from representative inputs to all covered inputs. -/

namespace Gamelib.System
variable {S A E : Type}

/-- A finite list of allowed inputs represents every allowed input by one
that has the same transition, including rejection, from every state. -/
def InputCover (m : System S A E) (allowed : A → Prop) (inputs : List A) : Prop :=
  (∀ i ∈ inputs, allowed i) ∧
  ∀ i, allowed i → ∃ j ∈ inputs, ∀ s, m.step s j = m.step s i

variable {m : System S A E} {allowed : A → Prop} {inputs : List A}

/-- Replace a trace without changing its length or its result from any state. -/
theorem InputCover.replay (cover : m.InputCover allowed inputs) (path : List A)
    (valid : ∀ i ∈ path, allowed i) :
    ∃ other, (∀ j ∈ other, j ∈ inputs) ∧ other.length = path.length ∧
      ∀ s, m.runFrom s other = m.runFrom s path := by
  induction path with
  | nil => exact ⟨[],by simp,rfl,fun _ => rfl⟩
  | cons i path ih =>
    obtain ⟨hi,tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨j,mem,same⟩ := cover.2 i hi
    obtain ⟨other,covered,len,eq⟩ := ih tail
    exact ⟨j::other,List.forall_mem_cons.mpr ⟨mem,covered⟩,by simp [len],
      fun s => by simp only [runFrom,same,eq]⟩

variable [BEq S] [LawfulBEq S] [Hashable S] [DecidableEq A]

/-- Search representatives to certify shortest routes or exclusions over
all allowed inputs. The goal can inspect the entire destination state. -/
theorem InputCover.route_sound (cover : m.InputCover allowed inputs)
    (limit : Nat) (goal : S → Bool) :
    RouteResult.Spec (fun path => (∀ i ∈ path, allowed i) ∧
      ∃ out, m.replay path = some out ∧ goal out.state)
      limit (m.findRoute inputs limit goal) := by
  let reaches := fun path => ∃ out, m.replay path = some out ∧ goal out.state
  have replace : ∀ path : List A, (∀ i ∈ path, allowed i) → reaches path →
      ∃ other, (∀ i ∈ other, i ∈ inputs) ∧ reaches other ∧ other.length = path.length := by
    rintro path valid ⟨out,run,issue⟩
    obtain ⟨other,mem,len,same⟩ := cover.replay path valid
    exact ⟨other,mem,⟨out,by simpa only [System.replay,same] using run,issue⟩,len⟩
  have spec := m.findRoute_sound (actions := inputs) (limit := limit) (goal := goal) rfl
  cases h : m.findRoute inputs limit goal <;> rw [h] at spec
  · obtain ⟨⟨mem,issue⟩,bound,shortest⟩ := spec
    refine ⟨⟨fun i m => cover.1 i (mem i m),issue⟩,bound,?_⟩
    rintro path ⟨keys,fail⟩
    obtain ⟨other,subset,ok,len⟩ := replace path keys fail
    exact len ▸ shortest other ⟨subset,ok⟩
  · rintro path ⟨keys,fail⟩
    obtain ⟨other,subset,ok,_⟩ := replace path keys fail
    exact spec other ⟨subset,ok⟩
  · rintro path ⟨keys,fail⟩
    obtain ⟨other,subset,ok,len⟩ := replace path keys fail
    exact len ▸ spec other ⟨subset,ok⟩
  · trivial

theorem InputCover.findStateIssue_sound {D : Type} (cover : m.InputCover allowed inputs)
    (issue : S → Option D) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ i ∈ path, allowed i) ∧
      ∃ out, m.replay path = some out ∧ (issue out.state).isSome)
      limit (m.findStateIssue issue inputs limit).route := by
  rw [m.findStateIssue_route]
  exact cover.route_sound limit _

end Gamelib.System
