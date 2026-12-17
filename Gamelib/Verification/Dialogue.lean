import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Reachability.Search
import Gamelib.Simulation.Dialogue

namespace Gamelib.Dialogue.Script

variable {N S A P K R E : Type} [DecidableEq A]
  (d : Script N S A P K R E) (actions : List A)

def inputs : List (Input A) := .advance :: actions.map Input.choose

/-- A playable path to an empty, ambiguous or incompletely listed menu. -/
def HasProblem (path : List (Input A)) : Prop :=
  ∃ out, d.system.replay path = some out ∧ (d.problem? actions out.state).isSome

private theorem shorten (goal : N × S → Bool)
    (covers : ∀ s, (d.problem? actions s).isSome → goal s)
    (s : N × S) (path : List (Input A)) (out : Change (N × S) E)
    (run : d.system.runFrom s path = some out) (bad : goal out.state) :
    ∃ xs : List (Input A), xs.length ≤ path.length ∧ (∀ i ∈ xs, i ∈ inputs actions) ∧
      ∃ c, d.system.runFrom s xs = some c ∧ goal c.state := by
  induction path generalizing s out with
  | nil => exact ⟨[],by simp,by simp,out,run,bad⟩
  | cons a rest ih =>
    cases check : d.problem? actions s with
    | some err => exact ⟨[],by simp,by simp,⟨s,[]⟩,rfl,covers s (by simp [check])⟩
    | none =>
      cases step : d.system.step s a with
      | none => simp [System.runFrom,step] at run
      | some c =>
        cases tail : d.system.runFrom c.state rest with
        | none => simp [System.runFrom,step,tail] at run
        | some last =>
          simp [System.runFrom,step,tail] at run
          subst out
          obtain ⟨xs,le,allowed,r,result,problem⟩ := ih _ _ tail bad
          exact ⟨a::xs,by simp [le],List.forall_mem_cons.mpr
            ⟨d.step_covered actions s check a c step,allowed⟩,⟨r.state,c.signals ++ r.signals⟩,
            by simp [System.runFrom,step,result],problem⟩

variable [BEq N] [Hashable N] [BEq S] [Hashable S]

/-- Search reachable dialogue states, including the opening page at depth zero. -/
def audit (limit : Nat) : RouteResult (Input A) :=
  d.system.findRoute (inputs actions) limit fun s => (d.problem? actions s).isSome

/-- Search for a custom fault. Include menu errors in the predicate to cover
playable paths even when the action list omits an input. -/
theorem auditWhere_spec [LawfulBEq N] [LawfulBEq S] (limit : Nat) (goal : N × S → Bool)
    (covers : ∀ s, (d.problem? actions s).isSome → goal s) :
    RouteResult.Spec (fun path => ∃ out, d.system.replay path = some out ∧ goal out.state)
      limit (d.system.findRoute (inputs actions) limit goal) := by
  have reduce (path) (bad : ∃ out, d.system.replay path = some out ∧ goal out.state) :
      ∃ xs, xs.length ≤ path.length ∧ d.system.Reaches (inputs actions) goal xs := by
    obtain ⟨out,run,h⟩ := bad
    obtain ⟨xs,le,allowed,hit⟩ := d.shorten actions goal covers d.system.initial path out run h
    exact ⟨xs,le,allowed,hit⟩
  have spec := d.system.findRoute_sound (actions := inputs actions) (limit := limit)
    (goal := goal) (result := d.system.findRoute (inputs actions) limit goal) rfl
  unfold System.RouteSpec at spec
  cases eq : d.system.findRoute (inputs actions) limit goal <;> rw [eq] at spec
  case found path =>
    obtain ⟨⟨_,hit⟩,le,shortest⟩ := spec
    refine ⟨hit,le,?_⟩
    intro other bad
    obtain ⟨xs,h,ok⟩ := reduce other bad
    exact Nat.le_trans (shortest xs ok) h
  case unreachable =>
    intro path bad
    obtain ⟨xs,_,ok⟩ := reduce path bad
    exact spec xs ok
  case cutoff =>
    intro path bad
    obtain ⟨xs,h,ok⟩ := reduce path bad
    exact Nat.lt_of_lt_of_le (spec xs ok) h
  case invalidCertificate => trivial

/-- Shortest paths and exclusions cover every playable input. An omitted action
already fails the check at the menu offering it. -/
theorem audit_spec [LawfulBEq N] [LawfulBEq S] (limit : Nat) :
    RouteResult.Spec (d.HasProblem actions) limit (d.audit actions limit) := by
  exact d.auditWhere_spec actions limit (fun s => (d.problem? actions s).isSome) (fun _ h => h)

/-- Once the audit exhausts reachable states, every reachable menu has
a visible reply and each displayed input selects exactly one reply. -/
theorem audit_unreachable [LawfulBEq N] [LawfulBEq S] {limit : Nat}
    (clear : d.audit actions limit = .unreachable) {s : N × S} (seen : d.system.Reachable s) :
    (d.isMenu s.1 → d.choices s ≠ []) ∧
      ∀ row ∈ d.choices s, (d.step s (.choose row.1)).isSome ∧ row.1 ∈ actions := by
  have spec := d.audit_spec actions limit
  rw [clear] at spec
  have trace : ∃ path events, d.system.replay path = some ⟨s,events⟩ := by
    induction seen with
    | start => exact ⟨[],[],rfl⟩
    | @next prev a c _ step ih =>
      obtain ⟨path,events,run⟩ := ih
      unfold System.replay at *
      exact ⟨path ++ [a],events ++ c.signals,by simp [System.run_append,run,System.runFrom,step]⟩
  obtain ⟨path,events,run⟩ := trace
  apply (d.problem_none actions s).mp
  cases h : d.problem? actions s with
  | none => rfl
  | some issue => exact (spec path ⟨_,run,by simp [h]⟩).elim

end Gamelib.Dialogue.Script
