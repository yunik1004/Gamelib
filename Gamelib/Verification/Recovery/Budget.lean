import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Recovery.Paths

/-! Check a return budget and find a shortest setup that exceeds it. -/

namespace Gamelib.System

variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)
variable [DecidableEq A]

/-- Exact bounded check used if the route certificate cannot be verified. -/
private def boundedEscape (actions : List A) (goal : S → Bool) : Nat → S → Bool
  | 0, s => goal s
  | n+1, s => goal s || actions.any fun a =>
    (m.step s a).any fun c => boundedEscape actions goal n c.state

omit [BEq S] [Hashable S] [DecidableEq A] in
private theorem boundedEscape_iff (actions : List A) (goal : S → Bool) (n : Nat) (s : S) :
    m.boundedEscape actions goal n s ↔
      ∃ path, path.length ≤ n ∧ m.Escapes actions goal s path := by
  induction n generalizing s with
  | zero => simp [boundedEscape,Escapes,runFrom]
  | succ n ih =>
    simp only [boundedEscape,Bool.or_eq_true,List.any_eq_true,Option.any_eq_true,ih]
    constructor
    · rintro (done | ⟨a,key,c,step,path,le,allowed,out,run,yes⟩)
      · exact ⟨[],by simp,by simp,⟨s,[]⟩,rfl,done⟩
      · exact ⟨a::path,by simpa using le,List.forall_mem_cons.mpr ⟨key,allowed⟩,
          ⟨out.state,c.signals ++ out.signals⟩,by simp [runFrom,step,run],yes⟩
    · rintro ⟨_|⟨a,path⟩,le,allowed,out,run,yes⟩
      · simp [runFrom] at run
        cases run
        exact .inl yes
      · cases step : m.step s a with
        | none => simp [runFrom,step] at run
        | some c =>
          cases tail : m.runFrom c.state path with
          | none => simp [runFrom,step,tail] at run
          | some last =>
            simp [runFrom,step,tail] at run
            cases run
            rw [List.forall_mem_cons] at allowed
            exact .inr ⟨a,allowed.1,c,step,path,by simpa using le,allowed.2,last,tail,yes⟩

/-- Test a continuation budget from a supplied state, including the empty path. -/
def canEscape (actions : List A) (goal : S → Bool) (budget : Nat) (s : S) : Bool :=
  match ({m with initial := s}).findRoute actions budget goal with
  | .found _ => true
  | .unreachable | .cutoff => false
  | .invalidCertificate => m.boundedEscape actions goal budget s

theorem canEscape_iff [LawfulBEq S] (actions : List A) (goal : S → Bool) (budget : Nat) (s : S) :
    m.canEscape actions goal budget s ↔
      ∃ path, path.length ≤ budget ∧ m.Escapes actions goal s path := by
  have eq (path : List A) :
      ({m with initial := s}).Reaches actions goal path ↔ m.Escapes actions goal s path := by
    simp only [Reaches,Escapes,replay_from]
  unfold canEscape
  cases h : ({m with initial := s}).findRoute actions budget goal with
  | found path =>
    have hit := ({m with initial := s}).findRoute_sound h
    exact iff_of_true rfl ⟨path,hit.2.1,(eq path).mp hit.1⟩
  | unreachable =>
    refine iff_of_false (by simp) ?_
    rintro ⟨path,_,ok⟩
    exact ({m with initial := s}).findRoute_sound h path ((eq path).mpr ok)
  | cutoff =>
    refine iff_of_false (by simp) ?_
    rintro ⟨path,le,ok⟩
    exact Nat.not_lt.mpr le (({m with initial := s}).findRoute_sound h path ((eq path).mpr ok))
  | invalidCertificate => exact m.boundedEscape_iff actions goal budget s

/-- A setup reaches a trigger with no permitted continuation within its budget.
The goal can compare the endpoint with the state that triggered the obligation. -/
def MissesRecovery (actions : List A) (trigger : S → Bool) (goal : S → S → Bool)
    (budget : S → Nat) (allow : S → A → Change S E → Bool) (setup : List A) : Prop :=
  (∀ a ∈ setup, a ∈ actions) ∧ ∃ out, m.replay setup = some out ∧ trigger out.state ∧
    ∀ rest, (m.permitting allow).Escapes actions (goal out.state) out.state rest →
      budget out.state < rest.length

/-- Find the shortest setup that misses its input budget. The setup limit
and the continuation budget are independent. -/
def recoveryMiss (actions : List A) (limit : Nat) (trigger : S → Bool)
    (goal : S → S → Bool) (budget : S → Nat)
    (allow : S → A → Change S E → Bool := fun _ _ _ => true) :=
  m.findRoute actions limit fun s =>
    trigger s && !(m.permitting allow).canEscape actions (goal s) (budget s) s

theorem recoveryMiss_sound [LawfulBEq S] (actions : List A) (limit : Nat) (trigger : S → Bool)
    (goal : S → S → Bool) (budget : S → Nat)
    (allow : S → A → Change S E → Bool := fun _ _ _ => true) :
    RouteResult.Spec (m.MissesRecovery actions trigger goal budget allow) limit
      (m.recoveryMiss actions limit trigger goal budget allow) := by
  unfold recoveryMiss
  apply RouteResult.Spec.transfer (m.findRoute_sound rfl)
  intro path
  simp only [Reaches,MissesRecovery,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,canEscape_iff,not_exists,not_and]
  grind

/-- An exhaustive pass covers every setup. A cutoff still covers setups
through the inclusive search limit, regardless of the continuation budget. -/
theorem recoveryMiss_pass [LawfulBEq S] {actions : List A} {limit : Nat} {trigger : S → Bool}
    {goal : S → S → Bool} {budget : S → Nat} {allow : S → A → Change S E → Bool}
    {path : List A} {out : Change S E}
    (pass : m.recoveryMiss actions limit trigger goal budget allow = .unreachable ∨
      m.recoveryMiss actions limit trigger goal budget allow = .cutoff ∧ path.length ≤ limit)
    (keys : ∀ a ∈ path, a ∈ actions) (run : m.replay path = some out) (yes : trigger out.state) :
    ∃ rest, rest.length ≤ budget out.state ∧
      (m.permitting allow).Escapes actions (goal out.state) out.state rest := by
  have spec := m.recoveryMiss_sound actions limit trigger goal budget allow
  apply Classical.byContradiction
  intro no
  have miss : m.MissesRecovery actions trigger goal budget allow path :=
    ⟨keys,out,run,yes,fun rest esc => Nat.lt_of_not_ge (fun le => no ⟨rest,le,esc⟩)⟩
  rcases pass with h | ⟨h,bound⟩
  · rw [h] at spec
    exact spec path miss
  · rw [h] at spec
    exact Nat.not_lt.mpr bound (spec path miss)

end Gamelib.System
