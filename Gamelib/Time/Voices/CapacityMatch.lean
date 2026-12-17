/-! Combine exact channel counts and lower bounds across recorded scenes. -/

namespace Gamelib.VoicePool

/-- A loss fixes the capacity. Without losses the recording gives a lower bound. -/
inductive CapacityMatch where
  | exact (channels : Nat)
  | atLeast (channels : Nat)
  deriving Repr, DecidableEq

def CapacityMatch.accepts (result : CapacityMatch) (channels : Nat) : Bool :=
  match result with
  | .exact n => channels == n
  | .atLeast n => n ≤ channels

namespace CapacityMatch

/-- Keep the tighter constraint or return none if no channel count meets both. -/
def intersect : CapacityMatch → CapacityMatch → Option CapacityMatch
  | .atLeast n, .atLeast m => some (.atLeast (max n m))
  | .exact n, b => if b.accepts n then some (.exact n) else none
  | a, .exact m => if a.accepts m then some (.exact m) else none

theorem intersect_accepts (a b : CapacityMatch) (k : Nat) :
    (a.intersect b).any (·.accepts k) ↔ a.accepts k ∧ b.accepts k := by
  cases a <;> cases b <;> simp [intersect,accepts,Nat.max_le] <;> split <;> simp <;> omega

private theorem tighter {a b r : CapacityMatch} (h : a.intersect b = some r) :
    r = a ∨ r = b := by
  cases a <;> cases b <;> simp [intersect] at h <;> grind

/-- Report a failed scene check or two successful checks with disjoint capacities. -/
inductive Issue (S E : Type) where
  | invalid (scene : S) (reason : E)
  | conflict (left : S) (a : CapacityMatch) (right : S) (b : CapacityMatch)
  deriving Repr, DecidableEq

variable {S E : Type} (infer : S → Except E CapacityMatch)

/-- Each named scene belongs to the input and produced the reported result.
For a conflict, no capacity satisfies both reported constraints. -/
def Issue.Explains (scenes : List S) : Issue S E → Prop
  | .invalid s reason => s ∈ scenes ∧ infer s = .error reason
  | .conflict s a t b => s ∈ scenes ∧ infer s = .ok a ∧ t ∈ scenes ∧ infer t = .ok b ∧
      ∀ k, ¬ (a.accepts k ∧ b.accepts k)

private theorem liftIssue {xs ys : List S} {e : Issue S E} (sub : xs ⊆ ys)
    (h : e.Explains infer xs) : e.Explains infer ys := by
  cases e <;> simp only [Issue.Explains] at * <;> grind

private def scan (source : S) (current : CapacityMatch) : List S → Except (Issue S E) CapacityMatch
  | [] => .ok current
  | s :: rest =>
    match infer s with
    | .error e => .error (.invalid s e)
    | .ok next =>
      match current.intersect next with
      | none => .error (.conflict source current s next)
      | some r => scan (if r == current then source else s) r rest

/-- Check scenes in input order, stopping at the first failure or conflict.
Keep the earliest source of equal constraints. An empty list allows all capacities. -/
def shared (scenes : List S) : Except (Issue S E) CapacityMatch :=
  match scenes with
  | [] => .ok (.atLeast 0)
  | s :: rest =>
    match infer s with
    | .error reason => .error (.invalid s reason)
    | .ok first => scan infer s first rest

private theorem scan_spec (source : S) (current : CapacityMatch) (rest : List S)
    (origin : infer source = .ok current) :
    match scan infer source current rest with
    | .error e => e.Explains infer (source :: rest)
    | .ok r => ∀ k, r.accepts k ↔ current.accepts k ∧
        ∀ s ∈ rest, (infer s).toOption.any (·.accepts k) := by
  induction rest generalizing source current with
  | nil => simp [scan]
  | cons s rest ih =>
    rw [scan]
    cases h : infer s with
    | error reason => simp [Issue.Explains,h]
    | ok next =>
      dsimp only
      cases m : current.intersect next with
      | none =>
        have bad (k : Nat) := intersect_accepts current next k
        simp [m] at bad
        simpa [Issue.Explains,origin,h] using bad
      | some r =>
        let src := if r == current then source else s
        have fromScene : infer src = .ok r := by
          have := tighter m
          unfold src
          split <;> grind
        have spec := ih src r fromScene
        change match scan infer src r rest with
          | .error e => e.Explains infer (source :: s :: rest)
          | .ok result => ∀ k, result.accepts k ↔ current.accepts k ∧
              ∀ x ∈ s :: rest, (infer x).toOption.any (·.accepts k)
        cases eq : scan infer src r rest with
        | error e =>
          rw [eq] at spec
          apply liftIssue infer _ spec
          intro x hx
          simp only [List.mem_cons] at *
          unfold src at hx
          split at hx <;> grind
        | ok result =>
          rw [eq] at spec
          intro k
          have both := intersect_accepts current next k
          rw [m] at both
          simp only [Option.any_some] at both
          rw [spec k,both,List.forall_mem_cons,h]
          simp [and_assoc,Except.toOption]

/-- Successful results describe the intersection. Failures identify the actual
input scenes and their incompatible results or the original error. -/
theorem shared_spec (scenes : List S) :
    match shared infer scenes with
    | .error e => e.Explains infer scenes
    | .ok r => ∀ k, r.accepts k ↔ ∀ s ∈ scenes, (infer s).toOption.any (·.accepts k) := by
  cases scenes with
  | nil => simp [shared,accepts]
  | cons s rest =>
    rw [shared]
    cases h : infer s with
    | error e => simp [Issue.Explains,h]
    | ok first =>
      have spec := scan_spec infer s first rest h
      dsimp only
      cases eq : scan infer s first rest <;> rw [eq] at spec
      · exact spec
      · simpa [h,Except.toOption] using spec

theorem shared_accepts (scenes : List S) (k : Nat) :
    (shared infer scenes).toOption.any (·.accepts k) ↔
      ∀ s ∈ scenes, (infer s).toOption.any (·.accepts k) := by
  have spec := shared_spec infer scenes
  cases h : shared infer scenes with
  | ok r =>
    rw [h] at spec
    exact spec k
  | error e =>
    rw [h] at spec
    refine iff_of_false (by simp [Except.toOption]) ?_
    intro all
    cases e with
    | invalid s reason =>
      obtain ⟨mem,bad⟩ := spec
      simpa [bad,Except.toOption] using all s mem
    | conflict s a t b =>
      obtain ⟨ms,hs,mt,ht,bad⟩ := spec
      exact bad k ⟨by simpa [hs,Except.toOption] using all s ms,
        by simpa [ht,Except.toOption] using all t mt⟩

end CapacityMatch
end Gamelib.VoicePool
