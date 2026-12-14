import Gamelib.Space.Navigation

namespace Gamelib
/-- A path of any finite length. A terminal state needs no further moves. -/
inductive PathTo {S : Type} (next : S → List S) : S → S → Prop where
  | here (s : S) : PathTo next s s
  | step {s t u : S} : t ∈ next s → PathTo next t u → PathTo next s u

namespace PathTo
variable {S : Type} {next : S → List S} {s t : S}

theorem stays (p : PathTo next s t) (P : S → Prop) (start : P s)
    (closed : ∀ x, P x → ∀ y ∈ next x, P y) : P t := by
  induction p with
  | here => exact start
  | step h _ ih => exact ih (closed _ start _ h)

end PathTo

/-- A finite inductive invariant with a decreasing escape edge for each non-goal. -/
structure Progress (S : Type) where
  states : List S
  next : S → List S
  goal : S → Bool
  rank : S → Nat

namespace Progress
variable {S : Type} [DecidableEq S] (m : Progress S)

def faults := m.states.filter fun s =>
  !(m.next s).all m.states.contains ||
  !(m.goal s || (m.next s).any (fun t => m.rank t < m.rank s))

def valid : Prop := ∀ s ∈ m.states, (∀ t ∈ m.next s, t ∈ m.states) ∧
  (m.goal s = true ∨ ∃ t ∈ m.next s, m.rank t < m.rank s)

theorem checked (ok : m.faults = []) : m.valid := by
  intro s hs
  have h : s ∉ m.faults := by rw [ok]; simp
  simp [faults, hs] at h
  refine ⟨h.1, ?_⟩
  cases e : m.goal s with
  | true => exact .inl rfl
  | false => exact .inr (h.2 e)

def SoftlockFree (start : S) : Prop := ∀ s, PathTo m.next start s →
  ∃ t, PathTo m.next s t ∧ m.goal t = true

omit [DecidableEq S] in
theorem escape (v : m.valid) (s : S) (hs : s ∈ m.states) :
    ∃ t, PathTo m.next s t ∧ m.goal t = true := by
  rcases (v s hs).2 with h | ⟨t, ht, lt⟩
  · exact ⟨s, .here _, h⟩
  · obtain ⟨u, path, done⟩ := escape v t ((v s hs).1 t ht)
    exact ⟨u, .step ht path, done⟩
termination_by m.rank s

omit [DecidableEq S] in
theorem safe (v : m.valid) {start : S} (h : start ∈ m.states) : m.SoftlockFree start := by
  intro s p
  exact m.escape v s (p.stays (· ∈ m.states) h fun x hx => (v x hx).1)

end Progress
end Gamelib
