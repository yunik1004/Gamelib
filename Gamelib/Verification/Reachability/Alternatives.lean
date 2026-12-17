import Gamelib.Verification.Reachability.Search

/-! Mark an input sequence and search for another path to the goal. -/

namespace Gamelib

namespace System
variable {S A E : Type} [DecidableEq A] (m : System S A E) (reference : List A)

private def advanceMatch (target : Array A) (pos : Option Nat) (a : A) : Option Nat := do
  let i ← pos
  if target[i]? = some a then some (i+1) else none

/-- Track how many inputs match a reference path. Divergence is permanent,
even if two paths reach the same game state. -/
def markPath : System (S × Option Nat) A E :=
  let advance := advanceMatch reference.toArray
  ⟨(m.initial,some 0),fun x a => (m.step x.1 a).map fun c =>
    ⟨(c.state,advance x.2 a),c.signals⟩⟩

private theorem mark_run (s : S) (pos : Option Nat) (xs : List A) :
    (m.markPath reference).runFrom (s,pos) xs =
      (m.runFrom s xs).map fun c =>
        ⟨(c.state,xs.foldl (advanceMatch reference.toArray) pos),c.signals⟩ := by
  induction xs generalizing s pos with
  | nil => rfl
  | cons a xs ih =>
    rw [runFrom,runFrom]
    have step : (m.markPath reference).step (s,pos) a =
        (m.step s a).map fun c => ⟨(c.state,advanceMatch reference.toArray pos a),c.signals⟩ := rfl
    rw [step]
    cases h : m.step s a with
    | none => simp
    | some c => cases tail : m.runFrom c.state xs <;> simp [ih,tail]

private theorem end_match (xs : List A) (pos : Option Nat) :
    xs.foldl (advanceMatch reference.toArray) pos = some reference.length ↔
      ∃ i, pos = some i ∧ i ≤ reference.length ∧ xs = reference.drop i := by
  induction xs generalizing pos with
  | nil =>
    cases pos <;> simp
    omega
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    cases pos with
    | none => simp [advanceMatch]
    | some i =>
      by_cases lt : i < reference.length
      · have drop := List.drop_eq_getElem_cons lt
        by_cases same : reference[i] = a
        · subst a
          simp [advanceMatch,lt,Nat.le_of_lt lt]
          rw [drop,List.cons.injEq]
          simp [show i+1 ≤ reference.length from lt]
        · simp [advanceMatch,lt,same]
          rw [drop,List.cons.injEq]
          simp [Ne.symm same]
      · have empty : reference.drop i = [] := List.drop_eq_nil_of_le (by omega)
        simp [advanceMatch,lt,empty]

theorem markPath_replay (path : List A) :
    ∃ pos, (pos = some reference.length ↔ path = reference) ∧
      (m.markPath reference).replay path =
        (m.replay path).map fun c => ⟨(c.state,pos),c.signals⟩ := by
  exact ⟨_,by simpa using end_match reference path (some 0),m.mark_run reference _ _ path⟩

variable [BEq S] [Hashable S]

/-- Find a shortest route other than the exact reference input list.
A strict prefix or extension can qualify if it satisfies the goal. -/
def otherRoute (actions : List A) (limit : Nat) (goal : S → Bool) :=
  (m.markPath reference).findRoute actions limit fun x =>
    goal x.1 && x.2 != some reference.length

theorem otherRoute_spec [LawfulBEq S] (actions : List A) (limit : Nat) (goal : S → Bool) :
    RouteResult.Spec (fun path => m.Reaches actions goal path ∧ path ≠ reference)
      limit (m.otherRoute reference actions limit goal) := by
  have cert := (m.markPath reference).findRoute_sound (actions := actions) (limit := limit)
    (goal := fun x => goal x.1 && x.2 != some reference.length) rfl
  apply RouteResult.Spec.transfer cert
  intro path
  obtain ⟨pos,same,run⟩ := m.markPath_replay reference path
  unfold Reaches
  rw [run]
  cases m.replay path <;> simp [same,and_assoc]

end System

end Gamelib
