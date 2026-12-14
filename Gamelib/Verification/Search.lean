import Gamelib.Logic.Contract

namespace Gamelib

namespace Check
variable {S T : Type}

/-- Lift a check on one subsystem to a shared model. -/
def on (rule : Check S) (read : T → S) : Check T :=
  ⟨rule.message, fun x => rule.test (read x)⟩

def when (rule : Check S) (guard : S → Bool) : Check S :=
  ⟨rule.message, fun x => !guard x || rule.test x⟩

def failures (rules : List (Check S)) (s : S) :=
  (rules.filter fun r => !r.test s).map Check.message

theorem failures_iff (rules : List (Check S)) (s : S) :
    failures rules s = [] ↔ ∀ r ∈ rules, r.test s = true := by
  simp [failures, List.filter_eq_nil_iff]

/-- Find a joint solution, even when every pair of rules has a different witness. -/
def solution (rules : List (Check S)) (domain : List S) :=
  domain.find? fun s => (failures rules s).isEmpty

theorem inconsistent_iff (rules : List (Check S)) (domain : List S) :
    solution rules domain = none ↔ ¬ ∃ s ∈ domain, ∀ r ∈ rules, r.test s = true := by
  simp [solution, List.find?_eq_none, ← failures_iff]

end Check

structure Trace (State Action Event : Type) where
  actions : List Action
  outcome : Change State Event
  deriving Repr

namespace System
variable {S A E : Type} (m : System S A E)

private def extend (choices : List A) (t : Trace S A E) : List (Trace S A E) :=
  choices.filterMap fun a => (m.step t.outcome.state a).map fun c =>
    ⟨t.actions ++ [a], ⟨c.state,t.outcome.signals ++ c.signals⟩⟩

/-- Keep distinct histories even when their final states coincide. -/
def frontier (choices : List A) : Nat → List (Trace S A E)
  | 0 => [⟨[],⟨m.initial,[]⟩⟩]
  | n+1 => (frontier choices n).flatMap (m.extend choices)

theorem run_append (s : S) (xs ys : List A) :
    m.runFrom s (xs ++ ys) = (do
      let left ← m.runFrom s xs
      let right ← m.runFrom left.state ys
      return ⟨right.state,left.signals ++ right.signals⟩) := by
  induction xs generalizing s with
  | nil => cases h : m.runFrom s ys <;> simp [runFrom,h]
  | cons a xs ih =>
    cases h : m.step s a with
    | none => simp [runFrom,h]
    | some c =>
      simp [List.cons_append,runFrom,h,ih]
      cases ht : m.runFrom c.state xs with
      | none => simp
      | some d =>
        cases hu : m.runFrom d.state ys <;> simp [hu,List.append_assoc]

theorem replay_frontier (choices : List A) (n : Nat) (t : Trace S A E)
    (h : t ∈ m.frontier choices n) : m.replay t.actions = some t.outcome := by
  induction n generalizing t with
  | zero => simp [frontier] at h; subst t; rfl
  | succ n ih =>
    simp only [frontier,List.mem_flatMap,extend,List.mem_filterMap,Option.map_eq_some_iff] at h
    obtain ⟨p,hp,a,_,c,step,rfl⟩ := h
    have prev := ih p hp
    unfold replay at *
    simp [run_append,prev,runFrom,step]

private def scan (choices : List A) (ok : Trace S A E → Bool)
    (layer : List (Trace S A E)) : Nat → Option (Trace S A E)
  | 0 => layer.find? (fun t => !ok t)
  | n+1 =>
    if layer.isEmpty then none else
    match layer.find? (fun t => !ok t) with
    | some t => some t
    | none => scan choices ok (layer.flatMap (m.extend choices)) n

/-- Search by length, then by the supplied action order. Include the empty input. -/
def counterexample (choices : List A) (limit : Nat) (ok : Trace S A E → Bool) :=
  m.scan choices ok (m.frontier choices 0) limit

private theorem scan_sound (choices : List A) (ok : Trace S A E → Bool)
    (t : Trace S A E) (k n : Nat)
    (h : m.scan choices ok (m.frontier choices k) n = some t) :
    m.replay t.actions = some t.outcome ∧ ok t = false := by
  induction n generalizing k with
  | zero =>
    rw [scan] at h
    exact ⟨m.replay_frontier choices k t (List.mem_of_find?_eq_some h),
      by simpa using List.find?_some h⟩
  | succ n ih =>
    rw [scan] at h
    split at h
    · contradiction
    · split at h
      · rename_i hit
        cases h
        exact ⟨m.replay_frontier choices k _ (List.mem_of_find?_eq_some hit),
          by simpa using List.find?_some hit⟩
      · exact ih (k+1) h

private theorem scan_none (choices : List A) (ok : Trace S A E → Bool)
    (k n : Nat) : m.scan choices ok (m.frontier choices k) n = none ↔
    ∀ i ≤ n, ∀ t ∈ m.frontier choices (k+i), ok t = true := by
  induction n generalizing k with
  | zero => simp [scan,List.find?_eq_none]
  | succ n ih =>
    have step : (∀ i ≤ n+1, ∀ t ∈ m.frontier choices (k+i), ok t = true) ↔
        (∀ t ∈ m.frontier choices k, ok t = true) ∧
        ∀ i ≤ n, ∀ t ∈ m.frontier choices (k+1+i), ok t = true := by
      constructor
      · intro h
        exact ⟨h 0 (by omega),fun i hi => by
          rw [show k+1+i = k+(i+1) by omega]
          exact h (i+1) (by omega)⟩
      · rintro ⟨base,next⟩ (_|i) hi
        · exact base
        · rw [show k+i.succ = k+1+i by omega]
          exact next i (by omega)
    rw [step, ← ih, scan, frontier]
    cases layer : m.frontier choices k with
    | nil => cases n <;> simp [scan]
    | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hit
        have bad := List.find?_some hit
        have mem := List.mem_of_find?_eq_some hit
        exact iff_of_false (by simp) (fun h => by simp [h.1 _ mem] at bad)
      · rename_i missing
        simp only [List.find?_eq_none,Bool.not_eq_true',Bool.not_eq_false] at missing
        exact ⟨fun h => ⟨missing,h⟩,fun h => h.2⟩

def violation (choices : List A) (limit : Nat) (rules : List (Check S)) :=
  m.counterexample choices limit fun t => (Check.failures rules t.outcome.state).isEmpty

theorem counterexample_sound {choices : List A} {limit : Nat} {ok : Trace S A E → Bool}
    {t : Trace S A E} (h : m.counterexample choices limit ok = some t) :
    m.replay t.actions = some t.outcome ∧ ok t = false := by
  exact m.scan_sound choices ok t 0 limit h

theorem counterexample_none (choices : List A) (limit : Nat) (ok : Trace S A E → Bool) :
    m.counterexample choices limit ok = none ↔
      ∀ n ≤ limit, ∀ t ∈ m.frontier choices n, ok t = true := by
  simpa [counterexample] using m.scan_none choices ok 0 limit

/-- Synchronize shared inputs. A rejection on either side cancels both updates. -/
def sync {T F : Type} (other : System T A F) : System (S × T) A (E ⊕ F) :=
  ⟨(m.initial,other.initial),fun (s,t) a => do
    let left ← m.step s a
    let right ← other.step t a
    return ⟨(left.state,right.state), left.signals.map Sum.inl ++ right.signals.map Sum.inr⟩⟩

/-- Expose a disagreement even when the synchronized system rejects the input. -/
def disagreement {T F : Type} (other : System T A F) (choices : List A) (limit : Nat) :=
  let mismatch := fun (s : S × T) a =>
    (m.step s.1 a).isSome != (other.step s.2 a).isSome
  (m.sync other |>.counterexample choices limit fun t =>
    !choices.any (mismatch t.outcome.state)).bind fun t =>
      (choices.find? (mismatch t.outcome.state)).map fun a => (t.actions,a)

/-- Every successful replay over the given alphabet occurs in the corresponding layer. -/
theorem frontier_complete (choices xs : List A) (out : Change S E)
    (allowed : ∀ a ∈ xs, a ∈ choices) (run : m.replay xs = some out) :
    Trace.mk xs out ∈ m.frontier choices xs.length := by
  rw [← List.reverse_reverse xs] at *
  generalize xs.reverse = ys at *
  induction ys generalizing out with
  | nil =>
    simp [replay,runFrom] at run
    simp [frontier,← run]
  | cons a ys ih =>
    simp only [List.reverse_cons] at *
    unfold replay at run
    rw [run_append] at run
    cases prefixRun : m.runFrom m.initial ys.reverse with
    | none => simp [prefixRun] at run
    | some prev =>
      cases step : m.step prev.state a with
      | none => simp [prefixRun,runFrom,step] at run
      | some c =>
        simp [prefixRun,runFrom,step] at run
        subst out
        rw [List.length_append,List.length_singleton,frontier]
        apply List.mem_flatMap.mpr
        refine ⟨_,ih prev (fun b hb => allowed b (List.mem_append_left _ hb)) prefixRun,?_⟩
        apply List.mem_filterMap.mpr
        exact ⟨a,allowed a (by simp),by simp [step]⟩

theorem safe_replay {choices xs : List A} {limit : Nat} {ok : Trace S A E → Bool}
    (clean : m.counterexample choices limit ok = none) (short : xs.length ≤ limit)
    (allowed : ∀ a ∈ xs, a ∈ choices) {out : Change S E} (run : m.replay xs = some out) :
    ok ⟨xs,out⟩ = true :=
  (m.counterexample_none choices limit ok).mp clean _ short _ (m.frontier_complete choices xs out allowed run)

/-- Check contracts on accepted actions. Use disagreement to diagnose rejected inputs. -/
def breach (choices : List A) (limit : Nat) (rules : List (Contract S A E)) :=
  (m.counterexample choices limit fun t => (m.monitor rules t.actions).isOk).bind fun t =>
    match m.monitor rules t.actions with
    | .error failure => some (t.actions,failure)
    | .ok _ => none

end System
end Gamelib
