import Gamelib.Core.Foundation.Checks
import Gamelib.Simulation.Dynamics.Basic

/-! Enumerate accepted histories up to an input limit and replay counterexamples. -/

namespace Gamelib

namespace Check
variable {S : Type}

/-- Find a joint solution, even when every pair of rules has a different witness. -/
def solution (rules : List (Check S)) (domain : List S) :=
  domain.find? (passes rules)

theorem inconsistent_iff (rules : List (Check S)) (domain : List S) :
    solution rules domain = none ↔ ¬ ∃ s ∈ domain, ∀ r ∈ rules, r.test s = true := by
  simp [solution, List.find?_eq_none, ← passes_iff]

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

-- Store both lists newest first so each child shares its parent's history.
private def extendRev (choices : List A) (t : Trace S A E) : List (Trace S A E) :=
  choices.filterMap fun a => (m.step t.outcome.state a).map fun c =>
    ⟨a :: t.actions, ⟨c.state,c.signals.reverseAux t.outcome.signals⟩⟩

private def restore (t : Trace S A E) : Trace S A E :=
  ⟨t.actions.reverse, ⟨t.outcome.state,t.outcome.signals.reverse⟩⟩

private theorem restore_extendRev (choices : List A) (t : Trace S A E) :
    (m.extendRev choices t).map restore = m.extend choices (restore t) := by
  induction choices with
  | nil => rfl
  | cons a rest ih =>
    cases h : m.step t.outcome.state a <;>
      simp [extendRev,extend,restore,h,List.reverseAux_eq] at ih ⊢ <;> exact ih

private def collectFrontier (choices : List A) (layer : List (Trace S A E)) :
    Nat → List (Trace S A E)
  | 0 => layer.map restore
  | n+1 => if layer.isEmpty then [] else
      collectFrontier choices (layer.flatMap (m.extendRev choices)) n

private theorem collectFrontier_eq (choices : List A) (n depth : Nat)
    (layer : List (Trace S A E)) (h : layer.map restore = m.frontier choices depth) :
    m.collectFrontier choices layer n = m.frontier choices (depth + n) := by
  induction n generalizing depth layer with
  | zero => exact h
  | succ n ih =>
    rw [collectFrontier]
    split
    · rename_i empty
      simp at empty
      subst layer
      simp at h
      have stop (k : Nat) : m.frontier choices (depth + k) = [] := by
        induction k with
        | zero => exact h
        | succ k prev => simp [frontier,prev]
      exact (stop (n+1)).symm
    · rw [Nat.add_comm n 1,← Nat.add_assoc]
      apply ih
      rw [frontier,← h]
      simp [List.map_flatMap,List.flatMap_map,restore_extendRev]

private def frontierTR (choices : List A) (n : Nat) :=
  m.collectFrontier choices [⟨[],⟨m.initial,[]⟩⟩] n

@[csimp] private theorem frontier_eq : @frontier = @frontierTR := by
  funext S A E m choices n
  simpa only [Nat.zero_add,frontierTR] using
    (collectFrontier_eq m choices n 0 [⟨[],⟨m.initial,[]⟩⟩] rfl).symm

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

section Results
variable {R : Type} (choices : List A) (evaluate : Trace S A E → Option R)

private def scanResult (layer : List (Trace S A E)) : Nat → Option (Trace S A E × R)
  | 0 => layer.findSome? (fun t => (evaluate t).map (t,·))
  | n+1 =>
    if layer.isEmpty then none else
    match layer.findSome? (fun t => (evaluate t).map (t,·)) with
    | some hit => some hit
    | none => scanResult (layer.flatMap (m.extend choices)) n

/-- Keep the first successful result and its trace. Try the empty trace first,
then increasing lengths through the limit, breaking ties by action order. -/
def findTraceResult (choices : List A) (limit : Nat) (evaluate : Trace S A E → Option R) :=
  m.scanResult choices evaluate (m.frontier choices 0) limit

theorem findTraceResult_eq (choices : List A) (limit : Nat) (evaluate : Trace S A E → Option R) :
    m.findTraceResult choices limit evaluate =
      (m.counterexample choices limit (fun t => (evaluate t).isNone)).bind
        (fun t => (evaluate t).map (t,·)) := by
  let ok := fun t => (evaluate t).isNone
  have layerEq (layer : List (Trace S A E)) :
      layer.findSome? (fun t => (evaluate t).map (t,·)) =
        (layer.find? (fun t => !ok t)).bind (fun t => (evaluate t).map (t,·)) := by
    induction layer with
    | nil => rfl
    | cons t ts ih =>
      cases h : evaluate t <;> simp [List.findSome?,List.find?,ok,h] at ih ⊢ <;> assumption
  unfold findTraceResult counterexample
  generalize m.frontier choices 0 = layer
  induction limit generalizing layer with
  | zero =>
    rw [scanResult,scan,layerEq]
  | succ n ih =>
    rw [scanResult,scan,layerEq]
    split
    · rfl
    · cases h : layer.find? (fun t => !ok t) with
      | none => exact ih _
      | some t =>
        have hit := List.find?_some h
        cases ev : evaluate t <;> simp [ok,ev] at hit ⊢

end Results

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
  m.counterexample choices limit fun t => Check.passes rules t.outcome.state

theorem counterexample_sound {choices : List A} {limit : Nat} {ok : Trace S A E → Bool}
    {t : Trace S A E} (h : m.counterexample choices limit ok = some t) :
    m.replay t.actions = some t.outcome ∧ ok t = false := by
  exact m.scan_sound choices ok t 0 limit h

theorem counterexample_none (choices : List A) (limit : Nat) (ok : Trace S A E → Bool) :
    m.counterexample choices limit ok = none ↔
      ∀ n ≤ limit, ∀ t ∈ m.frontier choices n, ok t = true := by
  simpa [counterexample] using m.scan_none choices ok 0 limit

/-- Replay a successful trace and recover its exact evaluation. -/
theorem findTraceResult_sound {R : Type} {choices : List A} {limit : Nat}
    {evaluate : Trace S A E → Option R} {t : Trace S A E} {result : R}
    (h : m.findTraceResult choices limit evaluate = some (t, result)) :
    m.replay t.actions = some t.outcome ∧ evaluate t = some result := by
  rw [findTraceResult_eq] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, hit, _, value, rfl, rfl⟩ := h
  exact ⟨(m.counterexample_sound hit).1, value⟩

/-- Failure rules out a successful evaluation on every accepted history up to the limit. -/
theorem findTraceResult_none {R : Type} (choices : List A) (limit : Nat)
    (evaluate : Trace S A E → Option R) :
    m.findTraceResult choices limit evaluate = none ↔
      ∀ n ≤ limit, ∀ t ∈ m.frontier choices n, evaluate t = none := by
  rw [findTraceResult_eq]
  have spec := m.counterexample_none choices limit (fun t => (evaluate t).isNone)
  simp only [Option.isNone_iff_eq_none] at spec
  rw [← spec]
  cases h : m.counterexample choices limit (fun t => (evaluate t).isNone) with
  | none => simp
  | some t =>
    have found := (m.counterexample_sound h).2
    cases value : evaluate t <;> simp [value] at found ⊢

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

end System
end Gamelib
