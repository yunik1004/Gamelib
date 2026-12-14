import Gamelib.Logic.Contract
import Gamelib.Verification.Observation

namespace Gamelib

namespace Check
variable {S : Type}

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

private def contractIssue (rules : List (Contract S A E)) (s : S) (a : A) :
    Option (Change S E) → Option Unit
  | none => none
  | some out => if rules.all (fun r => r.test s a out) then none else some ()

private theorem issue_iff_monitor (rules : List (Contract S A E)) (i : Nat)
    {s : S} {path : List A} {out : Change S E} (run : m.runFrom s path = some out) :
    (m.firstInputIssue (contractIssue rules) s path).isSome ↔
      ∃ f, m.monitorFrom rules i s path = .error f := by
  induction path generalizing s i out with
  | nil => simp [firstInputIssue,monitorFrom]
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [runFrom,step] at run
    | some c =>
      cases tail : m.runFrom c.state rest with
      | none => simp [runFrom,step,tail] at run
      | some last =>
        by_cases pass : ∀ r ∈ rules, r.test s a c = true
        · simp [firstInputIssue,contractIssue,step,monitorFrom,ite_eq_left pass]
          rw [ih (i+1) tail]
          cases m.monitorFrom rules (i+1) c.state rest <;> simp [Functor.map,Except.map]
        · simp [firstInputIssue,contractIssue,step,monitorFrom,ite_eq_right pass,throw]
          exact ⟨_,rfl⟩

private theorem issue_at_end {s : S} {path : List A} {out c : Change S E} {a : A}
    {rules : List (Contract S A E)} (run : m.runFrom s path = some out)
    (step : m.step out.state a = some c)
    (failed : ¬ ∀ r ∈ rules, r.test out.state a c = true) :
    (m.firstInputIssue (contractIssue rules) s (path ++ [a])).isSome := by
  induction path generalizing s out with
  | nil =>
    simp [runFrom] at run
    subst out
    simp [firstInputIssue,contractIssue,step,ite_eq_right failed]
  | cons b rest ih =>
    cases first : m.step s b with
    | none => simp [runFrom,first] at run
    | some next =>
      cases tail : m.runFrom next.state rest with
      | none => simp [runFrom,first,tail] at run
      | some last =>
        simp [runFrom,first,tail] at run
        subst out
        have hit := ih tail step failed
        cases check : contractIssue rules s b (some next) <;>
          simp [firstInputIssue,first,check,hit]

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- Find a shortest accepted replay that violates a contract. Rejected actions
stop their branch without counting as contract failures. -/
def findBreach (choices : List A) (limit : Nat) (rules : List (Contract S A E)) :=
  m.findInputIssue (contractIssue rules) choices limit

/-- The recording uses only listed inputs, replays successfully and fails monitoring. -/
def Breaches (choices : List A) (rules : List (Contract S A E)) (path : List A) : Prop :=
  (∀ a ∈ path, a ∈ choices) ∧ (∃ out, m.replay path = some out) ∧
    ∃ f, m.monitor rules path = .error f

theorem findBreach_sound (choices : List A) (limit : Nat) (rules : List (Contract S A E)) :
    RouteResult.Spec (m.Breaches choices rules) limit (m.findBreach choices limit rules) := by
  have spec := m.findInputIssue_sound (contractIssue rules) choices limit
  have detect : ∀ path, m.Breaches choices rules path →
      (∀ a ∈ path, a ∈ choices) ∧
      (m.firstInputIssue (contractIssue rules) m.initial path).isSome := by
    rintro path ⟨allowed,⟨out,run⟩,failed⟩
    exact ⟨allowed,(m.issue_iff_monitor rules 1 run).mpr failed⟩
  unfold findBreach
  cases result : m.findInputIssue (contractIssue rules) choices limit <;> rw [result] at spec
  case found path =>
    obtain ⟨⟨allowed,issue⟩,bound,shortest⟩ := spec
    obtain ⟨setup,a,out,_,rfl,run,hit,_⟩ := m.findInputIssue_last (contractIssue rules) result
    cases step : m.step out.state a with
    | none => simp [contractIssue,step] at hit
    | some c =>
      have replay : m.replay (setup ++ [a]) = some ⟨c.state,out.signals ++ c.signals⟩ := by
        unfold replay at run ⊢
        simp [run_append,run,runFrom,step]
      exact ⟨⟨allowed,⟨_,replay⟩,(m.issue_iff_monitor rules 1 replay).mp issue⟩,
        bound,fun xs h => shortest xs (detect xs h)⟩
  case unreachable => exact fun xs h => spec xs (detect xs h)
  case cutoff => exact fun xs h => spec xs (detect xs h)
  case invalidCertificate => trivial

/-- With full input coverage, an unreachable verdict proves each contract on
every accepted transition from every reachable state. -/
theorem findBreach_unreachable {choices : List A} {limit : Nat} {rules : List (Contract S A E)}
    (clean : m.findBreach choices limit rules = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ choices)
    {s : S} (reachable : m.Reachable s) {a : A} {c : Change S E}
    (step : m.step s a = some c) : ∀ r ∈ rules, r.test s a c = true := by
  obtain ⟨path,allowed,events,run⟩ := m.covered_trace covers reachable
  have spec := m.findInputIssue_sound (contractIssue rules) choices limit
  unfold findBreach at clean
  rw [clean] at spec
  apply Classical.byContradiction
  intro failed
  refine spec (path ++ [a]) ⟨?_,m.issue_at_end run step failed⟩
  intro key mem
  rcases List.mem_append.mp mem with h | h
  · exact allowed key h
  cases List.mem_singleton.mp h
  exact covers s reachable a c step

/-- Monitoring a shortest witness reports the last action and all failed labels. -/
theorem findBreach_last {choices : List A} {limit : Nat} {rules : List (Contract S A E)}
    {path : List A} (found : m.findBreach choices limit rules = .found path) :
    ∃ f c, m.monitor rules path = .error f ∧ f.index = path.length ∧
      f.outcome = some c ∧ f.violations ≠ [] ∧
      f.violations = (rules.filter fun r => !r.test f.before f.action c).map Contract.label := by
  have spec := m.findBreach_sound choices limit rules
  rw [found] at spec
  obtain ⟨⟨allowed,⟨out,run⟩,f,failed⟩,_,_⟩ := spec
  have eq := m.monitorFoldFrom_eq rules (fun (_ : Unit) _ => ()) 1 m.initial () path
  unfold monitor at failed
  rw [failed] at eq
  cases fold : m.monitorFoldFrom rules (fun (_ : Unit) _ => ()) 1 m.initial () path with
  | ok v => rw [fold] at eq; contradiction
  | error pair =>
    obtain ⟨g,⟨⟩⟩ := pair
    rw [fold] at eq
    have : g = f := Except.error.inj eq
    subst g
    obtain ⟨prior,rest,signals,rfl,index,checked,_,step,reason⟩ := m.monitorFoldFrom_error fold
    have before := m.monitored_run rules checked
    cases h : f.outcome with
    | none =>
      simp [replay,run_append,before,runFrom,step,h] at run
    | some c =>
      rw [h] at step reason
      obtain ⟨nonempty,labels⟩ := reason
      have bad : ¬ ∀ r ∈ rules, r.test f.before f.action c = true := by
        intro pass
        apply nonempty
        rw [labels]
        simpa [List.filter_eq_nil_iff] using pass
      have search := m.findInputIssue_sound (contractIssue rules) choices limit
      unfold findBreach at found
      rw [found] at search
      have bound := search.2.2 (prior ++ [f.action]) ⟨by
        intro a mem
        apply allowed
        simp at mem ⊢
        grind,m.issue_at_end (rules := rules) before step bad⟩
      have empty : rest = [] := by simpa using bound
      exact ⟨f,c,failed,by simp [empty,index,Nat.add_comm],h,nonempty,labels⟩

end System
end Gamelib
