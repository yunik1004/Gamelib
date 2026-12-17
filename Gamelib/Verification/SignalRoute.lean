import Gamelib.Verification.Reachability.Search
import Gamelib.Simulation.Dynamics.Pipe
import Gamelib.Simulation.Dynamics.Signals
import Gamelib.Verification.Reachability.Peak

namespace Gamelib.System

variable {S A E : Type} [DecidableEq E] (expected : List E)

/-- Consume one matching signal at a time. Store only the cursor in the
search state and share the expected sequence across all branches. -/
def signalCursor : System Nat E Unit :=
  let target := expected.toArray
  ⟨0,fun i e => if target[i]? = some e then some ⟨i+1,[]⟩ else none⟩

/-- A signal batch either matches in full or rejects the input that emitted it. -/
theorem signalCursor_run (i : Nat) (events : List E) :
    (signalCursor expected).runFrom i events =
      if events <+: expected.drop i then some ⟨i + events.length,[]⟩ else none := by
  induction events generalizing i with
  | nil => simp [runFrom]
  | cons e rest ih =>
    by_cases lt : i < expected.length
    · simp only [List.drop_eq_getElem_cons lt,List.cons_prefix_cons]
      by_cases eq : expected[i] = e
      · subst e
        have step : (signalCursor expected).step i expected[i] = some ⟨i+1,[]⟩ := by
          simp [signalCursor,lt]
        rw [runFrom,step]
        simp [ih, Nat.add_assoc, Nat.add_comm 1]
        split <;> simp
      · simp [runFrom,signalCursor,lt,eq,Ne.symm eq]
    · have empty : expected.drop i = [] := List.drop_eq_nil_of_le (by omega)
      simp [empty,runFrom,signalCursor,lt]

theorem signalCursor_replay (events : List E) :
    (signalCursor expected).replay events =
      if events <+: expected then some ⟨events.length,[]⟩ else none := by
  simpa [replay,signalCursor] using signalCursor_run expected 0 events

variable [BEq S] [Hashable S] [DecidableEq A] (m : System S A E)

/-- Search for an exact ordered signal sequence and a final state satisfying
the goal. Silent steps can precede, separate or follow the signals. -/
def signalRoute (actions : List A) (limit : Nat) (goal : S → Bool) : RouteResult A :=
  (m.pipe (signalCursor expected)).findRoute actions limit fun x =>
    x.2 == expected.length && goal x.1

theorem signalRoute_spec [LawfulBEq S] (actions : List A) (limit : Nat) (goal : S → Bool) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, m.replay path = some out ∧ out.signals = expected ∧ goal out.state)
      limit (m.signalRoute expected actions limit goal) := by
  have cert := (m.pipe (signalCursor expected)).findRoute_sound (actions := actions)
    (limit := limit) (goal := fun x => x.2 == expected.length && goal x.1) rfl
  apply RouteResult.Spec.transfer cert
  intro path
  unfold Reaches
  rw [pipe_replay]
  cases h : m.replay path with
  | none => simp
  | some out =>
    simp only [Option.bind_eq_bind,Option.bind_some,signalCursor_replay]
    split
    · rename_i pref
      have eq : out.signals.length = expected.length ↔ out.signals = expected := by
        constructor
        · intro len
          simpa [len] using List.prefix_iff_eq_take.mp pref
        · intro same
          rw [same]
      simp [eq]
    · rename_i miss
      have ne : out.signals ≠ expected := by
        intro same
        apply miss
        simp [same]
      simp [ne]

/-- Maximize the number of consecutive expected signals from the beginning.
Stop only between inputs. Among ties, return a shortest path. -/
def signalPrefix (actions : List A) (limit : Nat) : PeakResult Nat A :=
  (m.pipe (signalCursor expected)).peak actions limit Prod.snd

omit [DecidableEq E] [BEq S] [Hashable S] [DecidableEq A] in
def EmitsPrefix (actions : List A) (count : Nat) (path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ ∃ out, m.replay path = some out ∧
    out.signals <+: expected ∧ out.signals.length = count

def SignalPrefixSpec (actions : List A) (limit : Nat) : PeakResult Nat A → Prop
  | .exact n path =>
    RouteResult.Spec (m.EmitsPrefix expected actions n) limit (.found path) ∧
    ∀ k xs, m.EmitsPrefix expected actions k xs → k ≤ n
  | .throughLimit n path =>
    RouteResult.Spec (m.EmitsPrefix expected actions n) limit (.found path) ∧
    ∀ k xs, xs.length ≤ limit → m.EmitsPrefix expected actions k xs → k ≤ n
  | .invalidCertificate => True

omit [BEq S] [Hashable S] [DecidableEq A] in
private theorem prefix_reaches (actions : List A) (n : Nat) (path : List A) :
    (m.pipe (signalCursor expected)).Reaches actions (fun x => decide (x.2 = n)) path ↔
      m.EmitsPrefix expected actions n path := by
  unfold Reaches EmitsPrefix
  rw [pipe_replay]
  cases h : m.replay path with
  | none => simp
  | some out =>
    simp only [Option.bind_eq_bind,Option.bind_some,signalCursor_replay]
    split <;> simp_all

theorem signalPrefix_spec [LawfulBEq S] (actions : List A) (limit : Nat) :
    m.SignalPrefixSpec expected actions limit (m.signalPrefix expected actions limit) := by
  have cert := (m.pipe (signalCursor expected)).peak_sound actions limit Prod.snd
  unfold signalPrefix
  cases h : (m.pipe (signalCursor expected)).peak actions limit Prod.snd <;> rw [h] at cert
  case invalidCertificate => trivial
  case exact n path =>
    refine ⟨RouteResult.Spec.transfer cert.1 (m.prefix_reaches expected actions n),?_⟩
    intro k xs hit
    obtain ⟨allowed,out,run,score⟩ := (m.prefix_reaches expected actions k xs).mpr hit
    rw [← of_decide_eq_true score]
    exact cert.2 xs allowed out run
  case throughLimit n path =>
    refine ⟨RouteResult.Spec.transfer cert.1 (m.prefix_reaches expected actions n),?_⟩
    intro k xs le hit
    obtain ⟨allowed,out,run,score⟩ := (m.prefix_reaches expected actions k xs).mpr hit
    rw [← of_decide_eq_true score]
    exact cert.2 xs le allowed out run

inductive SignalDiagnosis (A : Type) where
  | matched (path : List A)
  | blocked (count : Nat) (path : List A)
  | wrongState (path : List A)
  | cutoff (count : Nat) (path : List A)
  | invalidCertificate
  deriving DecidableEq, Repr

/-- Search for a full match first. On failure distinguish an impossible
recording from one that plays back but never reaches the desired state. -/
def diagnoseSignals (actions : List A) (limit : Nat) (goal : S → Bool) : SignalDiagnosis A :=
  match m.signalRoute expected actions limit goal with
  | .found path => .matched path
  | .invalidCertificate => .invalidCertificate
  | .unreachable =>
    match m.signalPrefix expected actions limit with
    | .exact n path => if n = expected.length then .wrongState path else .blocked n path
    | _ => .invalidCertificate
  | .cutoff =>
    match m.signalPrefix expected actions limit with
    | .throughLimit n path => .cutoff n path
    | _ => .invalidCertificate

def SignalDiagnosisSpec (actions : List A) (limit : Nat) (goal : S → Bool)
    (result : SignalDiagnosis A) : Prop :=
  let full := fun path => (∀ a ∈ path, a ∈ actions) ∧
    ∃ out, m.replay path = some out ∧ out.signals = expected ∧ goal out.state
  match result with
  | .matched path => RouteResult.Spec full limit (.found path)
  | .blocked n path =>
    n < expected.length ∧ m.SignalPrefixSpec expected actions limit (.exact n path) ∧
    ∀ xs, ¬ full xs
  | .wrongState path =>
    RouteResult.Spec (m.EmitsPrefix expected actions expected.length) limit (.found path) ∧
    ∀ xs, ¬ full xs
  | .cutoff n path =>
    m.SignalPrefixSpec expected actions limit (.throughLimit n path) ∧
    ∀ xs, full xs → limit < xs.length
  | .invalidCertificate => True

theorem diagnoseSignals_spec [LawfulBEq S] (actions : List A) (limit : Nat) (goal : S → Bool) :
    m.SignalDiagnosisSpec expected actions limit goal (m.diagnoseSignals expected actions limit goal) := by
  have route := m.signalRoute_spec expected actions limit goal
  have best := m.signalPrefix_spec expected actions limit
  unfold diagnoseSignals
  cases h : m.signalRoute expected actions limit goal <;> rw [h] at route
  case found => exact route
  case invalidCertificate => trivial
  case unreachable =>
    cases r : m.signalPrefix expected actions limit <;> rw [r] at best
    case exact n path =>
      simp only
      split
      · rename_i same
        subst n
        exact ⟨best.1,route⟩
      · rename_i ne
        obtain ⟨_,out,_,pref,len⟩ := best.1.1
        have le := pref.length_le
        exact ⟨by omega,best,route⟩
    case throughLimit => trivial
    case invalidCertificate => trivial
  case cutoff =>
    cases r : m.signalPrefix expected actions limit <;> rw [r] at best
    case throughLimit => exact ⟨best,route⟩
    case exact => trivial
    case invalidCertificate => trivial

/-- A blocked result rules out every longer batch-aligned prefix, even
from a different input sequence or through a silent detour. -/
theorem blocked_signals [LawfulBEq S] {actions : List A} {limit n : Nat} {goal : S → Bool}
    {path : List A} (blocked : m.diagnoseSignals expected actions limit goal = .blocked n path) :
    n < expected.length ∧ (∃ out, m.replay path = some out ∧ out.signals = expected.take n) ∧
      ∀ xs, (∀ a ∈ xs, a ∈ actions) → ∀ out, m.replay xs = some out →
        out.signals <+: expected → out.signals.length ≤ n := by
  have spec := m.diagnoseSignals_spec expected actions limit goal
  rw [blocked] at spec
  obtain ⟨lt,⟨hit,bound⟩,_⟩ := spec
  obtain ⟨_,out,run,pref,len⟩ := hit.1
  exact ⟨lt,⟨out,run,by simpa [len] using List.prefix_iff_eq_take.mp pref⟩,
    fun xs keys c replay ok => bound _ xs ⟨keys,c,replay,ok,rfl⟩⟩

theorem wrongState_signals [LawfulBEq S] {actions : List A} {limit : Nat} {goal : S → Bool}
    {path : List A} (bad : m.diagnoseSignals expected actions limit goal = .wrongState path) :
    ∃ out, m.replay path = some out ∧ out.signals = expected ∧ goal out.state = false := by
  have spec := m.diagnoseSignals_spec expected actions limit goal
  rw [bad] at spec
  obtain ⟨⟨⟨allowed,out,run,pref,len⟩,_,_⟩,miss⟩ := spec
  have same : out.signals = expected := by simpa [len] using List.prefix_iff_eq_take.mp pref
  exact ⟨out,run,same,Bool.eq_false_iff.mpr fun yes => miss path ⟨allowed,out,run,same,yes⟩⟩

end Gamelib.System

namespace Gamelib.System
variable {S A E F : Type} [BEq S] [LawfulBEq S] [Hashable S] [DecidableEq A] [DecidableEq F]
  (m : System S A E) (emit : E → List F)

/-- A shortest route in a selected event stream also minimizes input count
over all original replays whose projected signals and final state match. -/
theorem mapSignals_route (expected : List F) (actions : List A) (limit : Nat) (goal : S → Bool) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, m.replay path = some out ∧ out.signals.flatMap emit = expected ∧ goal out.state)
      limit ((m.mapSignals emit).signalRoute expected actions limit goal) := by
  apply ((m.mapSignals emit).signalRoute_spec expected actions limit goal).transfer
  intro path
  rw [mapSignals_replay]
  cases m.replay path <;> simp

end Gamelib.System
