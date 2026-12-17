import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Observation.Attempts

/-! Inspect one recording and distinguish a completed replay, rejection and audit failure. -/

namespace Gamelib

/-- Report an opening error or a fault on an accepted transition. -/
structure ReplayAudit (S A E D : Type) where
  initial : S → Option D := fun _ => none
  step : S → A → Change S E → Option D

namespace ReplayAudit
variable {S A E D F : Type} (p : ReplayAudit S A E D) (q : ReplayAudit S A E F)
  (game : System S A E)

/-- Transform opening and step diagnostics with the same function. -/
def map (f : D → F) : ReplayAudit S A E F where
  initial s := (p.initial s).map f
  step s a out := (p.step s a out).map f

@[simp] theorem map_id : p.map id = p := by simp [map]

theorem map_map {G : Type} (f : D → F) (g : F → G) :
    (p.map f).map g = p.map (g ∘ f) := by simp [map]

private def both (first : Option D) (second : Unit → Option F) : Option (D ⊕ F) :=
  match first with
  | some err => some (.inl err)
  | none => (second ()).map Sum.inr

/-- Give the first audit priority at the same input. Stop at the
earliest issue across both audits, retaining the original diagnostic. -/
def combine : ReplayAudit S A E (D ⊕ F) where
  initial s := both (p.initial s) (fun _ => q.initial s)
  step s a out := both (p.step s a out) (fun _ => q.step s a out)

def issue (s : S) (a : A) (out : Option (Change S E)) := out.bind (p.step s a)

def diagnose (path : List A) : Option D :=
  match p.initial game.initial with
  | some err => some err
  | none => game.firstInputIssue p.issue game.initial path

def Valid : Prop :=
  p.initial game.initial = none ∧
    ∀ s, game.Reachable s → ∀ a c, game.step s a = some c → p.step s a c = none

/-- An audit holds on all reachable steps exactly when every finite recording
has no diagnostic. A rejected input stops inspection before the remaining suffix. -/
theorem valid_iff_diagnose : p.Valid game ↔ ∀ path, p.diagnose game path = none := by
  constructor
  · rintro ⟨opening,ok⟩ path
    simp only [diagnose,opening]
    suffices ∀ s, game.Reachable s → game.firstInputIssue p.issue s path = none from
      this _ .start
    induction path with
    | nil => exact fun _ _ => rfl
    | cons a rest ih =>
      intro s reach
      cases step : game.step s a with
      | none => simp [System.firstInputIssue,issue,step]
      | some out =>
        simp [System.firstInputIssue,issue,step,ok s reach a out step,ih _ (.next reach step)]
  · intro all
    have opening : p.initial game.initial = none := by
      have h := all []
      cases e : p.initial game.initial <;> simp [diagnose,e] at h ⊢
    have clear (xs : List A) : game.firstInputIssue p.issue game.initial xs = none := by
      simpa [diagnose,opening] using all xs
    refine ⟨opening,?_⟩
    intro s reach a out step
    obtain ⟨xs,signals,run⟩ := (game.reachable_iff_replay s).mp reach
    have h := clear (xs ++ [a])
    rw [game.firstInputIssue_append p.issue (clear xs),System.endpoint_eq] at h
    unfold System.replay at run
    simpa [run,issue,step] using h

@[simp] theorem map_valid (f : D → F) : (p.map f).Valid game ↔ p.Valid game := by
  simp [Valid,map]

private theorem both_none (first : Option D) (second : Unit → Option F) :
    both first second = none ↔ first = none ∧ second () = none := by
  cases first <;> simp [both]

theorem combine_valid :
    (p.combine q).Valid game ↔ p.Valid game ∧ q.Valid game := by
  simp only [Valid,combine,both_none,forall_and]
  grind

private theorem combine_steps (s : S) (path : List A) :
    game.firstInputIssue (p.combine q).issue s path = none ↔
      game.firstInputIssue p.issue s path = none ∧ game.firstInputIssue q.issue s path = none := by
  induction path generalizing s with
  | nil => simp [System.firstInputIssue]
  | cons a rest ih =>
    cases step : game.step s a with
    | none => simp [System.firstInputIssue,issue,step]
    | some out =>
      cases h : p.step s a out <;> cases k : q.step s a out <;>
        simp [System.firstInputIssue,issue,step,combine,both,h,k] at ih ⊢
      exact ih _

theorem combine_diagnose_none (path : List A) :
    (p.combine q).diagnose game path = none ↔
      p.diagnose game path = none ∧ q.diagnose game path = none := by
  have steps := p.combine_steps q game game.initial path
  cases h : p.initial game.initial <;> cases k : q.initial game.initial <;>
    simp [diagnose,combine,both,h,k] at steps ⊢
  exact steps

end ReplayAudit
end Gamelib

namespace Gamelib

/-- The first stop in an audit. Input indices start at zero. A failed step
reports only the signals emitted by that input. -/
inductive ReplayReport (S A E D : Type) where
  | passed (state : S)
  | opening (state : S) (error : D)
  | rejected (index : Nat) (before : S) (action : A)
  | failed (index : Nat) (before : S) (action : A) (after : S) (signals : List E) (error : D)
  deriving Repr, DecidableEq

def ReplayReport.diagnostic {S A E D : Type} : ReplayReport S A E D → Option D
  | .opening _ err | .failed _ _ _ _ _ err => some err
  | _ => none

namespace ReplayReport
variable {S A E D F : Type}

/-- Transform opening and step diagnostics. A rejected input stays a rejection
and retains its zero-based index. -/
def map (f : D → F) : ReplayReport S A E D → ReplayReport S A E F
  | .passed s => .passed s
  | .opening s d => .opening s (f d)
  | .rejected i s a => .rejected i s a
  | .failed i s a t events d => .failed i s a t events (f d)

@[simp] theorem diagnostic_map (f : D → F) (report : ReplayReport S A E D) :
    (report.map f).diagnostic = report.diagnostic.map f := by cases report <;> rfl

@[simp] theorem map_id (report : ReplayReport S A E D) : report.map id = report := by
  cases report <;> rfl

theorem map_map {G : Type} (f : D → F) (g : F → G) (report : ReplayReport S A E D) :
    (report.map f).map g = report.map (g ∘ f) := by cases report <;> rfl

end ReplayReport

namespace ReplayAudit
variable {S A E D : Type} (p : ReplayAudit S A E D) (game : System S A E)

/-- Resume inspection at a state and zero-based input offset. Skip the opening check. -/
def inspectFrom (s : S) (index : Nat) : List A → ReplayReport S A E D
  | [] => .passed s
  | a :: rest =>
    match game.step s a with
    | none => .rejected index s a
    | some out =>
      match p.step s a out with
      | some err => .failed index s a out.state out.signals err
      | none => inspectFrom out.state (index+1) rest

/-- Replay once, distinguishing a rejected input from a complete, clean run. -/
def inspect (path : List A) : ReplayReport S A E D :=
  match p.initial game.initial with
  | some err => .opening game.initial err
  | none => p.inspectFrom game game.initial 0 path

theorem inspectFrom_map (s : S) (index : Nat) (path : List A) {F : Type} (f : D → F) :
    (p.map f).inspectFrom game s index path = (p.inspectFrom game s index path).map f := by
  induction path generalizing s index with
  | nil => rfl
  | cons a rest ih =>
    cases h : game.step s a with
    | none => simp [inspectFrom,h,ReplayReport.map]
    | some out =>
      cases k : p.step s a out with
      | none => simpa [inspectFrom,h,k,map] using ih out.state (index+1)
      | some d => simp [inspectFrom,h,k,map,ReplayReport.map]

theorem inspect_map (path : List A) {F : Type} (f : D → F) :
    (p.map f).inspect game path = (p.inspect game path).map f := by
  cases h : p.initial game.initial with
  | none => simpa [inspect,h,map] using p.inspectFrom_map game game.initial 0 path f
  | some d => simp [inspect,h,map,ReplayReport.map]

theorem inspect_diagnostic (path : List A) :
    (p.inspect game path).diagnostic = p.diagnose game path := by
  have aux (s : S) (i : Nat) (xs : List A) :
      (p.inspectFrom game s i xs).diagnostic = game.firstInputIssue p.issue s xs := by
    induction xs generalizing s i with
    | nil => rfl
    | cons a rest ih =>
      cases h : game.step s a with
      | none => simp [inspectFrom,h,ReplayReport.diagnostic,System.firstInputIssue,issue]
      | some out =>
        cases k : p.step s a out <;>
          simp [inspectFrom,h,k,System.firstInputIssue,issue,ih] <;> rfl
  cases h : p.initial game.initial <;> simp [inspect,diagnose,h,aux] <;> rfl

theorem diagnose_map (path : List A) {F : Type} (f : D → F) :
    (p.map f).diagnose game path = (p.diagnose game path).map f := by
  rw [← inspect_diagnostic,← inspect_diagnostic,inspect_map,ReplayReport.diagnostic_map]

/-- All earlier inputs replay successfully and pass the transition checks. -/
def AtInput (s : S) (offset : Nat) (path : List A) (index : Nat) (before : S) (action : A) : Prop :=
  ∃ prior rest signals, path = prior ++ action :: rest ∧ index = offset + prior.length ∧
    game.runFrom s prior = some ⟨before,signals⟩ ∧ game.firstInputIssue p.issue s prior = none

private theorem atInput_next {s : S} {a : A} {out : Change S E} {offset index : Nat}
    {path : List A} {before : S} {action : A}
    (step : game.step s a = some out) (clear : p.step s a out = none)
    (later : p.AtInput game out.state (offset+1) path index before action) :
    p.AtInput game s offset (a :: path) index before action := by
  obtain ⟨prior,rest,signals,rfl,rfl,run,ok⟩ := later
  refine ⟨a :: prior,rest,out.signals ++ signals,rfl,?_,?_,?_⟩
  · simp only [List.length_cons]; omega
  · simp [System.runFrom,step,run]
  · simp [System.firstInputIssue,issue,step,clear,ok]

private theorem inspectFrom_spec (s : S) (i : Nat) (xs : List A) :
    match p.inspectFrom game s i xs with
    | .opening .. => False
    | .passed t => ∃ signals, game.runFrom s xs = some ⟨t,signals⟩
    | .rejected n t a => p.AtInput game s i xs n t a ∧ game.step t a = none
    | .failed n t a u es d => p.AtInput game s i xs n t a ∧
      game.step t a = some ⟨u,es⟩ ∧ p.step t a ⟨u,es⟩ = some d := by
  induction xs generalizing s i with
  | nil => exact ⟨[],rfl⟩
  | cons a rest ih =>
    have here : p.AtInput game s i (a :: rest) i s a := ⟨[],rest,[],rfl,rfl,rfl,rfl⟩
    rw [inspectFrom]
    cases step : game.step s a with
    | none => exact ⟨here,step⟩
    | some out =>
      cases h : p.step s a out with
      | some err => simp only [h]; exact ⟨here,step,trivial⟩
      | none =>
        have tail := ih out.state (i+1)
        cases r : p.inspectFrom game out.state (i+1) rest <;> simp [h,r] at tail ⊢
        · obtain ⟨signals,run⟩ := tail
          exact ⟨out.signals ++ signals,by simp [System.runFrom,step,run]⟩
        · exact ⟨p.atInput_next game step h tail.1,tail.2⟩
        · exact ⟨p.atInput_next game step h tail.1,tail.2⟩
/-- A recorded stop follows a clean prefix. The reported action, state and
signals agree with the system at that input. -/
theorem inspect_spec (path : List A) :
    match p.inspect game path with
    | .opening s err => s = game.initial ∧ p.initial s = some err
    | .passed t => p.diagnose game path = none ∧ ∃ signals, game.replay path = some ⟨t,signals⟩
    | .rejected n t a => p.initial game.initial = none ∧
      p.AtInput game game.initial 0 path n t a ∧ game.step t a = none
    | .failed n t a u es d => p.initial game.initial = none ∧
      p.AtInput game game.initial 0 path n t a ∧
      game.step t a = some ⟨u,es⟩ ∧ p.step t a ⟨u,es⟩ = some d := by
  have diag := p.inspect_diagnostic game path
  have spec := p.inspectFrom_spec game game.initial 0 path
  cases h : p.initial game.initial with
  | some err => simp [inspect,h]
  | none =>
    simp only [inspect,h] at diag ⊢
    cases r : p.inspectFrom game game.initial 0 path <;> rw [r] at diag spec
    · exact ⟨diag.symm,spec⟩
    · contradiction
    · exact ⟨trivial,spec⟩
    · exact ⟨trivial,spec⟩

theorem inspect_passed_iff (path : List A) (state : S) :
    p.inspect game path = .passed state ↔
      p.diagnose game path = none ∧ ∃ signals, game.replay path = some ⟨state,signals⟩ := by
  have spec := p.inspect_spec game path
  constructor
  · intro passed
    rw [passed] at spec
    exact spec
  · rintro ⟨clear,signals,run⟩
    have diag := (p.inspect_diagnostic game path).trans clear
    cases h : p.inspect game path <;> rw [h] at spec diag
    · obtain ⟨_,_,other⟩ := spec
      simp [run] at other
      rw [other.1.symm]
    · contradiction
    · obtain ⟨_,⟨prior,rest,history,rfl,_,ok,_⟩,reject⟩ := spec
      simp [System.replay,System.run_append,ok,System.runFrom,reject] at run
    · contradiction

theorem inspectFrom_append {prior : List A} {s : S} {out : Change S E}
    (run : game.runFrom s prior = some out)
    (clear : game.firstInputIssue p.issue s prior = none) (index : Nat) (rest : List A) :
    p.inspectFrom game s index (prior ++ rest) =
      p.inspectFrom game out.state (index + prior.length) rest := by
  induction prior generalizing index s out with
  | nil => simp [System.runFrom] at run; subst out; rfl
  | cons a xs ih =>
    cases step : game.step s a with
    | none => simp [System.runFrom,step] at run
    | some next =>
      cases tail : game.runFrom next.state xs with
      | none => simp [System.runFrom,step,tail] at run
      | some last =>
        simp [System.runFrom,step,tail] at run
        subst out
        cases h : p.step s a next with
        | some => simp [System.firstInputIssue,issue,step,h] at clear
        | none =>
          simp [System.firstInputIssue,issue,step,h] at clear
          simp [inspectFrom,step,h,ih tail clear,Nat.add_assoc,Nat.add_comm 1]

/-- Trim a recording immediately after its first failing input without
changing the diagnostic, snapshots or emitted signals. -/
theorem inspect_failed_prefix {path : List A} {n : Nat} {s t : S} {a : A} {es : List E} {d : D}
    (hit : p.inspect game path = .failed n s a t es d) :
    n < path.length ∧ p.inspect game (path.take (n+1)) = .failed n s a t es d := by
  have spec := p.inspect_spec game path
  rw [hit] at spec
  obtain ⟨start,⟨prior,rest,signals,rfl,rfl,run,ok⟩,step,bad⟩ := spec
  constructor
  · simp
  · rw [inspect,start]
    simp [List.take_append,List.take_of_length_le]
    rw [p.inspectFrom_append game run ok]
    simp [inspectFrom,step,bad]

end ReplayAudit
end Gamelib
namespace Gamelib.ReplayAudit

/-- Treat the first signal of each accepted transition as its diagnostic.
Use with systems that emit only violations. -/
def firstSignal {S A E : Type} : ReplayAudit S A E E where
  step _ _ out := out.signals.head?

theorem firstSignal_valid {S A E : Type} (game : System S A E) :
    firstSignal.Valid game ↔
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → out.signals = [] := by
  simp [Valid,firstSignal]

end Gamelib.ReplayAudit
