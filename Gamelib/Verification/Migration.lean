import Gamelib.Verification.Reachability

namespace Gamelib

/-- Convert a saved state, translate old actions and events, and check retained progress. -/
structure Migration (S A E T B F : Type) where
  load : S → Option T
  action : A → List B
  event : E → List F
  preserves : S → T → Bool

namespace Migration

inductive Issue (A T F : Type) where
  | unreadable
  | progress (loaded : T)
  | rejected (action : A)
  | unreadableAfter (action : A)
  | state (action : A) (expected actual : T)
  | signals (action : A) (expected actual : List F)
  deriving Repr, DecidableEq

variable {S A E T B F : Type} (m : Migration S A E T B F)
  (old : System S A E) (updated : System T B F)

/-- Executing an old action after loading agrees with loading its result. -/
def Agrees (loaded : T) (a : A) (out : Change S E) : Prop :=
  ∃ final, m.load out.state = some final ∧
    updated.runFrom loaded (m.action a) = some ⟨final,out.signals.flatMap m.event⟩

def Valid (actions : List A) (s : S) : Prop :=
  ∃ loaded, m.load s = some loaded ∧ m.preserves s loaded ∧
    ∀ a ∈ actions, ∀ out, old.step s a = some out → m.Agrees updated loaded a out

/-- All reachable saves preserve progress and support every enabled old action. -/
def Compatible : Prop :=
  ∀ s, old.Reachable s → ∃ loaded, m.load s = some loaded ∧ m.preserves s loaded ∧
    ∀ a out, old.step s a = some out → m.Agrees updated loaded a out

/-- Any accepted continuation can start from the converted save. The final state and
ordered events agree with converting the original result. -/
theorem resume (ok : m.Compatible old updated) {s : S} (reach : old.Reachable s)
    {loaded : T} (load : m.load s = some loaded)
    {path : List A} {out : Change S E} (run : old.runFrom s path = some out) :
    ∃ final, m.load out.state = some final ∧ m.preserves out.state final ∧
      updated.runFrom loaded (path.flatMap m.action) =
        some ⟨final,out.signals.flatMap m.event⟩ := by
  induction path generalizing s loaded out with
  | nil =>
    simp [System.runFrom] at run
    subst out
    obtain ⟨t,eq,keep,_⟩ := ok s reach
    rw [load] at eq
    cases eq
    exact ⟨loaded,load,keep,rfl⟩
  | cons a rest ih =>
    cases step : old.step s a with
    | none => simp [System.runFrom,step] at run
    | some next =>
      cases tail : old.runFrom next.state rest with
      | none => simp [System.runFrom,step,tail] at run
      | some last =>
        simp [System.runFrom,step,tail] at run
        subst out
        obtain ⟨t,eq,_,agree⟩ := ok s reach
        rw [load] at eq
        cases eq
        obtain ⟨mid,convert,first⟩ := agree a next step
        obtain ⟨final,finish,keep,more⟩ := ih (.next reach step) convert tail
        exact ⟨final,finish,keep,by simp [System.run_append,first,more]⟩

section Composition
variable {U D G : Type} (next : Migration T B F U D G) (latest : System U D G)

/-- Apply two upgrades in sequence, checking progress at both version boundaries. -/
def thenUpgrade : Migration S A E U D G where
  load s := (m.load s).bind next.load
  action a := (m.action a).flatMap next.action
  event e := (m.event e).flatMap next.event
  preserves s u := (m.load s).any fun t => m.preserves s t && next.preserves t u

/-- The second guarantee applies to reachable intermediate saves. A custom importer
may supply this condition even when fresh games start in different states. -/
theorem compatible_chain (first : m.Compatible old updated)
    (second : next.Compatible updated latest)
    (bridge : ∀ s, old.Reachable s → ∀ t, m.load s = some t → updated.Reachable t) :
    (m.thenUpgrade next).Compatible old latest := by
  intro s reach
  obtain ⟨t,load,keep,actions⟩ := first s reach
  have mid := bridge s reach t load
  obtain ⟨u,converted,progress,_⟩ := second t mid
  refine ⟨u,by simp [thenUpgrade,load,converted],by simp [thenUpgrade,load,keep,progress],?_⟩
  intro a out step
  obtain ⟨t',load',run⟩ := actions a out step
  obtain ⟨u',converted',_,replay⟩ := next.resume updated latest second mid converted run
  exact ⟨u',by simp [thenUpgrade,load',converted'],by
    simpa [thenUpgrade,List.flatMap_assoc] using replay⟩

/-- Matching initial states suffice to carry reachability through the upgrade. -/
theorem compatible_chain_initial (first : m.Compatible old updated)
    (second : next.Compatible updated latest)
    (start : m.load old.initial = some updated.initial) :
    (m.thenUpgrade next).Compatible old latest := by
  apply m.compatible_chain old updated next latest first second
  intro s reach
  induction reach with
  | start =>
    intro t eq
    rw [start] at eq
    cases eq
    exact .start
  | @next s a out prev step ih =>
    intro t eq
    obtain ⟨before,load,_,actions⟩ := first s prev
    obtain ⟨after,converted,run⟩ := actions a out step
    rw [eq] at converted
    cases converted
    exact updated.run_reachable (ih before load) run

end Composition

variable [DecidableEq T] [DecidableEq F]

private def checkStep (s : S) (loaded : T) (a : A) : Option (Issue A T F) := do
  let out ← old.step s a
  let some actual := updated.runFrom loaded (m.action a) | return .rejected a
  let some expected := m.load out.state | return .unreadableAfter a
  if expected != actual.state then return .state a expected actual.state
  let signals := out.signals.flatMap m.event
  if signals != actual.signals then return .signals a signals actual.signals
  none

/-- Check the save first, then the enabled actions in declaration order. -/
def diagnose (actions : List A) (s : S) : Option (Issue A T F) :=
  match m.load s with
  | none => some .unreadable
  | some loaded =>
    if m.preserves s loaded then actions.findSome? (m.checkStep old updated s loaded)
    else some (.progress loaded)

private theorem checkStep_iff (s : S) (loaded : T) (a : A) :
    m.checkStep old updated s loaded a = none ↔
      ∀ out, old.step s a = some out → m.Agrees updated loaded a out := by
  unfold checkStep Agrees
  cases h : old.step s a with
  | none => simp
  | some out =>
    cases run : updated.runFrom loaded (m.action a) with
    | none => simp
    | some actual =>
      cases actual
      cases conv : m.load out.state <;> simp <;> grind

theorem diagnose_iff (actions : List A) (s : S) :
    m.diagnose old updated actions s = none ↔ m.Valid old updated actions s := by
  unfold diagnose Valid
  cases m.load s with
  | none => simp
  | some loaded =>
    cases keep : m.preserves s loaded <;> simp [keep,List.findSome?_eq_none_iff,checkStep_iff]

variable [BEq S] [Hashable S] [DecidableEq A]

/-- Minimize the number of old inputs needed to reach a failing save. The action
tested at that save is separate from the path and does not consume the depth limit. -/
def findFailure (actions : List A) (limit : Nat) : RouteResult A :=
  old.findRoute actions limit fun s => (m.diagnose old updated actions s).isSome

theorem findFailure_sound [LawfulBEq S] {actions : List A} {limit : Nat} {result : RouteResult A}
    (hit : m.findFailure old updated actions limit = result) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, old.replay path = some out ∧ ¬ m.Valid old updated actions out.state)
      limit result := by
  have cert := old.findRoute_sound (actions := actions) (limit := limit)
    (goal := fun s => (m.diagnose old updated actions s).isSome) hit
  apply RouteResult.Spec.transfer cert
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,m.diagnose_iff]

theorem compatible_of_unreachable [LawfulBEq S] {actions : List A} {limit : Nat}
    (hit : m.findFailure old updated actions limit = .unreachable)
    (covers : ∀ s, old.Reachable s → ∀ a out, old.step s a = some out → a ∈ actions) :
    m.Compatible old updated := by
  intro s reach
  have pass := old.findRoute_unreachable
    (goal := fun s => (m.diagnose old updated actions s).isSome) hit covers reach
  have valid : m.Valid old updated actions s := by simpa [m.diagnose_iff] using pass
  obtain ⟨t,load,keep,agree⟩ := valid
  exact ⟨t,load,keep,fun a out step => agree a (covers s reach a out step) out step⟩

end Migration
end Gamelib
