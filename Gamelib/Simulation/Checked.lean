import Gamelib.Simulation.Recording.Basic

namespace Gamelib.System
variable {S A E R M : Type}

/-- A failed transition supplies a typed reason and cannot commit a new state. -/
structure Checked (S A E R : Type) where
  initial : S
  step : S → A → Except R (Change S E)

namespace Checked
variable (rules : Checked S A E R)

/-- Stop replay at the first failed transition. -/
def strict : System S A E :=
  ⟨rules.initial,fun s a => (rules.step s a).toOption⟩

/-- Keep processing after a refusal. Each refusal emits one left signal. -/
def reporting : System S A (R ⊕ E) where
  initial := rules.initial
  step s a := some (match rules.step s a with
    | .error reason => ⟨s,[.inl reason]⟩
    | .ok c => ⟨c.state,c.signals.map Sum.inr⟩)

theorem refusal {s : S} {a : A} {reason : R} (failed : rules.step s a = .error reason) :
    rules.strict.step s a = none ∧
      rules.reporting.step s a = some ⟨s,[.inl reason]⟩ := by
  simp [strict,reporting,failed,Except.toOption]

/-- A refused input leaves elapsed clock time in effect and keeps the state
as it stood immediately before the attempted transition. -/
theorem refused_state {clock : Clock S} (r : Recording rules.reporting clock)
    (x : Timed Nat A) (valid : r.latest.tick ≤ x.atTime) {reason : R}
    (failed : rules.step (r.latest.stateAt clock x.atTime) x.event = .error reason) :
    ((r.resume [x]).toOption.map fun next => (next.latest.tick,next.latest.state)) =
      some (x.atTime,r.latest.stateAt clock x.atTime) := by
  rw [r.resume_one x valid,(rules.refusal failed).2]
  rfl

theorem reporting_total (s : S) (xs : List A) :
    (rules.reporting.runFrom s xs).isSome := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [runFrom]
    obtain ⟨c,h⟩ : ∃ c, rules.reporting.step s a = some c := ⟨_,rfl⟩
    obtain ⟨out,tail⟩ := Option.isSome_iff_exists.mp (ih c.state)
    simp [h,tail]

/-- A report with no refusals recovers exactly the strict result. -/
def accepted (out : Change S (R ⊕ E)) : Option (Change S E) :=
  if out.signals.any Sum.isLeft then none
  else some ⟨out.state,out.signals.filterMap Sum.getRight?⟩

theorem reporting_strict (s : S) (xs : List A) :
    (rules.reporting.runFrom s xs).bind accepted = rules.strict.runFrom s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [runFrom,runFrom]
    cases step : rules.step s a with
    | error reason =>
      obtain ⟨failed,reported⟩ := rules.refusal step
      obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp (rules.reporting_total s xs)
      simp [failed,reported,h,accepted]
    | ok c =>
      rw [show rules.strict.step s a = some c by simp [strict,step,Except.toOption],
          show rules.reporting.step s a = some ⟨c.state,c.signals.map Sum.inr⟩ by
            simp [reporting,step]]
      simp only [Option.bind_eq_bind,Option.bind_some,← ih]
      cases h : rules.reporting.runFrom c.state xs with
      | none => rfl
      | some out =>
        simp [accepted,List.filterMap_append,List.filterMap_map,Function.comp_def,
          Sum.getRight?,Sum.isLeft,List.any_map]
        split <;> simp_all

/-- With chronological timestamps every attempt is recorded, even when
a game rule refused the action. -/
theorem resume_reporting {clock : Clock S} (r : Recording rules.reporting clock)
    (xs : Timeline Nat A) (times : Recording.ordered r.latest.tick xs) :
    ∃ finished, r.resume xs = .ok finished := by
  induction xs generalizing r with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    unfold Recording.ordered at times
    rw [List.map_cons,List.pairwise_cons] at times
    have h := times.1 x.atTime (by simp)
    have next := r.resume_one x h
    obtain ⟨c,hc⟩ : ∃ c, rules.reporting.step (r.latest.stateAt clock x.atTime) x.event =
        some c := ⟨_,rfl⟩
    rw [hc] at next
    rw [show x :: xs = [x] ++ xs from rfl,Recording.resume_append]
    cases result : r.resume [x] with
    | error stop => simp [result,Except.toOption] at next
    | ok f =>
      simp [result,Except.toOption] at next
      exact ih f (by rw [next.1]; exact times.2)

/-- Only a chronological input reaches the game rule. -/
inductive Cause (S R : Type) where
  | rewind
  | refused (before : S) (reason : R)
  deriving Repr, DecidableEq

/-- The prefix ends immediately before the failed input, even within a tick. -/
structure Interruption (clock : Clock S) where
  prefixLog : Recording rules.strict clock
  input : Timed Nat A
  rest : Timeline Nat A
  cause : Cause S R

variable {clock : Clock S}

def Interruption.stop {rules : Checked S A E R} (failure : rules.Interruption clock) :
    Recording.Stop A :=
  ⟨failure.prefixLog.latest.count, failure.input, match failure.cause with
    | .rewind => .rewind failure.prefixLog.latest.tick
    | .refused .. => .rejected⟩

private theorem strict_ok {s : S} {a : A} {c : Change S E}
    (ok : rules.step s a = .ok c) : rules.strict.step s a = some c := by
  simp [strict,ok,Except.toOption]

/-- Stop with the accepted prefix and untouched tail. A retry starts at the
last accepted tick, so the clock advances from that tick exactly once. -/
def diagnose (r : Recording rules.strict clock) :
    Timeline Nat A → Except (rules.Interruption clock) (Recording rules.strict clock)
  | [] => .ok r
  | x :: xs =>
    if t : r.latest.tick ≤ x.atTime then
      let before := r.latest.stateAt clock x.atTime
      match h : rules.step before x.event with
      | .error reason => .error ⟨r,x,xs,.refused before reason⟩
      | .ok c => diagnose (r.accept x c t (rules.strict_ok h)) xs
    else .error ⟨r,x,xs,.rewind⟩

/-- Forgetting diagnostic details gives the original replay, including the
first failure position and the entire recording on success. -/
theorem diagnose_eq (r : Recording rules.strict clock) (xs : Timeline Nat A) :
    (rules.diagnose r xs).mapError Interruption.stop = r.resume xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [diagnose]
    split
    · rename_i t
      dsimp only
      split
      · rename_i reason h
        rw [Recording.resume,dite_eq_left t,(rules.refusal h).1]
        rfl
      · rename_i c h
        rw [r.resume_accept x xs c t (rules.strict_ok h)]
        exact ih _
    · rename_i t
      rw [Recording.resume,dite_eq_right t]
      rfl

theorem diagnose_prefix (r : Recording rules.strict clock) (xs : Timeline Nat A)
    {f : rules.Interruption clock} (failed : rules.diagnose r xs = .error f) :
    ∃ taken, xs = taken ++ f.input :: f.rest ∧ r.resume taken = .ok f.prefixLog := by
  induction xs generalizing r with
  | nil => contradiction
  | cons x xs ih =>
    rw [diagnose] at failed
    split at failed
    · rename_i t
      dsimp only at failed
      split at failed
      · cases failed
        exact ⟨[],rfl,rfl⟩
      · rename_i c h
        obtain ⟨taken,eq,ok⟩ := ih _ failed
        refine ⟨x :: taken,by rw [eq,List.cons_append],?_⟩
        rw [r.resume_accept x taken c t (rules.strict_ok h)]
        exact ok
    · cases failed
      exact ⟨[],rfl,rfl⟩

/-- The saved state and reason reproduce the failed rule check. -/
theorem diagnose_cause (r : Recording rules.strict clock) (xs : Timeline Nat A)
    {f : rules.Interruption clock} (failed : rules.diagnose r xs = .error f) :
    match f.cause with
    | .rewind => f.input.atTime < f.prefixLog.latest.tick
    | .refused s reason =>
      f.prefixLog.latest.tick ≤ f.input.atTime ∧
      s = f.prefixLog.latest.stateAt clock f.input.atTime ∧
      rules.step s f.input.event = .error reason := by
  induction xs generalizing r with
  | nil => contradiction
  | cons x xs ih =>
    rw [diagnose] at failed
    split at failed
    · rename_i t
      dsimp only at failed
      split at failed
      · rename_i reason h
        cases failed
        exact ⟨t,rfl,h⟩
      · exact ih _ failed
    · rename_i t
      cases failed
      exact Nat.lt_of_not_ge t

theorem diagnose_append_ok (r : Recording rules.strict clock) (xs ys : Timeline Nat A)
    {next : Recording rules.strict clock} (ok : r.resume xs = .ok next) :
    rules.diagnose r (xs ++ ys) = rules.diagnose next ys := by
  have h := rules.diagnose_eq r xs
  rw [ok] at h
  clear ok
  induction xs generalizing r with
  | nil =>
    change Except.ok r = (Except.ok next : Except (Recording.Stop A) _) at h
    cases h
    rfl
  | cons x xs ih =>
    rw [List.cons_append,diagnose]
    rw [diagnose] at h
    split
    · rename_i t
      rw [dite_eq_left t] at h
      dsimp only at h ⊢
      split at h
      · contradiction
      · exact ih _ h
    · rename_i t
      rw [dite_eq_right t] at h
      contradiction

namespace Interruption
variable {rules : Checked S A E R} (f : rules.Interruption clock)

/-- Replace the failed input by any number of inputs and check the entire tail. -/
def retry (replacement : Timeline Nat A) :=
  rules.diagnose f.prefixLog (replacement ++ f.rest)

/-- Try edits in order. Each candidate starts from the same saved prefix. -/
def repair? (edits : List (Timeline Nat A))
    (goal : Recording rules.strict clock → Bool := fun _ => true) :=
  edits.findSome? fun edit =>
    ((f.retry edit).toOption.filter goal).map fun done => (edit,done)

theorem repair_none (edits : List (Timeline Nat A)) (goal : Recording rules.strict clock → Bool) :
    f.repair? edits goal = none ↔
      ∀ edit ∈ edits, (f.retry edit).toOption.filter goal = none := by
  simp [repair?]

theorem repair_first (edits : List (Timeline Nat A)) (goal : Recording rules.strict clock → Bool)
    (edit : Timeline Nat A) (done : Recording rules.strict clock) :
    f.repair? edits goal = some (edit,done) ↔
      ∃ earlier later, edits = earlier ++ edit :: later ∧
        f.retry edit = .ok done ∧ goal done ∧ f.repair? earlier goal = none := by
  have some_ok (e : Timeline Nat A) : (f.retry e).toOption = some done ↔ f.retry e = .ok done := by
    cases f.retry e <;> simp [Except.toOption]
  simp [some_ok,repair?,List.findSome?_eq_some_iff,Option.map_eq_some_iff,Option.filter_eq_some_iff]
  grind

end Interruption

/-- Retrying from the saved prefix gives the same complete recording or
the same next interruption as diagnosing the edited batch from its start. -/
theorem retry_eq (r : Recording rules.strict clock) (xs : Timeline Nat A)
    {f : rules.Interruption clock} (failed : rules.diagnose r xs = .error f) :
    ∃ taken, xs = taken ++ f.input :: f.rest ∧
      ∀ edit, f.retry edit = rules.diagnose r (taken ++ (edit ++ f.rest)) := by
  obtain ⟨taken,eq,ok⟩ := rules.diagnose_prefix r xs failed
  exact ⟨taken,eq,fun edit => (rules.diagnose_append_ok r taken (edit ++ f.rest) ok).symm⟩

end Checked

/-- Charge or refuse a mode change using the state after elapsed time.
An action guard runs before the underlying game rule. -/
def modeRules (game : System S A E) (initial : M)
    (switch : M → M → S → Except R (Change S E)) (rejected : R)
    (check : M → S → A → Except R Unit := fun _ _ _ => .ok ()) :
    Checked (M × S) (M ⊕ A) E R where
  initial := (initial,game.initial)
  step x input := match input with
    | .inl mode => do
      let c ← switch x.1 mode x.2
      return ⟨(mode,c.state),c.signals⟩
    | .inr a => do
      check x.1 x.2 a
      match game.step x.2 a with
      | none => .error rejected
      | some c => .ok ⟨(x.1,c.state),c.signals⟩

section
variable (game : System S A E) (initial : M)
    (switch : M → M → S → Except R (Change S E)) (rejected : R)
    (check : M → S → A → Except R Unit)

/-- The destination and the resource update commit together. -/
theorem mode_switch (old target : M) (s : S) :
    (game.modeRules initial switch rejected check).step (old,s) (.inl target) =
      (switch old target s).map (fun c => ⟨(target,c.state),c.signals⟩) := by
  cases h : switch old target s <;> simp only [modeRules,h] <;> rfl

theorem mode_blocked {m : M} {s : S} {a : A} {reason : R}
    (blocked : check m s a = .error reason) :
    (game.modeRules initial switch rejected check).step (m,s) (.inr a) = .error reason := by
  simp only [modeRules,blocked]
  rfl

/-- Free mode switches and an unrestricted action guard recover the basic adapter. -/
theorem mode_free :
    (game.modeRules initial (fun _ _ s => .ok ⟨s,[]⟩) ()).strict = game.withModes initial := by
  unfold Checked.strict modeRules withModes
  congr 1
  funext x input
  cases input with
  | inl => rfl
  | inr a =>
    simp only [Except.toOption]
    cases game.step x.2 a <;> rfl

end

end Gamelib.System
