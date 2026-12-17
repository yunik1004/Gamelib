namespace Gamelib

structure Change (State Event : Type) where
  state : State
  signals : List Event := []
  deriving Repr

structure Transition (State Action Event : Type) where
  enabled : State → Action → Bool
  effect : State → Action → Change State Event

structure System (State Action Event : Type) where
  initial : State
  step : State → Action → Option (Change State Event)

variable {S A E : Type}

def Transition.run (t : Transition S A E) (s : S) (a : A) :=
  if t.enabled s a then some (t.effect s a) else none

namespace System
variable (m : System S A E)

def runFrom (s : S) : List A → Option (Change S E)
  | [] => some ⟨s, []⟩
  | a :: rest => do
    let next ← m.step s a
    let tail ← runFrom next.state rest
    return ⟨tail.state, next.signals ++ tail.signals⟩

/-- A nonempty run succeeds exactly when the first action and the remaining
path succeed. The final state comes from the tail and signals keep emission order. -/
theorem runFrom_cons_iff {s : S} {a : A} {rest : List A} {out : Change S E} :
    m.runFrom s (a :: rest) = some out ↔
      ∃ first last, m.step s a = some first ∧ m.runFrom first.state rest = some last ∧
        out = ⟨last.state, first.signals ++ last.signals⟩ := by
  cases step : m.step s a with
  | none => simp [runFrom,step]
  | some first =>
    cases tail : m.runFrom first.state rest <;> simp [runFrom,step,tail,eq_comm]

/-- Process signals in emission order without retaining the full recording.
A rejected input discards the result, including the accumulated value. -/
def foldSignals {V : Type} (update : V → E → V) (s : S) (value : V) :
    List A → Option (S × V)
  | [] => some (s,value)
  | a :: rest =>
    match m.step s a with
    | none => none
    | some c => foldSignals update c.state (c.signals.foldl update value) rest

theorem foldSignals_eq {V : Type} (update : V → E → V) (s : S) (value : V) (path : List A) :
    m.foldSignals update s value path =
      (m.runFrom s path).map (fun c => (c.state,c.signals.foldl update value)) := by
  induction path generalizing s value with
  | nil => rfl
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [runFrom,foldSignals,step]
    | some c =>
      cases tail : m.runFrom c.state rest <;>
        simp [runFrom,foldSignals,step,ih,tail,List.foldl_append]

/-- Resume a successful chunk with its final state and accumulated value. -/
theorem foldSignals_append {V : Type} (update : V → E → V) (s : S) (value : V)
    (xs ys : List A) :
    m.foldSignals update s value (xs ++ ys) =
      (m.foldSignals update s value xs).bind fun (t,v) => m.foldSignals update t v ys := by
  induction xs generalizing s value with
  | nil => rfl
  | cons a rest ih =>
    cases step : m.step s a <;> simp [foldSignals,step,ih]

namespace Internal

/-- Tail-recursive execution shared by replay and prediction. Borrow the input list
so retaining it for later corrections costs no reference updates per tail. -/
@[specialize m] def collect (state : S) (tick : Nat) (rev : List E) :
    (@& List A) → Except (Nat × A) (Change S E)
  | [] => .ok ⟨state,rev.reverse⟩
  | a :: rest =>
    match m.step state a with
    | none => .error (tick,a)
    | some c => collect c.state (tick+1) (c.signals.reverseAux rev) rest

theorem collect_eq (s : S) (tick : Nat) (rev : List E) (xs : List A) :
    (collect m s tick rev xs).toOption =
      (m.runFrom s xs).map (fun c => ⟨c.state,rev.reverse ++ c.signals⟩) := by
  induction xs generalizing s tick rev with
  | nil => simp [collect,runFrom,Except.toOption]
  | cons a xs ih =>
    cases step : m.step s a with
    | none => simp [collect,runFrom,step,Except.toOption]
    | some c =>
      rw [collect,runFrom,step]
      simp only [ih]
      cases h : m.runFrom c.state xs <;> simp [h]

end Internal

private def replayFrom (s : S) (path : List A) : Option (Change S E) :=
  (Internal.collect m s 0 [] path).toOption

@[csimp] private theorem runFrom_fast : @runFrom = @replayFrom := by
  funext S A E game s path
  simpa [replayFrom] using (Internal.collect_eq game s 0 [] path).symm

def replay := m.runFrom m.initial

/-- Preserving each accepted step preserves successful recordings, including
signal order. The new system may accept additional inputs. -/
theorem runFrom_of_step (target : System S A E)
    (step : ∀ s a c, m.step s a = some c → target.step s a = some c)
    {s : S} {xs : List A} {out : Change S E} (run : m.runFrom s xs = some out) :
    target.runFrom s xs = some out := by
  induction xs generalizing s out with
  | nil => exact run
  | cons a xs ih =>
    rw [runFrom] at run ⊢
    cases h : m.step s a with
    | none => simp [h] at run
    | some c =>
      rw [step _ _ _ h]
      cases tail : m.runFrom c.state xs with
      | none => simp [h,tail] at run
      | some rest => simpa [h,tail,ih tail] using run

theorem runFrom_initial (base s : S) (xs : List A) :
    ({m with initial := base}).runFrom s xs = m.runFrom s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [runFrom,ih]

theorem replay_from (s : S) (xs : List A) :
    ({m with initial := s}).replay xs = m.runFrom s xs :=
  m.runFrom_initial s s xs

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

/-- Keep only the final state. Discard each step’s signals immediately. -/
def endpoint (s : S) : List A → Option S
  | [] => some s
  | a::rest => match m.step s a with
    | none => none
    | some c => endpoint c.state rest

theorem endpoint_append (s : S) (xs ys : List A) :
    m.endpoint s (xs ++ ys) = (m.endpoint s xs).bind (fun t => m.endpoint t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih => cases h : m.step s a <;> simp [endpoint,h,ih]

theorem endpoint_eq (s : S) (path : List A) :
    m.endpoint s path = (m.runFrom s path).map Change.state := by
  induction path generalizing s with
  | nil => rfl
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [endpoint,System.runFrom,step]
    | some c =>
      cases tail : m.runFrom c.state rest <;> simp [endpoint,System.runFrom,step,ih,tail]

theorem Internal.collect_error {s : S} {tick : Nat} {rev : List E} {xs : List A} {e : Nat × A}
    (bad : Internal.collect m s tick rev xs = .error e) :
    ∃ before a after t, xs = before ++ a :: after ∧ m.endpoint s before = some t ∧
      m.step t a = none ∧ e = (tick + before.length,a) := by
  induction xs generalizing s tick rev with
  | nil => contradiction
  | cons x xs ih =>
    rw [Internal.collect] at bad
    cases step : m.step s x with
    | none =>
      rw [step] at bad
      exact ⟨[],x,xs,s,rfl,rfl,step,(Except.error.inj bad).symm⟩
    | some c =>
      rw [step] at bad
      obtain ⟨pre,a,post,t,eq,path,reject,why⟩ := ih bad
      exact ⟨x :: pre,a,post,t,by simp [eq],by simp [endpoint,step,path],reject,
        by rw [why,List.length_cons]; congr 1; omega⟩

end System
end Gamelib
