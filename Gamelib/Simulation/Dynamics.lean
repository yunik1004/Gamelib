import Gamelib.Core.Foundation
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

private def replayFrom (s : S) (path : List A) : Option (Change S E) :=
  (m.foldSignals (fun rev e => e :: rev) s [] path).map fun (t,rev) => ⟨t,rev.reverse⟩

@[csimp] private theorem runFrom_fast : @runFrom = @replayFrom := by
  funext S A E game s path
  rw [replayFrom,foldSignals_eq]
  cases game.runFrom s path <;> simp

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

/-- Feed every signal into the next system in order. A rejected input in either
system rejects the whole step, including earlier signals from that step. -/
def pipe {T F : Type} (next : System T E F) : System (S × T) A F where
  initial := (m.initial,next.initial)
  step s a := do
    let first ← m.step s.1 a
    let second ← next.runFrom s.2 first.signals
    return ⟨(first.state,second.state),second.signals⟩

theorem pipe_runFrom {T F : Type} (next : System T E F) (s : S) (t : T) (xs : List A) :
    (m.pipe next).runFrom (s,t) xs = (do
      let first ← m.runFrom s xs
      let second ← next.runFrom t first.signals
      return ⟨(first.state,second.state),second.signals⟩) := by
  induction xs generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    have step (st : S × T) : (m.pipe next).step st x = (do
      let u ← m.step st.1 x
      let v ← next.runFrom st.2 u.signals
      return ⟨(u.state,v.state),v.signals⟩) := rfl
    cases h : m.step s x with
    | none => simp [runFrom,step,h]
    | some out =>
      cases ht : m.runFrom out.state xs <;>
        cases hn : next.runFrom t out.signals <;>
        simp [runFrom,step,h,ih,ht,run_append,hn,Option.bind_assoc]

theorem pipe_replay {T F : Type} (next : System T E F) (xs : List A) :
    (m.pipe next).replay xs = (do
      let first ← m.replay xs
      let second ← next.replay first.signals
      return ⟨(first.state,second.state),second.signals⟩) :=
  m.pipe_runFrom next _ _ xs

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

/-- Evaluate only the final transition, discarding setup signals. An empty path returns
the base value. A rejected action anywhere in the path returns none. -/
def inspectLast {V : Type} (base : V) (read : S → A → Change S E → V)
    (path : List A) : Option V :=
  match path.getLast? with
  | none => some base
  | some a => do
    let s ← m.endpoint m.initial path.dropLast
    let out ← m.step s a
    return read s a out

theorem inspectLast_append {V : Type} (base : V) (read : S → A → Change S E → V)
    (prior : List A) (a : A) :
    m.inspectLast base read (prior ++ [a]) = (do
      let before ← m.replay prior
      let out ← m.step before.state a
      return read before.state a out) := by
  simp [inspectLast,List.getLast?_append,endpoint_eq,replay]
  cases m.runFrom m.initial prior <;> rfl

theorem inspectLast_map {V W : Type} (base : V) (read : S → A → Change S E → V)
    (path : List A) (f : V → W) :
    (m.inspectLast base read path).map f =
      m.inspectLast (f base) (fun s a out => f (read s a out)) path := by
  unfold inspectLast
  cases path.getLast? with
  | none => rfl
  | some a =>
    cases m.endpoint m.initial path.dropLast with
    | none => rfl
    | some s => cases h : m.step s a <;> simp [h]

/-- Recover a record from the input sequence when every step along that sequence
updates the record as specified. The step proof may use the entire preceding path. -/
theorem run_record {R : Type} (read : S → R) (update : R → A → R)
    {start : S} {path : List A} {out : Change S E}
    (run : m.runFrom start path = some out)
    (check : ∀ prior a rest s c, path = prior ++ a :: rest →
      m.endpoint start prior = some s → m.step s a = some c →
      read c.state = update (read s) a) :
    read out.state = path.foldl update (read start) := by
  have endState := m.endpoint_eq start path
  rw [run,Option.map_some] at endState
  clear run
  induction path generalizing start with
  | nil =>
    simp [endpoint] at endState
    rw [endState]
    rfl
  | cons a rest ih =>
    cases step : m.step start a with
    | none => simp [endpoint,step] at endState
    | some next =>
      have first := check [] a rest start next rfl rfl step
      rw [List.foldl_cons,← first]
      apply ih (start := next.state)
      · intro prior b tail s c split setup ok
        apply check (a :: prior) b tail s c (by simp [split]) _ ok
        simpa [endpoint,step] using setup
      · simpa [endpoint,step] using endState

inductive Reachable : S → Prop where
  | start : Reachable m.initial
  | next {s : S} {a : A} {c : Change S E} :
    Reachable s → m.step s a = some c → Reachable c.state

theorem invariant (p : S → Prop) (base : p m.initial)
    (preserve : ∀ s a c, p s → m.step s a = some c → p c.state)
    {s : S} (h : m.Reachable s) : p s := by
  induction h with
  | start => exact base
  | next _ step ih => exact preserve _ _ _ ih step

/-- Lift a one-step event audit to any accepted trace. The observer recovers
the final record from the starting record and the emitted signals alone. -/
theorem audit_runFrom {R : Type} (valid : S → Prop) (record : S → R)
    (observe : R → E → Option R)
    (check : ∀ s a c, valid s → m.step s a = some c →
      valid c.state ∧ c.signals.foldlM observe (record s) = some (record c.state))
    {s : S} {actions : List A} {out : Change S E} (start : valid s)
    (run : m.runFrom s actions = some out) :
    valid out.state ∧ out.signals.foldlM observe (record s) = some (record out.state) := by
  induction actions generalizing s out with
  | nil =>
    simp [runFrom] at run
    cases run
    exact ⟨start,rfl⟩
  | cons a rest ih =>
    cases first : m.step s a with
    | none => simp [runFrom,first] at run
    | some c =>
      cases tail : m.runFrom c.state rest with
      | none => simp [runFrom,first,tail] at run
      | some next =>
        simp [runFrom,first,tail] at run
        cases run
        obtain ⟨vc,hc⟩ := check _ _ _ start first
        obtain ⟨vt,ht⟩ := ih vc tail
        exact ⟨vt,by simp [List.foldlM_append,hc,ht]⟩

/-- If each step appends exactly its new receipts without duplicates, the
same holds for any accepted continuation of a saved receipt list. -/
theorem run_receipts {K : Type} (record : S → List K) (receipt : E → Option K)
    (check : ∀ s a c, (record s).Nodup → m.step s a = some c →
      record c.state = record s ++ c.signals.filterMap receipt ∧ (record c.state).Nodup)
    {s : S} {path : List A} {out : Change S E} (valid : (record s).Nodup)
    (run : m.runFrom s path = some out) :
    record out.state = record s ++ out.signals.filterMap receipt ∧ (record out.state).Nodup := by
  induction path generalizing s out with
  | nil =>
    simp [runFrom] at run
    cases run
    simp [valid]
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [runFrom,h] at run
    | some c =>
      cases t : m.runFrom c.state rest with
      | none => simp [runFrom,h,t] at run
      | some tail =>
        simp [runFrom,h,t] at run
        cases run
        obtain ⟨eq,nd⟩ := check _ _ _ valid h
        obtain ⟨last,done⟩ := ih nd t
        exact ⟨by simp [last,eq,List.filterMap_append],done⟩

theorem run_reachable {s : S} (h : m.Reachable s) {actions : List A}
    {c : Change S E} (run : m.runFrom s actions = some c) : m.Reachable c.state := by
  induction actions generalizing s c with
  | nil => simp [runFrom] at run; subst c; exact h
  | cons a rest ih =>
    cases hs : m.step s a with
    | none => simp [runFrom, hs] at run
    | some next =>
      cases ht : m.runFrom next.state rest with
      | none => simp [runFrom, hs, ht] at run
      | some tail =>
        simp [runFrom, hs, ht] at run
        subst c
        exact ih (c := tail) (.next h hs) ht

section Signals
/-- Extract one channel from a combined log. A per-step projection preserves
the endpoint, signal order and rejection of every finite input sequence. -/
theorem runFrom_filterMap {F : Type} (target : System S A F) (select : E → Option F)
    (step : ∀ s a, target.step s a =
      (m.step s a).map fun c => ⟨c.state,c.signals.filterMap select⟩)
    (s : S) (xs : List A) :
    target.runFrom s xs =
      (m.runFrom s xs).map fun c => ⟨c.state,c.signals.filterMap select⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [runFrom,runFrom,step]
    cases m.step s a with
    | none => rfl
    | some c => cases tail : m.runFrom c.state xs <;> simp [ih,tail,List.filterMap_append]

/-- A projection that commutes with each transition preserves rejected
recordings, the projected final state and the order of selected signals. -/
theorem runFrom_project {T B : Type} (target : System T B E)
    (state : S → T) (input : A → B) (keep : E → Bool)
    (step : ∀ s a, target.step (state s) (input a) =
      (m.step s a).map fun c => ⟨state c.state,c.signals.filter keep⟩)
    (s : S) (xs : List A) :
    target.runFrom (state s) (xs.map input) =
      (m.runFrom s xs).map fun c => ⟨state c.state,c.signals.filter keep⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,runFrom,runFrom,step]
    cases m.step s a with
    | none => rfl
    | some c => cases tail : m.runFrom c.state xs <;> simp [ih,tail]

variable {F G : Type} (emit : E → List F)

/-- Drop, rename or expand signals in order. Retain the original state,
inputs and transition failures. -/
def mapSignals : System S A F where
  initial := m.initial
  step s a := (m.step s a).map fun c => ⟨c.state,c.signals.flatMap emit⟩

theorem mapSignals_runFrom (s : S) (xs : List A) :
    (m.mapSignals emit).runFrom s xs =
      (m.runFrom s xs).map fun c => ⟨c.state,c.signals.flatMap emit⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [runFrom,runFrom]
    have step : (m.mapSignals emit).step s a =
        (m.step s a).map (fun c => ⟨c.state,c.signals.flatMap emit⟩) := rfl
    rw [step]
    cases h : m.step s a with
    | none => simp
    | some c =>
      cases tail : m.runFrom c.state xs <;>
        simp [ih,tail,List.flatMap_append]

theorem mapSignals_replay (xs : List A) :
    (m.mapSignals emit).replay xs =
      (m.replay xs).map fun c => ⟨c.state,c.signals.flatMap emit⟩ :=
  m.mapSignals_runFrom emit m.initial xs

theorem mapSignals_endpoint (s : S) (xs : List A) :
    (m.mapSignals emit).endpoint s xs = m.endpoint s xs := by
  rw [endpoint_eq,endpoint_eq,mapSignals_runFrom]
  simp [Function.comp_def]

theorem mapSignals_reachable (s : S) :
    (m.mapSignals emit).Reachable s ↔ m.Reachable s := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | @next prev a change _ step ih =>
      obtain ⟨c,ok,eq⟩ := Option.map_eq_some_iff.mp step
      cases eq
      exact .next ih ok
  · intro h
    induction h with
    | start => exact .start
    | @next prev a c _ step ih =>
      exact Reachable.next (a := a) (c := ⟨c.state,c.signals.flatMap emit⟩) ih
        (by simp [mapSignals,step])

theorem mapSignals_comp (next : F → List G) :
    (m.mapSignals emit).mapSignals next =
      m.mapSignals (fun e => (emit e).flatMap next) := by
  simp [mapSignals,Function.comp_def,List.flatMap_assoc]

end Signals

end System
end Gamelib
