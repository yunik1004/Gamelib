import Gamelib.Simulation.Dynamics.Basic

/-! Group effects into atomic steps and dispatch actions to the first matching route. -/

namespace Gamelib

/-- Discard all changes and events when any operation fails. -/
abbrev Effect (State Event : Type) := State → Option (Change State Event)

namespace Effect
variable {S E : Type}
def update (f : S → S) : Effect S E := fun s => some ⟨f s,[]⟩
def require (test : S → Bool) : Effect S E :=
  fun s => if test s then some ⟨s,[]⟩ else none
def emit (e : E) : Effect S E := fun s => some ⟨s,[e]⟩
def applyChange (f : S → Change S E) : Effect S E := fun s => some (f s)

/-- Apply effects in order, passing the updated state to each subsequent effect.
Return all signals in emission order or nothing on the first failure.
Compiled calls traverse the list with a tail-recursive loop. -/
def batch : List (Effect S E) → Effect S E
  | [] => fun s => some ⟨s,[]⟩
  | op :: rest => fun s => do
    let c ← op s
    let tail ← batch rest c.state
    return ⟨tail.state,c.signals ++ tail.signals⟩

private def collect : List (Effect S E) → S → List E → Option (Change S E)
  | [], s, rev => some ⟨s,rev.reverse⟩
  | op :: rest, s, rev =>
    match op s with
    | none => none
    | some c => collect rest c.state (c.signals.reverseAux rev)

private theorem collect_eq (ops : List (Effect S E)) (s : S) (rev : List E) :
    collect ops s rev = (batch ops s).map (fun c => ⟨c.state,rev.reverse ++ c.signals⟩) := by
  induction ops generalizing s rev with
  | nil => simp [collect,batch]
  | cons op rest ih =>
    cases h : op s with
    | none => simp [collect,batch,h]
    | some c =>
      cases k : batch rest c.state <;> simp [collect,batch,h,ih,k,List.reverseAux_eq]

private def batchFast (ops : List (Effect S E)) : Effect S E := fun s => collect ops s []

@[csimp] private theorem batch_fast : @batch = @batchFast := by
  funext S E ops s
  cases h : batch ops s <;> simp [batchFast,collect_eq,h]

/-- Run two batches as one. Failure in either batch discards both batches' signals. -/
theorem batch_append (xs ys : List (Effect S E)) (s : S) :
    batch (xs ++ ys) s = (do
      let x ← batch xs s
      let y ← batch ys x.state
      return ⟨y.state,x.signals ++ y.signals⟩) := by
  induction xs generalizing s with
  | nil => cases h : batch ys s <;> simp [batch,h]
  | cons op rest ih =>
    cases h : op s with
    | none => simp [batch,h]
    | some c =>
      cases k : batch rest c.state with
      | none => simp [batch,h,ih,k]
      | some x => cases t : batch ys x.state <;> simp [batch,h,ih,k,t]

/-- Grouping effects into named stages preserves the final state, signal order and failures. -/
theorem batch_flatten (stages : List (List (Effect S E))) :
    batch stages.flatten = batch (stages.map batch) := by
  induction stages with
  | nil => rfl
  | cons stage rest ih =>
    funext s
    rw [List.flatten_cons,batch_append,ih,List.map_cons]
    rfl

theorem rollback (op : Effect S E) (rest : List (Effect S E)) (s : S) (c : Change S E)
    (first : op s = some c) (failed : batch rest c.state = none) :
    batch (op :: rest) s = none := by simp [batch,first,failed]
section
variable {T F : Type} (get : T → S) (put : T → S → T) (signal : E → F)

/-- Run a local effect on part of a larger state. On success, write the new
part back and translate each signal in order. Rejection skips the write. -/
def focus (op : Effect S E) : Effect T F := fun t =>
  (op (get t)).map fun c => ⟨put t c.state,c.signals.map signal⟩

@[simp] theorem focus_eq_none_iff (op : Effect S E) (t : T) :
    focus get put signal op t = none ↔ op (get t) = none := by
  simp [focus]

/-- Access nested state directly or through two successive projections. -/
theorem focus_focus {U G : Type} (read : U → T) (write : U → T → U) (wrap : F → G)
    (op : Effect S E) :
    focus read write wrap (focus get put signal op) =
      focus (get ∘ read) (fun u s => write u (put (read u) s)) (wrap ∘ signal) op := by
  funext u
  simp [focus,Function.comp_def]

/-- Write the local result once instead of after each operation. The setter must
preserve an unchanged part, expose the last write and forget prior writes. -/
theorem focus_batch
    (unchanged : ∀ t, put t (get t) = t)
    (readBack : ∀ t s, get (put t s) = s)
    (overwrite : ∀ t s s', put (put t s) s' = put t s')
    (ops : List (Effect S E)) :
    focus get put signal (batch ops) = batch (ops.map (focus get put signal)) := by
  induction ops with
  | nil => funext t; simp [focus,batch,unchanged]
  | cons op rest ih =>
    funext t
    simp only [List.map_cons,batch,← ih]
    cases h : op (get t) with
    | none => simp [focus,h]
    | some c =>
      cases k : batch rest c.state <;> simp [focus,h,k,readBack,overwrite]

end

end Effect

structure Route (State Action Event : Type) where
  label : String
  select : State → Action → Option (Effect State Event)

/-- Select a route by its input state and action, then run its effects atomically. -/
def Route.batch {S A E : Type} (label : String) (accepts : S → A → Bool)
    (effects : S → A → List (Effect S E)) : Route S A E :=
  ⟨label, fun s a => if accepts s a then some (Effect.batch (effects s a)) else none⟩

abbrev Workflow (S A E : Type) := List (Route S A E)
namespace Workflow
variable {S A E : Type} (flow : Workflow S A E)

def applicable (s : S) (a : A) :=
  flow.filterMap fun r => (r.select s a).map fun _ => r.label

/-- A failed guard on a selected route prevents fallback to another route. -/
def dispatch (s : S) (a : A) : Option (String × Option (Change S E)) := do
  let (label,op) ← flow.findSome? fun r => (r.select s a).map fun op => (r.label,op)
  return (label,op s)

def step (s : S) (a : A) := (dispatch flow s a).bind Prod.snd
def system (initial : S) : System S A E := ⟨initial,step flow⟩
end Workflow

/-- Advance after success or exhaustion. Attempts start at one for each stage. -/
structure Retry where
  limit : Nat
  positive : 0 < limit := by decide

namespace Retry
variable {S : Type} (policy : Retry)

def next (stage : S) (attempt : Nat) (success : Bool) (following : Option S) :
    Option (S × Nat) :=
  if !success && attempt < policy.limit then some (stage,attempt+1)
  else following.map (·,1)

theorem bounded (s : S) (attempt : Nat) (ok : Bool) (following : Option S)
    {t : S} {n : Nat} (h : policy.next s attempt ok following = some (t,n)) :
    1 ≤ n ∧ n ≤ policy.limit := by
  have := policy.positive
  unfold next at h
  split at h
  · simp_all
    omega
  · cases following <;> simp_all <;> omega
end Retry
end Gamelib
