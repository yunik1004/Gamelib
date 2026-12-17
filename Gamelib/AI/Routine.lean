import Gamelib.AI.Planning
import Gamelib.Simulation.Dynamics.Basic
import Gamelib.Verification.Orbit.Basic

namespace Gamelib

/-- A behavior with explicit, caller-typed memory between ticks. -/
structure Routine (S A M : Type) where
  initial : M
  tick : M → S → Status A × M

namespace Routine

variable {S A M N E : Type}

inductive Mode where
  | resume
  | reactive
  deriving DecidableEq, Repr

/-- Only the running child retains memory. -/
inductive Cursor (M N : Type) where
  | left (memory : M)
  | right (memory : N)
  deriving DecidableEq, Repr, Hashable

def leaf (b : Behavior S A) : Routine S A Unit :=
  ⟨(),fun _ s => (b s,())⟩

variable (r : Routine S A M)

/-- Both terminal outcomes reset memory for the next tick. -/
def step (m : M) (s : S) : Status A × M :=
  match r.tick m s with
  | (.running a,next) => (.running a,next)
  | (result,_) => (result,r.initial)

theorem step_status (m : M) (s : S) : (r.step m s).1 = (r.tick m s).1 := by
  unfold step
  split <;> simp_all

theorem reset (m : M) (s : S) (done : ∀ a, (r.step m s).1 ≠ .running a) :
    (r.step m s).2 = r.initial := by
  unfold step at *
  split <;> simp_all

def trace (m : M) : List S → List (Status A) × M
  | [] => ([],m)
  | s :: ss =>
    let (result,next) := r.step m s
    let (rest,last) := trace next ss
    (result :: rest,last)

private def traceRev (rev : List (Status A)) (m : M) : List S → List (Status A) × M
  | [] => (rev.reverse,m)
  | s :: ss =>
    let (result,next) := r.step m s
    traceRev (result :: rev) next ss

private theorem traceRev_eq (rev : List (Status A)) (m : M) (states : List S) :
    r.traceRev rev m states = ((rev.reverse ++ (r.trace m states).1),(r.trace m states).2) := by
  induction states generalizing m rev with
  | nil => simp [traceRev,trace]
  | cons s ss ih => simp [traceRev,trace,ih]

private def traceTR := r.traceRev []

@[csimp] private theorem trace_eq : @trace = @traceTR := by
  funext S A M routine m states
  simp [traceTR,traceRev_eq]

theorem trace_append (m : M) (xs ys : List S) :
    r.trace m (xs ++ ys) =
      let (first,next) := r.trace m xs
      let (rest,last) := r.trace next ys
      (first ++ rest,last) := by
  induction xs generalizing m <;> simp_all [trace]

private def combine (mode : Mode) (pass : Status A → Bool) (q : Routine S A N) :
    Routine S A (Cursor M N) where
  initial := .left r.initial
  tick cursor s :=
    let right := fun n =>
      let (result,next) := q.step n s
      (result, Cursor.right next)
    let attempt := fun m n =>
      let (result,next) := r.step m s
      if pass result then right n else (result, Cursor.left next)
    match cursor with
    | .left m => attempt m q.initial
    | .right n =>
      match mode with
      | .resume => right n
      | .reactive => attempt r.initial n

/-- Continue to the right child on success. -/
def sequence (mode : Mode) (q : Routine S A N) :=
  r.combine mode (fun | .success => true | _ => false) q

/-- Continue to the right child on failure. -/
def selector (mode : Mode) (q : Routine S A N) :=
  r.combine mode (fun | .failure => true | _ => false) q

theorem sequence_resume (q : Routine S A N) (n : N) (s : S) :
    ((r.sequence .resume q).step (.right n) s).1 = (q.step n s).1 := by
  rw [step_status]
  rfl

theorem selector_resume (q : Routine S A N) (n : N) (s : S) :
    ((r.selector .resume q).step (.right n) s).1 = (q.step n s).1 := by
  rw [step_status]
  rfl

theorem sequence_reactive (q : Routine S A N) (n : N) (s : S)
    (stop : (r.step r.initial s).1 ≠ .success) :
    ((r.sequence .reactive q).step (.right n) s).1 = (r.step r.initial s).1 := by
  rw [step_status]
  simp only [sequence,combine]
  cases h : (r.step r.initial s).1 <;> simp_all

theorem selector_preempt (q : Routine S A N) (n : N) (s : S) (a : A)
    (urgent : (r.step r.initial s).1 = .running a) :
    (r.selector .reactive q).step (.right n) s =
      (.running a,.left (r.step r.initial s).2) := by
  unfold step
  simp only [selector,combine,urgent]
  rfl

/-- Reactive composition of stateless leaves agrees with the original behaviors
regardless of which leaf ran on the previous tick. -/
theorem reactive_leaves (x y : Behavior S A) (m : Cursor Unit Unit) (s : S) :
    (((leaf x).sequence .reactive (leaf y)).step m s).1 = Behavior.sequence [x,y] s ∧
    (((leaf x).selector .reactive (leaf y)).step m s).1 = Behavior.selector [x,y] s := by
  rw [step_status,step_status]
  cases m <;> cases hx : x s <;> cases hy : y s <;>
    simp [sequence,selector,combine,leaf,step,Behavior.sequence,Behavior.selector,hx,hy]

/-- External actions update the world between AI ticks. -/
inductive Input (A : Type) where
  | tick
  | external (action : A)
  deriving DecidableEq, Repr, Hashable

def command (x : S × M) : Input A → Option A × M
  | .external a => (some a,x.2)
  | .tick =>
    match r.step x.2 x.1 with
    | (.running a,next) => (some a,next)
    | (_,next) => (none,next)

variable (world : System S A E)

/-- A terminal tick consumes no world action. A rejected action rejects the whole step. -/
def system : System (S × M) (Input A) E where
  initial := (world.initial,r.initial)
  step x i :=
    let (action,next) := r.command x i
    match action with
    | none => some ⟨(x.1,next),[]⟩
    | some a => (world.step x.1 a).map fun c => ⟨(c.state,next),c.signals⟩

/-- Search for this predicate before the invalid tick is issued. -/
def rejected (x : S × M) := ((r.system world).step x .tick).isNone

theorem rejected_iff (x : S × M) :
    r.rejected world x ↔ ∃ a, (r.step x.2 x.1).1 = .running a ∧ world.step x.1 a = none := by
  generalize h : r.step x.2 x.1 = pair
  obtain ⟨status,m⟩ := pair
  cases status <;> simp [rejected,system,command,h]

/-- A successful tick or external input applies at most one actual world action. -/
theorem step_world {x : S × M} {i : Input A} {c : Change (S × M) E}
    (hit : (r.system world).step x i = some c) :
    world.runFrom x.1 (r.command x i).1.toList = some ⟨c.state.1,c.signals⟩ := by
  simp only [system] at hit
  cases h : (r.command x i).1 with
  | none =>
    simp [h] at hit
    subst c
    rfl
  | some a =>
    simp [h] at hit
    obtain ⟨d,eq,rfl⟩ := hit
    simp [System.runFrom,eq]

/-- Every accepted input trace projects to a world replay with the same state and signals. -/
theorem run_world (x : S × M) (inputs : List (Input A)) {out : Change (S × M) E}
    (hit : (r.system world).runFrom x inputs = some out) :
    ∃ actions, actions.length ≤ inputs.length ∧
      world.runFrom x.1 actions = some ⟨out.state.1,out.signals⟩ := by
  induction inputs generalizing x out with
  | nil =>
    simp [System.runFrom] at hit
    subst out
    exact ⟨[],Nat.le_refl _,rfl⟩
  | cons i rest ih =>
    rw [System.runFrom] at hit
    cases h : (r.system world).step x i with
    | none => simp [h] at hit
    | some c =>
      cases t : (r.system world).runFrom c.state rest with
      | none => simp [h,t] at hit
      | some d =>
        simp [h,t] at hit
        subst out
        obtain ⟨as,len,eq⟩ := ih c.state t
        refine ⟨(r.command x i).1.toList ++ as,?_,?_⟩
        · cases (r.command x i).1 <;> simp <;> omega
        · rw [System.run_append,r.step_world world h]
          simp [eq]

inductive Stop (A : Type) where
  | success
  | failure
  | rejected (action : A)
  deriving Repr, DecidableEq

/-- Run an autonomous tick, stopping on the first terminal or rejected action. -/
def advance (x : S × M) : Except (Stop A) (S × M) :=
  match r.step x.2 x.1 with
  | (.success,_) => .error .success
  | (.failure,_) => .error .failure
  | (.running a,m) =>
    match world.step x.1 a with
    | none => .error (.rejected a)
    | some c => .ok (c.state,m)

theorem advance_ok {x y : S × M} :
    r.advance world x = .ok y ↔
      ∃ a signals, r.step x.2 x.1 = (.running a,y.2) ∧
        (r.system world).step x .tick = some ⟨y,signals⟩ := by
  generalize h : r.step x.2 x.1 = pair
  obtain ⟨status,m⟩ := pair
  cases status with
  | success | failure => simp [advance,h]
  | running a =>
    cases res : world.step x.1 a <;> simp [advance,system,command,h,res]
    grind

variable [DecidableEq S] [Hashable S] [DecidableEq M] [Hashable M]

/-- Cache autonomous world and memory states for random access by tick. -/
def timeline (limit : Nat) := Orbit.prepare (r.advance world) (world.initial,r.initial) limit

/-- No external input is interleaved. Memory participates in cycle detection. -/
def inspect (limit : Nat) := Orbit.scan (r.advance world) (world.initial,r.initial) limit

theorem cycle_running {limit i j : Nat} {s : S × M}
    (hit : r.inspect world limit = .cycle i j s) (n : Nat) :
    ∃ x a m c, Orbit.after (r.advance world) (world.initial,r.initial) n = .ok x ∧
      r.step x.2 x.1 = (.running a,m) ∧ (r.system world).step x .tick = some c := by
  obtain ⟨x,hx⟩ := Orbit.forever _ _ hit n
  obtain ⟨y,hy⟩ := Orbit.forever _ _ hit (n+1)
  rw [Orbit.after,hx] at hy
  obtain ⟨a,signals,step,accepted⟩ := (r.advance_ok world).mp hy
  exact ⟨x,a,y.2,⟨y,signals⟩,hx,step,accepted⟩

end Routine
end Gamelib
