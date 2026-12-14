import Gamelib.Simulation.Dynamics
import Gamelib.Verification.Progress
import Std.Data.HashMap
import Std.Data.HashSet

namespace Gamelib

/-- A finite transition graph. Dead ends stutter for temporal evaluation. -/
structure Model (S : Type) where
  states : List S
  next : S → List S

inductive CTL (S : Type) where
  | atom (p : S → Bool)
  | neg (p : CTL S)
  | both (p q : CTL S)
  | ex (p : CTL S)
  | eu (p q : CTL S)
  | au (p q : CTL S)

namespace CTL
variable {S : Type}
def ax (p : CTL S) := neg (ex (neg p))
def ef (p : CTL S) := eu (.atom fun _ => true) p
def af (p : CTL S) := au (.atom fun _ => true) p
def eg (p : CTL S) := neg (af (neg p))
def ag (p : CTL S) := neg (ef (neg p))
def implies (p q : CTL S) := neg (both p (neg q))
end CTL

namespace Model
variable {S : Type} (m : Model S)

def deadlocks (terminal : S → Bool) :=
  m.states.filter fun s => !terminal s && (m.next s).isEmpty

theorem deadlocks_iff (terminal : S → Bool) :
    m.deadlocks terminal = [] ↔ ∀ s ∈ m.states, terminal s = false → m.next s ≠ [] := by
  simp [deadlocks,List.filter_eq_nil_iff]

def successors (s : S) := match m.next s with
  | [] => [s]
  | xs => xs

variable [DecidableEq S]

def valid := decide m.states.Nodup && m.states.all fun s => (m.next s).all m.states.contains

theorem valid_iff : m.valid = true ↔ m.states.Nodup ∧
    ∀ s ∈ m.states, ∀ t ∈ m.next s, t ∈ m.states := by simp [valid]

/-- An inductive certificate for all finite prefixes, including prefixes of infinite runs. -/
theorem invariant (ok : m.valid) {s t : S} (start : s ∈ m.states) (path : PathTo m.next s t)
    (rule : Check S) (checked : m.states.all rule.test) : rule.test t := by
  exact List.all_eq_true.mp checked t
    (path.stays (· ∈ m.states) start (m.valid_iff.mp ok).2)

variable [Hashable S]

private def distinct (seen : Std.HashSet S) : List S → Bool
  | [] => true
  | s::rest => if seen.contains s then false else distinct (seen.insert s) rest

private theorem distinct_iff (seen : Std.HashSet S) (states : List S) :
    distinct seen states ↔ states.Nodup ∧ ∀ s ∈ states, s ∉ seen := by
  induction states generalizing seen with
  | nil => simp [distinct]
  | cons s rest ih =>
    simp [distinct,ih,Std.HashSet.mem_insert]
    grind

/-- Validate large state spaces with hashed membership. -/
def indexedValid :=
  let index := Std.HashSet.ofList m.states
  distinct ∅ m.states && m.states.all fun s => (m.next s).all index.contains

theorem indexedValid_eq : m.indexedValid = m.valid := by
  apply Bool.eq_iff_iff.mpr
  simp [indexedValid,valid,distinct_iff,Std.HashSet.contains_ofList]

/-- Reverse propagation. Existential predecessors need one successor and universal
predecessors need them all. Every reached vertex enters the queue once. -/
private def untilSet (allPaths : Bool) (stay goal : List S) : List S := Id.run do
  let mut parents : Std.HashMap S (List S) := ∅
  let mut needed : Std.HashMap S Nat := ∅
  let mut queue := goal.toArray
  for s in goal do needed := needed.insert s 0
  for s in stay do
    if needed.contains s then continue
    let edges := m.successors s
    needed := needed.insert s (if allPaths then edges.length else 1)
    for t in edges do
      parents := parents.insert t (s :: parents.getD t [])
  for i in [:m.states.length] do
    let some t := queue[i]? | break
    for s in parents.getD t [] do
      let n := needed.getD s 0
      if n == 0 then continue
      needed := needed.insert s (n-1)
      if n == 1 then queue := queue.push s
  return queue.toList

private def eval : CTL S → List S
  | .atom p => m.states.filter p
  | .neg p => let yes := Std.HashSet.ofList (eval p); m.states.filter fun s => !yes.contains s
  | .both p q => let yes := Std.HashSet.ofList (eval q); (eval p).filter yes.contains
  | .ex p => let yes := Std.HashSet.ofList (eval p); m.states.filter fun s => (m.successors s).any yes.contains
  | .eu p q => m.untilSet false (eval p) (eval q)
  | .au p q => m.untilSet true (eval p) (eval q)

def satisfying (formula : CTL S) : Option (List S) :=
  if m.indexedValid then some (m.eval formula) else none

def holds (s : S) (formula : CTL S) : Option Bool := do
  guard (m.states.contains s)
  return (← m.satisfying formula).contains s

theorem atom_iff (s : S) (p : S → Bool) :
    m.holds s (.atom p) = some true ↔ m.valid ∧ s ∈ m.states ∧ p s := by
  by_cases h : m.valid <;> by_cases hs : s ∈ m.states <;>
    simp [holds,satisfying,indexedValid_eq,eval,guard,h,hs] <;> decide

end Model

def System.model {S A E : Type} (m : System S A E) (states : List S) (choices : List A) :
    Model S := ⟨states, fun s => choices.filterMap fun a => (m.step s a).map Change.state⟩

inductive LTL (S : Type) where
  | atom (p : S → Bool)
  | neg (p : LTL S)
  | both (p q : LTL S)
  | next (p : LTL S)
  | untilOp (p q : LTL S)

namespace LTL
variable {S : Type}
def eventually (p : LTL S) := untilOp (.atom fun _ => true) p
def always (p : LTL S) := neg (eventually (neg p))
def implies (p q : LTL S) := neg (both p (neg q))

def onPositions (read : Nat → S) : LTL S → CTL Nat
  | .atom p => .atom (p ∘ read)
  | .neg p => .neg (onPositions read p)
  | .both p q => .both (onPositions read p) (onPositions read q)
  | .next p => .ex (onPositions read p)
  | .untilOp p q => .eu (onPositions read p) (onPositions read q)
end LTL

/-- An infinite trace with a finite prefix and a nonempty repeating suffix. -/
structure Lasso (S : Type) where
  stem : List S
  first : S
  rest : List S := []

namespace Lasso
variable {S : Type} (l : Lasso S)
def loop := l.first :: l.rest
def positions := (l.stem ++ l.loop).toArray
def read (i : Nat) :=
  if i < l.stem.length then l.stem[i]?.getD l.first
  else l.loop[(i-l.stem.length) % l.loop.length]?.getD l.first

theorem periodic (i : Nat) (h : l.stem.length ≤ i) :
    l.read (i+l.loop.length) = l.read i := by
  have h' : ¬i + l.loop.length < l.stem.length := by omega
  have eq : i+l.loop.length-l.stem.length = i-l.stem.length+l.loop.length := by omega
  simp [read,h',Nat.not_lt.mpr h,eq]

private def graph : Model Nat :=
  let n := l.positions.size
  let back := l.stem.length
  ⟨List.range n,fun i => [if i+1 < n then i+1 else back]⟩

private def edgesFollow [DecidableEq S] (m : Model S) (known : S → Bool) :=
  let xs := l.positions
  let states := l.graph
  states.states.all fun i =>
    let s := xs[i]?.getD l.first
    known s && (states.next i).all fun j =>
      (m.successors s).contains (xs[j]?.getD l.first)

def follows [DecidableEq S] (m : Model S) :=
  m.valid && l.edgesFollow m m.states.contains

def followsIndexed [DecidableEq S] [Hashable S] (m : Model S) :=
  m.indexedValid && l.edgesFollow m (Std.HashSet.ofList m.states).contains

theorem followsIndexed_eq [DecidableEq S] [Hashable S] (m : Model S) :
    l.followsIndexed m = l.follows m := by
  simp [followsIndexed,follows,edgesFollow,Model.indexedValid_eq,Std.HashSet.contains_ofList]

private def wrap (stem period i : Nat) :=
  if i < stem then i else stem + (i-stem) % period

/-- The position in the stored prefix and loop at time i. -/
def position (i : Nat) := wrap l.stem.length l.loop.length i

/-- Scan backward. The last entry describes the next instant. -/
def fillUntil (stay goal : Nat → Bool) : Nat → Array Bool → Array Bool
  | 0, a => a
  | k+1, a => fillUntil stay goal k
      (a.push (goal k || (stay k && a.back?.getD false)))

private inductive Series where
  | pointwise (f : Nat → Bool)
  | table (stem period : Nat) (values : Array Bool)

private def Series.get (s : Series) (i : Nat) : Bool :=
  match s with
  | .pointwise f => f i
  | .table stem period a => a[stem + 2*period - wrap stem period i]?.getD false

/-- Materialize each until table once before its parent reads any entries. -/
private def series (xs : Array S) (stem period : Nat) : LTL S → Series
  | .atom p => .pointwise fun i => p (xs[wrap stem period i]?.getD l.first)
  | .neg p =>
    let a := series xs stem period p
    .pointwise fun i => !a.get i
  | .both p q =>
    let a := series xs stem period p
    let b := series xs stem period q
    .pointwise fun i => a.get i && b.get i
  | .next p =>
    let a := series xs stem period p
    .pointwise fun i => a.get (i+1)
  | .untilOp p q =>
    let a := series xs stem period p
    let b := series xs stem period q
    .table stem period (fillUntil a.get b.get (stem + 2*period) #[false])

/-- Evaluate at any time, including after the first loop. -/
def evaluate (p : LTL S) :=
  (l.series l.positions l.stem.length l.loop.length p).get

theorem evaluate_atom (p : S → Bool) (i : Nat) :
    l.evaluate (.atom p) i = p (l.positions[l.position i]?.getD l.first) := rfl

theorem position_eq (i : Nat) : l.position i =
    if i < l.stem.length then i else l.stem.length + (i-l.stem.length) % l.loop.length := rfl

def holds (p : LTL S) : Bool := l.evaluate p 0

def weakFair (enabled taken : S → Bool) := !(l.loop.all enabled) || l.loop.any taken
def strongFair (enabled taken : S → Bool) := !(l.loop.any enabled) || l.loop.any taken

theorem strongFair_iff (enabled taken : S → Bool) :
    l.strongFair enabled taken ↔ (∃ s ∈ l.loop, enabled s) → ∃ s ∈ l.loop, taken s := by
  simp [strongFair,List.any_eq_true,← Bool.not_eq_true]
  grind

end Lasso
end Gamelib

namespace Gamelib.System
variable {S A E : Type} [DecidableEq S] (m : System S A E)

/-- A finite inductive enclosure may include unreachable states. -/
def certifies (states : List S) (actions : List A) (rule : Check S) :=
  states.contains m.initial && (m.model states actions).valid && states.all rule.test

theorem certified (states : List S) (actions : List A) (rule : Check S)
    (ok : m.certifies states actions rule) (complete : ∀ a, a ∈ actions)
    {s : S} (reachable : m.Reachable s) : rule.test s = true := by
  simp only [certifies,Bool.and_eq_true,List.contains_iff_mem,Model.valid_iff,List.all_eq_true] at ok
  apply ok.2
  apply m.invariant (· ∈ states) ok.1.1 _ reachable
  intro t a c ht step
  apply ok.1.2.2 t ht c.state
  exact List.mem_filterMap.mpr ⟨a,complete a,by simp [step]⟩

end Gamelib.System
