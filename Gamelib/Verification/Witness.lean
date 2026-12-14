import Gamelib.Verification.Model

namespace Gamelib

/-- The path lists the visited states after the starting state, including the trapped endpoint.
The closed region can include other states with no route to a goal. -/
structure Softlock (S : Type) where
  path : List S
  region : List S
  deriving DecidableEq, Repr

namespace Model
variable {S : Type} [DecidableEq S] (m : Model S)

def follow (start : S) : List S → Option S
  | [] => some start
  | t::rest => if t ∈ m.next start then follow t rest else none

theorem follow_sound {s t : S} {steps : List S} (h : m.follow s steps = some t) :
    PathTo m.next s t := by
  induction steps generalizing s with
  | nil => simp [follow] at h; subst t; exact .here _
  | cons x xs ih =>
    simp only [follow] at h
    split at h
    · exact .step (by assumption) (ih h)
    · contradiction

variable [Hashable S]

/-- Check a witness without relying on temporal formula evaluation. -/
def trapped (start : S) (goal : S → Bool) (w : Softlock S) :=
  let inside := Std.HashSet.ofList w.region
  (m.follow start w.path).any inside.contains &&
    w.region.all fun s => !goal s && (m.next s).all inside.contains

theorem trapped_sound {start : S} {goal : S → Bool} {w : Softlock S}
    (h : m.trapped start goal w) :
    ∃ t, PathTo m.next start t ∧ ∀ u, PathTo m.next t u → goal u = false := by
  cases route : m.follow start w.path with
  | none => simp [trapped,route] at h
  | some t =>
    simp [trapped,route,Std.HashSet.contains_ofList] at h
    obtain ⟨mem,closed⟩ := h
    refine ⟨t,m.follow_sound route,fun u path => ?_⟩
    exact (closed u (path.stays (· ∈ w.region) mem fun s hs => (closed s hs).2)).1

private def search (start : S) (target : S → Bool) : Option (List S) := Id.run do
  unless m.indexedValid && m.states.contains start do return none
  if target start then return some []
  let mut seen := (∅ : Std.HashSet S).insert start
  let mut queue : Array (S × List S) := #[(start,[])]
  for i in [:m.states.length] do
    let some (s,rev) := queue[i]? | break
    for t in m.next s do
      if seen.contains t then continue
      if target t then return some (t::rev).reverse
      seen := seen.insert t
      queue := queue.push (t,t::rev)
  return none

/-- Find a shortest path in edge count. The starting state is implicit. -/
def shortest (start : S) (target : S → Bool) :=
  (m.search start target).filter fun steps => (m.follow start steps).any target

theorem shortest_sound {start : S} {target : S → Bool} {steps : List S}
    (h : m.shortest start target = some steps) :
    ∃ t, m.follow start steps = some t ∧ PathTo m.next start t ∧ target t := by
  unfold shortest at h
  cases e : m.search start target with
  | none => simp [e] at h
  | some xs =>
    cases f : m.follow start xs with
    | none => simp [e,Option.filter,f] at h
    | some t =>
      simp [e,Option.filter,f] at h
      obtain ⟨ok,rfl⟩ := h
      exact ⟨t,f,m.follow_sound f,ok⟩

private def findTrap (start : S) (goal : S → Bool) : Option (Softlock S) := do
  guard (m.states.contains start)
  let region ← m.satisfying (.neg (.ef (.atom goal)))
  let path ← m.shortest start (Std.HashSet.ofList region).contains
  return ⟨path,region⟩

/-- Shortest path into a closed goal-free region, when one is reachable. -/
def softlock (start : S) (goal : S → Bool) :=
  (m.findTrap start goal).filter (m.trapped start goal)

theorem softlock_sound {start : S} {goal : S → Bool} {w : Softlock S}
    (h : m.softlock start goal = some w) :
    ∃ t, PathTo m.next start t ∧ ∀ u, PathTo m.next t u → goal u = false := by
  apply m.trapped_sound (w := w)
  unfold softlock at h
  cases e : m.findTrap start goal with
  | none => simp [e] at h
  | some candidate =>
    simp [e,Option.filter] at h
    exact h.2 ▸ h.1

/-- Follow the first successor that can avoid the goal forever. A dead end repeats. -/
private def findLoop (start : S) (goal : S → Bool) : Option (Lasso S) := do
  let safe := Std.HashSet.ofList (← m.satisfying (.eg (.neg (.atom goal))))
  guard (safe.contains start)
  let mut seen : Std.HashMap S Nat := ∅
  let mut path := #[]
  let mut s := start
  for _ in [:m.states.length+1] do
    if let some i := seen.get? s then
      return ⟨(path.extract 0 i).toList,s,(path.extract (i+1) path.size).toList⟩
    seen := seen.insert s path.size
    path := path.push s
    s ← (m.successors s).find? safe.contains
  none

def avoiding (start : S) (goal : S → Bool) :=
  (m.findLoop start goal).filter fun l =>
    l.read 0 == start && l.followsIndexed m && (l.stem ++ l.loop).all fun s => !goal s

theorem avoiding_sound {start : S} {goal : S → Bool} {l : Lasso S}
    (h : m.avoiding start goal = some l) :
    l.read 0 = start ∧ l.follows m ∧ ∀ s ∈ l.stem ++ l.loop, goal s = false := by
  unfold avoiding at h
  cases e : m.findLoop start goal with
  | none => simp [e] at h
  | some candidate =>
    simp [e,Option.filter,and_assoc,Lasso.followsIndexed_eq] at h
    obtain ⟨hs,hf,ha,hb,rfl⟩ := h
    exact ⟨hs,hf,fun s hmem => (List.mem_append.mp hmem).elim (ha s) (hb s)⟩

end Model
end Gamelib

namespace Gamelib

theorem Lasso.read_mem {S : Type} (l : Lasso S) (i : Nat) :
    l.read i ∈ l.stem ++ l.loop := by
  unfold read
  split
  · rename_i h
    apply List.mem_append_left
    simp [List.getElem?_eq_getElem h]
  · have h := Nat.mod_lt (i-l.stem.length) (show 0 < l.loop.length by simp [loop])
    apply List.mem_append_right
    simp [List.getElem?_eq_getElem h]

theorem Model.avoiding_never {S : Type} [DecidableEq S] [Hashable S]
    {m : Model S} {start : S} {goal : S → Bool} {l : Lasso S}
    (h : m.avoiding start goal = some l) (i : Nat) : goal (l.read i) = false :=
  (m.avoiding_sound h).2.2 _ (l.read_mem i)

end Gamelib
