import Gamelib.Verification.Model.Shortest
import Gamelib.Verification.Model.CTL
import Std.Data.HashSet

namespace Gamelib

/-- The path lists the visited states after the starting state, including the trapped endpoint.
The closed region can include other states with no route to a goal. -/
structure Softlock (S : Type) where
  path : List S
  region : List S
  deriving DecidableEq, Repr

namespace Model
variable {S : Type} [DecidableEq S] (m : Model S)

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

private def findTrap (start : S) (goal : S → Bool) : Option (Softlock S) := do
  guard (m.states.contains start)
  let region ← m.trapRegion? goal
  let path ← m.shortest start (Std.HashSet.ofList region).contains
  return ⟨path,region⟩

/-- Shortest path into a closed goal-free region, when one is reachable. -/
def softlock (start : S) (goal : S → Bool) :=
  (m.findTrap start goal).filter (m.trapped start goal)

private theorem trap_path {start : S} {goal : S → Bool} {region steps : List S}
    (hit : m.trapRegion? goal = some region)
    (route : m.shortest start (Std.HashSet.ofList region).contains = some steps) :
    m.trapped start goal ⟨steps,region⟩ := by
  have ok := (m.trapRegion_isSome goal).mp (by simp [hit])
  obtain ⟨t,h,_,inside⟩ := m.shortest_sound route
  simp [trapped,h,Std.HashSet.contains_ofList] at inside ⊢
  refine ⟨inside,?_⟩
  intro s hs
  obtain ⟨live,miss⟩ := (m.mem_trapRegion hit s).mp hs
  refine ⟨miss s (.here s),fun u e => (m.mem_trapRegion hit u).mpr ?_⟩
  exact ⟨(m.valid_iff.mp ok).2 s live u e,fun v p => miss v (.step e p)⟩

/-- The witness includes the complete trap region and the exact route selected by BFS. -/
theorem softlock_iff {start : S} {goal : S → Bool} {w : Softlock S} :
    m.softlock start goal = some w ↔ start ∈ m.states ∧
      m.trapRegion? goal = some w.region ∧
      m.shortest start (Std.HashSet.ofList w.region).contains = some w.path := by
  by_cases hs : start ∈ m.states
  · cases hit : m.trapRegion? goal with
    | none => simp [softlock,findTrap,guard,hs,hit]
    | some region =>
      cases path : m.shortest start (Std.HashSet.ofList region).contains with
      | none =>
        simp [softlock,findTrap,guard,hs,hit,path]
        grind
      | some steps =>
        cases w
        simp [softlock,findTrap,guard,hs,hit,path,Option.filter,m.trap_path hit path]
        grind
  · simp [softlock,findTrap,guard,hs,failure]

theorem softlock_follow {start : S} {goal : S → Bool} {w : Softlock S}
    (h : m.softlock start goal = some w) :
    ∃ t, m.follow start w.path = some t ∧ ∀ u, PathTo m.next t u → goal u = false := by
  obtain ⟨_,region,path⟩ := m.softlock_iff.mp h
  obtain ⟨t,route,_,inside⟩ := m.shortest_sound path
  simp [Std.HashSet.contains_ofList] at inside
  exact ⟨t,route,((m.mem_trapRegion region t).mp inside).2⟩

theorem softlock_sound {start : S} {goal : S → Bool} {w : Softlock S}
    (h : m.softlock start goal = some w) :
    ∃ t, PathTo m.next start t ∧ ∀ u, PathTo m.next t u → goal u = false := by
  obtain ⟨t,route,miss⟩ := m.softlock_follow h
  exact ⟨t,m.follow_sound route,miss⟩

/-- No route to any state without a path to the goal uses fewer edges. -/
theorem softlock_minimal {start t : S} {goal : S → Bool} {w : Softlock S} {xs : List S}
    (h : m.softlock start goal = some w) (route : m.follow start xs = some t)
    (miss : ∀ u, PathTo m.next t u → goal u = false) : w.path.length ≤ xs.length := by
  obtain ⟨hs,hit,path⟩ := m.softlock_iff.mp h
  have ok := (m.trapRegion_isSome goal).mp (by simp [hit])
  have mem := (m.mem_trapRegion hit t).mpr
    ⟨(m.follow_sound route).stays (· ∈ m.states) hs (m.valid_iff.mp ok).2,miss⟩
  exact m.shortest_minimal path route (by simp [Std.HashSet.contains_ofList,mem])

theorem softlock_none_iff {start : S} (ok : m.valid) (hs : start ∈ m.states)
    (goal : S → Bool) : m.softlock start goal = none ↔ m.playable start goal := by
  rw [m.playable_iff]
  constructor
  · intro absent
    refine ⟨ok,hs,fun s path => ?_⟩
    apply Classical.byContradiction
    intro fail
    obtain ⟨region,hit⟩ := Option.isSome_iff_exists.mp ((m.trapRegion_isSome goal).mpr ok)
    have mem : s ∈ region := (m.mem_trapRegion hit s).mpr
      ⟨path.stays (· ∈ m.states) hs (m.valid_iff.mp ok).2,by simpa using fail⟩
    cases route : m.shortest start (Std.HashSet.ofList region).contains with
    | none =>
      have miss := (m.shortest_none_iff ok hs _).mp route s path
      simp [Std.HashSet.contains_ofList,mem] at miss
    | some steps =>
      have checked := m.trap_path hit route
      simp [softlock,findTrap,guard,hs,hit,route,Option.filter,checked] at absent
  · rintro ⟨_,_,safe⟩
    cases h : m.softlock start goal with
    | none => rfl
    | some w =>
      obtain ⟨s,path,miss⟩ := m.softlock_sound h
      obtain ⟨t,p,done⟩ := safe s path
      simp [miss t p] at done

theorem softlock_isSome_iff (start : S) (goal : S → Bool) :
    (m.softlock start goal).isSome ↔ m.playable? start goal = some false := by
  constructor
  · intro found
    obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨hs,hit,_⟩ := m.softlock_iff.mp h
    exact (m.playable?_eq_false_iff start goal).mpr
      ⟨(m.trapRegion_isSome goal).mp (by simp [hit]),hs,m.softlock_sound h⟩
  · intro fail
    obtain ⟨ok,hs,_⟩ := (m.playable?_eq_false_iff start goal).mp fail
    cases h : m.softlock start goal with
    | some => rfl
    | none =>
      have pass := (m.softlock_none_iff ok hs goal).mp h
      change (m.playable? start goal == some true) = true at pass
      simp [fail] at pass

end Model
end Gamelib
