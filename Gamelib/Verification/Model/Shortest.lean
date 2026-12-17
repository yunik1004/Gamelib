import Gamelib.Verification.Model.Basic
import Gamelib.Space.Network
import Gamelib.Space.Route

/-! Replay model paths and find shortest witnesses on closed finite state spaces. -/

namespace Gamelib.Model
variable {S : Type} [DecidableEq S] (m : Model S)

def follow (start : S) : List S → Option S
  | [] => some start
  | t::rest => if t ∈ m.next start then follow t rest else none

private theorem follow_eq (start : S) (steps : List S) :
    m.follow start steps = (Network.mk m.next).follow start steps := by
  induction steps generalizing start with
  | nil => rfl
  | cons t rest ih => simp only [follow, Network.follow, ih]

theorem follow_sound {s t : S} {steps : List S} (h : m.follow s steps = some t) :
    PathTo m.next s t := by
  rw [follow_eq] at h
  exact ((Network.mk m.next).follow_walk h).pathTo

theorem follow_append_singleton (s : S) (xs : List S) (y : S) :
    m.follow s (xs ++ [y]) = some y ↔ ∃ t, m.follow s xs = some t ∧ y ∈ m.next t := by
  simp only [follow_eq, Network.follow_append_singleton]

variable [Hashable S]

/-- Minimize edge count, breaking ties by successor order. The start is implicit.
Invalid models, unknown starts and unreachable targets all return none. -/
def shortest (start : S) (target : S → Bool) :=
  if m.indexedValid && m.states.contains start then
    (Network.mk m.next).route start target m.states.length
  else none

private theorem shortest_route {start : S} {target : S → Bool} {steps : List S}
    (h : m.shortest start target = some steps) :
    (Network.mk m.next).route start target m.states.length = some steps := by
  unfold shortest at h
  split at h
  · exact h
  · contradiction

theorem shortest_sound {start : S} {target : S → Bool} {steps : List S}
    (h : m.shortest start target = some steps) :
    ∃ t, m.follow start steps = some t ∧ PathTo m.next start t ∧ target t := by
  obtain ⟨t,route,done⟩ := (Network.mk m.next).route_sound (m.shortest_route h)
  rw [← follow_eq] at route
  exact ⟨t,route,m.follow_sound route,done⟩

theorem shortest_minimal {start t : S} {target : S → Bool} {steps xs : List S}
    (h : m.shortest start target = some steps)
    (route : m.follow start xs = some t) (done : target t) : steps.length ≤ xs.length := by
  rw [follow_eq] at route
  exact (Network.mk m.next).route_minimal (m.shortest_route h)
    ((Network.mk m.next).follow_walk route) done

theorem shortest_none_iff {start : S} (ok : m.valid) (hs : start ∈ m.states)
    (target : S → Bool) :
    m.shortest start target = none ↔ ∀ t, PathTo m.next start t → target t = false := by
  simp only [shortest,indexedValid_eq,ok,List.contains_iff_mem.mpr hs,↓reduceIte,Bool.and_self,
    Network.route_none_iff]
  constructor
  · intro no t path
    let g := Network.mk m.next
    have miss : t ∉ g.unreachable start [t] m.states.length :=
      fun h => ((g.mem_unreachable m.states (m.valid_iff.mp ok).2 start hs [t] t).mp h).2 path
    rw [g.unreachable_eq_filter] at miss
    cases found : g.distance start t m.states.length with
    | none => simp [found] at miss
    | some d =>
      obtain ⟨bound,walk,_⟩ := (g.distance_eq_some_iff _ _ _ _).mp found
      exact no t d walk bound
  · exact fun no t _ walk _ => no t walk.pathTo

end Gamelib.Model
