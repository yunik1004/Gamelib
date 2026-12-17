import Gamelib.Verification.Model.Formula
import Gamelib.Verification.Model.Basic
import Gamelib.Verification.Model.Predecessors
import Std.Data.HashMap
import Std.Data.HashSet

namespace Gamelib

namespace Model
variable {S : Type} (m : Model S) [DecidableEq S] [Hashable S]

/-- Universal predecessors enter the queue when all their successors qualify. -/
private def untilAll (stay goal : List S) : List S := Id.run do
  let mut parents : Std.HashMap S (List S) := ∅
  let mut needed : Std.HashMap S Nat := ∅
  let mut queue := goal.toArray
  for s in goal do needed := needed.insert s 0
  for s in stay do
    if needed.contains s then continue
    let edges := m.successors s
    needed := needed.insert s edges.length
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
  | .eu p q => backward m.next (eval p) (eval q)
  | .au p q => m.untilAll (eval p) (eval q)

def satisfying (formula : CTL S) : Option (List S) :=
  if m.indexedValid then some (m.eval formula) else none

def holds (s : S) (formula : CTL S) : Option Bool := do
  guard (m.states.contains s)
  return (← m.satisfying formula).contains s

/-- Every reachable state has a path to the goal. Invalid models and unknown starts fail. -/
def playable {S : Type} [DecidableEq S] [Hashable S] (m : Model S) (start : S) (goal : S → Bool) :=
  m.holds start (.ag (.ef (.atom goal))) == some true

/-- Distinguish an invalid graph or unknown start from a valid graph with a softlock. -/
def playable? (start : S) (goal : S → Bool) :=
  m.holds start (.ag (.ef (.atom goal)))

theorem playable?_eq_none_iff (start : S) (goal : S → Bool) :
    m.playable? start goal = none ↔ ¬m.valid ∨ start ∉ m.states := by
  by_cases h : m.valid <;> by_cases hs : start ∈ m.states <;>
    simp [playable?,holds,satisfying,indexedValid_eq,guard,h,hs]

private theorem mem_ef (ok : m.valid) (p : CTL S) (sub : m.eval p ⊆ m.states)
    (s : S) (hs : s ∈ m.states) :
    s ∈ m.eval (.ef p) ↔ ∃ t ∈ m.eval p, PathTo m.next s t := by
  simp only [CTL.ef,eval]
  rw [List.filter_eq_self.mpr (by simp)]
  exact mem_backward m.next m.states _ (m.valid_iff.mp ok).2 sub s hs

private theorem mem_goal (ok : m.valid) (goal : S → Bool) (s : S) (hs : s ∈ m.states) :
    s ∈ m.eval (.ef (.atom goal)) ↔ ∃ t, PathTo m.next s t ∧ goal t := by
  rw [m.mem_ef ok _ (by simp only [eval]; exact List.filter_sublist.subset) _ hs]
  simp only [eval,List.mem_filter]
  constructor
  · rintro ⟨t,⟨_,done⟩,path⟩
    exact ⟨t,path,done⟩
  · rintro ⟨t,path,done⟩
    exact ⟨t,⟨path.stays (· ∈ m.states) hs (m.valid_iff.mp ok).2,done⟩,path⟩

/-- All listed states with no path to a goal, in model order. Invalid models return none. -/
def trapRegion? (goal : S → Bool) := m.satisfying (.neg (.ef (.atom goal)))

theorem trapRegion_isSome (goal : S → Bool) : (m.trapRegion? goal).isSome ↔ m.valid := by
  simp [trapRegion?,satisfying,indexedValid_eq]

theorem mem_trapRegion {goal : S → Bool} {region : List S}
    (hit : m.trapRegion? goal = some region) (s : S) :
    s ∈ region ↔ s ∈ m.states ∧ ∀ t, PathTo m.next s t → goal t = false := by
  have ok := (m.trapRegion_isSome goal).mp (by simp [hit])
  simp [trapRegion?,satisfying,indexedValid_eq,ok] at hit
  subst region
  rw [eval]
  by_cases hs : s ∈ m.states
  · simp [hs,Std.HashSet.contains_ofList,m.mem_goal ok goal s hs]
  · simp [hs]

theorem holds_ef_iff (start : S) (goal : S → Bool) :
    m.holds start (.ef (.atom goal)) = some true ↔
      m.valid ∧ start ∈ m.states ∧ ∃ t, PathTo m.next start t ∧ goal t := by
  by_cases h : m.valid <;> by_cases hs : start ∈ m.states <;>
    simp [holds,satisfying,indexedValid_eq,guard,h,hs] <;> try exact fun h => nomatch h
  exact m.mem_goal h goal start hs

/-- A valid start passes exactly when every reachable state still has a route to a goal. -/
theorem playable_iff (start : S) (goal : S → Bool) :
    m.playable start goal ↔ m.valid ∧ start ∈ m.states ∧
      ∀ s, PathTo m.next start s → ∃ t, PathTo m.next s t ∧ goal t := by
  by_cases h : m.valid <;> by_cases hs : start ∈ m.states <;>
    simp [playable,holds,satisfying,indexedValid_eq,guard,h,hs] <;> try exact fun h => nomatch h
  let bad := CTL.neg (CTL.ef (.atom goal))
  have sub : m.eval bad ⊆ m.states := by
    simp only [bad,eval]
    exact List.filter_sublist.subset
  have miss (s : S) : s ∈ m.eval bad ↔ s ∈ m.states ∧ s ∉ m.eval (.ef (.atom goal)) := by
    simp [bad,eval,Std.HashSet.contains_ofList]
  change start ∈ m.eval (.neg (.ef bad)) ↔ _
  rw [eval]
  simp [hs,Std.HashSet.contains_ofList,m.mem_ef h bad sub start hs]
  constructor
  · intro safe s path
    have mem := path.stays (· ∈ m.states) hs (m.valid_iff.mp h).2
    apply (m.mem_goal h goal s mem).mp
    exact Classical.byContradiction fun no => safe s ((miss s).mpr ⟨mem,no⟩) path
  · intro routes s blocked path
    obtain ⟨mem,no⟩ := (miss s).mp blocked
    exact no ((m.mem_goal h goal s mem).mpr (routes s path))

theorem playable?_eq_false_iff (start : S) (goal : S → Bool) :
    m.playable? start goal = some false ↔ m.valid ∧ start ∈ m.states ∧
      ∃ s, PathTo m.next start s ∧ ∀ t, PathTo m.next s t → goal t = false := by
  have pass := m.playable_iff start goal
  change (m.playable? start goal == some true) = true ↔ _ at pass
  have bad := m.playable?_eq_none_iff start goal
  have opt (v : Option Bool) : v = some false ↔ ¬v = none ∧ ¬v = some true := by
    cases v with
    | none => simp
    | some b => cases b <;> simp
  rw [beq_iff_eq] at pass
  rw [opt,bad,pass]
  by_cases valid : m.valid <;> by_cases hs : start ∈ m.states <;>
    simp [valid,hs]

theorem atom_iff (s : S) (p : S → Bool) :
    m.holds s (.atom p) = some true ↔ m.valid ∧ s ∈ m.states ∧ p s := by
  by_cases h : m.valid <;> by_cases hs : s ∈ m.states <;>
    simp [holds,satisfying,indexedValid_eq,eval,guard,h,hs] <;> decide

end Model
end Gamelib
