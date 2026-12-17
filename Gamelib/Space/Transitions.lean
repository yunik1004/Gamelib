/-! Read a transition table in declaration order. -/

namespace Gamelib

structure Edge (State Action : Type) where
  source : State
  action : Action
  target : State

abbrev Transitions (S A : Type) := List (Edge S A)
namespace Transitions
variable {S A : Type} [DecidableEq S] (edges : Transitions S A)

/-- Take the first row matching the state and action. -/
def step [DecidableEq A] (s : S) (a : A) : Option S :=
  (edges.find? fun e => e.source == s && e.action == a).map Edge.target

/-- Each state and action pair may appear at most once, even with the same target. -/
def deterministic [DecidableEq A] : Bool :=
  (edges.map (fun e => (e.source,e.action))).Nodup

theorem step_append [DecidableEq A] (more : Transitions S A) (s : S) (a : A) :
    (edges ++ more : Transitions S A).step s a =
      (edges.step s a).or (more.step s a) := by
  simp only [step, List.find?_append]
  cases edges.find? (fun e => e.source == s && e.action == a) <;> rfl

theorem step_eq_none_iff [DecidableEq A] (s : S) (a : A) :
    edges.step s a = none ↔ ∀ e ∈ edges, e.source = s → e.action ≠ a := by
  simp [step,List.find?_eq_none]

/-- Each listed pair consumes its action without changing state. -/
def selfLoops (pairs : List (S × A)) : Transitions S A :=
  pairs.map fun (s,a) => ⟨s,a,s⟩

theorem step_selfLoops [DecidableEq A] (pairs : List (S × A)) (s : S) (a : A) :
    (selfLoops pairs).step s a = if (s,a) ∈ pairs then some s else none := by
  induction pairs with
  | nil => simp [selfLoops,step]
  | cons head rest ih =>
    obtain ⟨x,y⟩ := head
    change (([⟨x,y,x⟩] ++ selfLoops rest) : Transitions S A).step s a = _
    rw [step_append, ih]
    by_cases hx : x = s <;> by_cases hy : y = a <;>
      simp [step,hx,hy] <;> grind

/-- Keep rows between live states only when the first matching row also
lands in the live set. A blocked binding never reveals a later binding. -/
def restrictTo [DecidableEq A] (live : List S) : Transitions S A :=
  edges.filter fun e => live.contains e.source && live.contains e.target &&
    (edges.step e.source e.action).any live.contains

private theorem find_kept {α : Type} {xs : List α} {p q : α → Bool} {x : α}
    (hit : xs.find? p = some x) (keep : q x) : (xs.filter q).find? p = some x := by
  obtain ⟨ok,before,after,rfl,miss⟩ := List.find?_eq_some_iff_append.mp hit
  have no : (before.filter q).find? p = none := by
    apply List.find?_eq_none.mpr
    intro y hy
    simpa using miss y (List.mem_filter.mp hy).1
  simp [List.find?_append,no,keep,ok]

theorem step_restrictTo [DecidableEq A] (live : List S) (s : S) (a : A) :
    (edges.restrictTo live).step s a =
      if s ∈ live then (edges.step s a).filter live.contains else none := by
  by_cases allowed : s ∈ live ∧ (edges.step s a).any live.contains
  · unfold step at allowed ⊢
    cases hit : edges.find? (fun e => e.source == s && e.action == a) with
    | none => simp [hit] at allowed
    | some e =>
      have matchKey := List.find?_some hit
      simp at matchKey
      simp [hit] at allowed
      unfold restrictTo
      rw [find_kept hit (by simp [matchKey,step,hit,allowed])]
      simp [Option.filter,allowed]
  · have no : (edges.restrictTo live).step s a = none := by
      apply (step_eq_none_iff ..).mpr
      intro e he hs ha
      have h := (List.mem_filter.mp he).2
      simp only [hs,ha,Bool.and_eq_true,List.contains_iff_mem] at h
      exact allowed ⟨h.1.1,h.2⟩
    rw [no]
    split
    · rename_i hs
      cases h : edges.step s a <;> simp [Option.filter,h,hs] at allowed ⊢
      simp [allowed]
    · rfl

/-- Limit a table to the actions available on a device. -/
def onlyActions [DecidableEq A] (keys : List A) : Transitions S A :=
  edges.filter fun e => keys.contains e.action

theorem step_onlyActions [DecidableEq A] (keys : List A) (s : S) (a : A) :
    (edges.onlyActions keys).step s a = if a ∈ keys then edges.step s a else none := by
  split
  · rename_i ha
    unfold step onlyActions
    cases hit : edges.find? (fun e => e.source == s && e.action == a) with
    | some e =>
      have ok := List.find?_some hit
      simp at ok
      rw [find_kept hit (by simp [ok,ha])]
    | none =>
      rw [List.find?_eq_none.mpr (fun e h => List.find?_eq_none.mp hit e (List.mem_filter.mp h).1)]
  · rename_i ha
    apply (step_eq_none_iff ..).mpr
    intro e h _ eq
    exact ha (eq ▸ List.contains_iff_mem.mp (List.mem_filter.mp h).2)

end Transitions

namespace Transitions
variable {S A : Type} [DecidableEq S] [DecidableEq A] (edges : Transitions S A)

/-- Distinct actions in first occurrence order at this state. -/
def actionsAt (s : S) : List A :=
  ((edges.filter (·.source == s)).map Edge.action).eraseDups

theorem mem_actionsAt (s : S) (a : A) :
    a ∈ edges.actionsAt s ↔ ∃ t, edges.step s a = some t := by
  simp only [actionsAt,List.mem_eraseDups,List.mem_map,List.mem_filter,beq_iff_eq,step]
  cases h : edges.find? (fun e => e.source == s && e.action == a) with
  | none =>
    have no := List.find?_eq_none.mp h
    simp only [Option.map_none,reduceCtorEq,exists_false,iff_false]
    rintro ⟨e,⟨he,hs⟩,ha⟩
    simpa [hs,ha] using no e he
  | some e =>
    have hit := List.find?_some h
    simp at hit
    exact iff_of_true ⟨e,⟨List.mem_of_find?_eq_some h,hit.1⟩,hit.2⟩ ⟨e.target,rfl⟩

/-- Replay actions in order. The first matching row wins. An unhandled action rejects the trace. -/
def follow (s : S) (actions : List A) : Option S :=
  actions.foldlM edges.step s

/-- A quick necessary condition for reaching a goal. A listed target may
still be unreachable or hidden behind an earlier binding. -/
def hasGoalCandidate (start : S) (goals : List S) : Bool :=
  goals.contains start || edges.any (fun e => goals.contains e.target)

/-- Even a path using only a subset of the rows must end at its start
or at the target of a listed row. Row order need not agree. -/
theorem hasGoalCandidate_of_follow {used : Transitions S A} (sub : used ⊆ edges)
    {start dest : S} {xs : List A} {goals : List S}
    (hit : used.follow start xs = some dest) (goal : dest ∈ goals) :
    edges.hasGoalCandidate start goals := by
  simp only [hasGoalCandidate, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true]
  induction xs generalizing start with
  | nil =>
    change some start = some dest at hit
    exact .inl ((Option.some.inj hit).symm ▸ goal)
  | cons a rest ih =>
    cases h : used.step start a with
    | none => simp [follow,h] at hit
    | some next =>
      rcases ih (start := next) (by simpa [follow,h] using hit) with mem | ok
      · obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp h
        exact .inr ⟨e,sub (List.mem_of_find?_eq_some found),mem⟩
      · exact .inr ok

theorem follow_append (s : S) (xs ys : List A) :
    edges.follow s (xs ++ ys) = (edges.follow s xs).bind (fun t => edges.follow t ys) :=
  List.foldlM_append

/-- Device restrictions apply to each action, including repeated presses. -/
theorem follow_onlyActions (keys : List A) (s : S) (xs : List A) (t : S) :
    (edges.onlyActions keys).follow s xs = some t ↔
      (∀ a ∈ xs, a ∈ keys) ∧ edges.follow s xs = some t := by
  induction xs generalizing s with
  | nil => simp [follow]
  | cons a rest ih =>
    simp only [follow,List.foldlM_cons,step_onlyActions,List.forall_mem_cons] at ih ⊢
    by_cases h : a ∈ keys
    · cases e : edges.step s a <;> simp [h,ih]
    · simp [h]

end Transitions
end Gamelib
