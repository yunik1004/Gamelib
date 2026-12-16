import Gamelib.Verification.Flow
import Gamelib.Verification.Reachability

/-!
# Shortest inputs through a transition table

Search the actions listed at each state in table order. The transition table resolves
duplicate actions by the first matching row, just as it does during replay.
-/

namespace Gamelib.Transitions

variable {S A : Type} [DecidableEq S] [DecidableEq A] (edges : Transitions S A)

/-- Run a transition table from a chosen state without emitting signals. -/
def system (start : S) : System S A Unit :=
  ⟨start, fun s a => (edges.step s a).map fun t => ⟨t,[]⟩⟩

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

theorem endpoint_eq_follow (start s : S) (xs : List A) :
    (edges.system start).endpoint s xs = edges.follow s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    cases h : edges.step s a <;> simp [System.endpoint,system,follow,h] at ih ⊢
    exact ih _

private theorem permitted (start s t : S) (xs : List A) (h : edges.follow s xs = some t) :
    (edges.system start).Permitted edges.actionsAt s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons a rest ih =>
    cases ha : edges.step s a with
    | none => simp [follow,ha] at h
    | some u =>
      refine ⟨(edges.mem_actionsAt s a).mpr ⟨u,ha⟩,?_⟩
      intro c hc
      simp [system,ha] at hc
      subst c
      exact ih u (by simpa [follow,ha] using h)

/-- Search for a shortest accepted trace satisfying the endpoint test within the inclusive limit. -/
def findRoute [Hashable S] (start : S) (limit : Nat) (goal : S → Bool) : RouteResult A :=
  (edges.system start).findRouteBy edges.actionsAt limit goal

theorem findRoute_sound [Hashable S] {start : S} {limit : Nat} {goal : S → Bool}
    {result : RouteResult A} (h : edges.findRoute start limit goal = result) :
    RouteResult.Spec (fun xs => ∃ t, edges.follow start xs = some t ∧ goal t = true)
      limit result := by
  apply RouteResult.Spec.transfer ((edges.system start).findRouteBy_sound
    (actions := edges.actionsAt) (goal := goal) (limit := limit) h)
  intro xs
  have link := edges.endpoint_eq_follow start start xs
  rw [System.endpoint_eq] at link
  constructor
  · rintro ⟨_,out,run,yes⟩
    refine ⟨out.state,?_,yes⟩
    change (edges.system start).runFrom start xs = some out at run
    rw [← link,run]
    rfl
  · rintro ⟨t,run,yes⟩
    refine ⟨edges.permitted start start t xs run,?_⟩
    rw [← link] at run
    obtain ⟨out,ho,eq⟩ := Option.map_eq_some_iff.mp run
    exact ⟨out,ho,eq.symm ▸ yes⟩

/-- An accepted trace whose endpoint has no continuation to any goal. -/
def Strands (start : S) (goals : List S) (xs : List A) : Prop :=
  ∃ s, edges.follow start xs = some s ∧
    ¬ ∃ ys t, t ∈ goals ∧ edges.follow s ys = some t

theorem strands_iff (start : S) (goals : List S) (xs : List A) :
    edges.Strands start goals xs ↔
      ∃ s, edges.follow start xs = some s ∧ s ∈ (edges.audit [] start goals).stranded := by
  simp only [Strands,mem_stranded,path_iff_follow]
  grind

/-- Find a shortest trace into any stranded state. The limit bounds only the trace to
the trap. Escape analysis covers all finite continuations, including the empty one. -/
def findStranded [Hashable S] (start : S) (goals : List S) (limit : Nat) : RouteResult A :=
  let traps := (edges.audit [] start goals).stranded
  if traps.isEmpty then .unreachable else edges.findRoute start limit traps.contains

theorem findStranded_sound [Hashable S] {start : S} {goals : List S} {limit : Nat}
    {result : RouteResult A} (h : edges.findStranded start goals limit = result) :
    RouteResult.Spec (edges.Strands start goals) limit result := by
  unfold findStranded at h
  dsimp only at h
  split at h
  · rename_i safe
    subst result
    intro xs
    simp [strands_iff,List.isEmpty_iff.mp safe]
  · apply RouteResult.Spec.transfer (edges.findRoute_sound h)
    intro xs
    simp [strands_iff]

end Gamelib.Transitions
