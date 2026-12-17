import Gamelib.Space.Transitions
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Flow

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

/-- Report the shortest input sequence into a trap, its endpoint and all states
still reachable there. The endpoint comes first. Ties follow table order. -/
def diagnoseStranded [Hashable S] (start : S) (goals : List S) (limit : Nat) :
    RouteReport S A (List S) :=
  match edges.findStranded start goals limit with
  | .found path =>
    match edges.follow start path with
    | some s => .found path s (edges.reachableStates s)
    | none => .invalidCertificate
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

variable [Hashable S]

/-- Attaching the reachable states preserves the selected path and all search outcomes. -/
theorem diagnoseStranded_route (start : S) (goals : List S) (limit : Nat) :
    (edges.diagnoseStranded start goals limit).route = edges.findStranded start goals limit := by
  unfold diagnoseStranded
  cases h : edges.findStranded start goals limit with
  | found path =>
    obtain ⟨⟨s,run,_⟩,_,_⟩ := edges.findStranded_sound h
    simp only [run,RouteReport.route]
  | _ => rfl

theorem diagnoseStranded_sound (start : S) (goals : List S) (limit : Nat) :
    RouteResult.Spec (edges.Strands start goals) limit
      (edges.diagnoseStranded start goals limit).route := by
  rw [diagnoseStranded_route]
  exact edges.findStranded_sound rfl

/-- The reported states are distinct, include every possible continuation
endpoint and contain no goal. The search limit only bounds the entry path. -/
theorem diagnoseStranded_found {start : S} {goals : List S} {limit : Nat}
    {path : List A} {s : S} {region : List S}
    (found : edges.diagnoseStranded start goals limit = .found path s region) :
    edges.follow start path = some s ∧ region.Nodup ∧
    (∀ t, t ∈ region ↔ ∃ more, edges.follow s more = some t) ∧
    ∀ t ∈ region, t ∉ goals := by
  unfold diagnoseStranded at found
  cases h : edges.findStranded start goals limit <;> rw [h] at found <;> try contradiction
  obtain ⟨⟨x,run,blocked⟩,_,_⟩ := edges.findStranded_sound h
  simp only [run] at found
  cases found
  refine ⟨run, edges.reachableStates_nodup s, edges.mem_reachableStates s, ?_⟩
  intro t mem goal
  obtain ⟨more,hit⟩ := (edges.mem_reachableStates s t).mp mem
  exact blocked ⟨more,t,goal,hit⟩

/-- Every state in the reported region is stranded in the full audit.
Other traps may be reachable by a different entry path. -/
theorem diagnoseStranded_subset {start : S} {goals : List S} {limit : Nat}
    {path : List A} {s : S} {region : List S}
    (found : edges.diagnoseStranded start goals limit = .found path s region)
    (states : List S) : region ⊆ (edges.audit states start goals).stranded := by
  obtain ⟨run,_,all,blocked⟩ := edges.diagnoseStranded_found found
  intro t mem
  obtain ⟨more,arrive⟩ := (all t).mp mem
  rw [mem_stranded]
  constructor
  · exact (edges.path_iff_follow ..).mpr ⟨path ++ more, by simp [follow_append,run,arrive]⟩
  · rintro ⟨goal,exit,route⟩
    obtain ⟨rest,finish⟩ := (edges.path_iff_follow ..).mp route
    exact blocked goal ((all goal).mpr ⟨more ++ rest,by simp [follow_append,arrive,finish]⟩) exit

end Gamelib.Transitions
