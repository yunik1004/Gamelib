import Gamelib.Core.Foundation.Lists
import Gamelib.Simulation.Dynamics.Audit

namespace Gamelib

/-- Observe predicates at action boundaries. The key identifies the reward
across exits, re-entry and saved games. -/
structure Milestone (S K : Type) where
  keys : List K
  active : S → K → Bool

namespace Milestone

inductive Event (E K : Type) where
  | source (signal : E)
  | first (key : K)
  | again (key : K)
  | lost (key : K)
  deriving Repr, DecidableEq, Hashable

variable {S K A E : Type}

def Event.reward : Event E K → Option K
  | .first k => some k
  | _ => none

def Event.original : Event E K → Option E
  | .source e => some e
  | _ => none

variable [DecidableEq K] (plan : Milestone S K)

def activeKeys (s : S) : List K := plan.keys.eraseDups.filter (plan.active s)

/-- Evaluate every key once in declaration order, after the entire action. -/
def changes (before after : S) (earned : List K) : List (Event E K) :=
  plan.keys.eraseDups.filterMap fun k =>
    match plan.active before k, plan.active after k with
    | false,true => some (if k ∈ earned then .again k else .first k)
    | true,false => some (.lost k)
    | _,_ => none

def record (earned : List K) (events : List (Event E K)) : List K :=
  match events.filterMap Event.reward with
  | [] => earned
  | ks => earned ++ ks

def wrap (s : S × List K) (c : Change S E) : Change (S × List K) (Event E K) :=
  let events := plan.changes s.1 c.state s.2
  ⟨(c.state,record s.2 events),c.signals.map Event.source ++ events⟩

/-- No synthetic event fires on startup. Supply previously earned keys
to suppress first rewards after restoring a save. -/
def system (game : System S A E) (earned : List K := []) :
    System (S × List K) A (Event E K) :=
  ⟨(game.initial,earned.eraseDups),fun s a => (game.step s.1 a).map (plan.wrap s)⟩

theorem first_iff (before after : S) (earned : List K) (k : K) :
    Event.first (E := E) k ∈ plan.changes before after earned ↔
      k ∈ plan.keys ∧ plan.active before k = false ∧ plan.active after k = true ∧ k ∉ earned := by
  simp only [changes,List.mem_filterMap,List.mem_eraseDups]
  grind

theorem again_iff (before after : S) (earned : List K) (k : K) :
    Event.again (E := E) k ∈ plan.changes before after earned ↔
      k ∈ plan.keys ∧ plan.active before k = false ∧ plan.active after k = true ∧ k ∈ earned := by
  simp only [changes,List.mem_filterMap,List.mem_eraseDups]
  grind

theorem lost_iff (before after : S) (earned : List K) (k : K) :
    Event.lost (E := E) k ∈ plan.changes before after earned ↔
      k ∈ plan.keys ∧ plan.active before k = true ∧ plan.active after k = false := by
  simp only [changes,List.mem_filterMap,List.mem_eraseDups]
  grind

theorem rewards (before after : S) (earned : List K) :
    (plan.changes (E := E) before after earned).filterMap Event.reward =
    plan.keys.eraseDups.filter (fun k =>
      !plan.active before k && plan.active after k && !earned.contains k) := by
  rw [changes,List.filterMap_filterMap,← List.filterMap_eq_filter]
  congr 1
  funext k
  cases hb : plan.active before k <;> cases ha : plan.active after k <;>
    by_cases h : k ∈ earned <;> simp [Option.guard,Event.reward,h,hb,ha]

theorem original_wrap (s : S × List K) (c : Change S E) :
    (plan.wrap s c).signals.filterMap Event.original = c.signals := by
  have noSource : (plan.changes (E := E) s.1 c.state s.2).filterMap Event.original = [] := by
    simp only [changes,List.filterMap_filterMap]
    apply List.filterMap_eq_nil_iff.mpr
    intro k _
    cases plan.active s.1 k <;> cases plan.active c.state k <;>
      by_cases h : k ∈ s.2 <;> simp [Event.original,h]
  simp [wrap,List.filterMap_append,noSource,List.filterMap_map,Function.comp_def,Event.original]

theorem wrap_record (s : S × List K) (c : Change S E) :
    (plan.wrap s c).state.2 = s.2 ++ ((plan.wrap s c).signals.filterMap Event.reward) := by
  simp [wrap,List.filterMap_append,List.filterMap_map,Function.comp_def,Event.reward,record]
  split <;> simp_all

theorem wrap_nodup (s : S × List K) (c : Change S E) (valid : s.2.Nodup) :
    (plan.wrap s c).state.2.Nodup := by
  rw [wrap_record]
  simp only [wrap,List.filterMap_append,List.filterMap_map,Function.comp_def,Event.reward]
  have h : List.filterMap (fun _ : E => (none : Option K)) c.signals = [] :=
    List.filterMap_eq_nil_iff.mpr (by simp)
  simp [rewards,List.nodup_append,valid,h]
  constructor
  · exact List.Nodup.sublist List.filter_sublist (eraseDups_nodup plan.keys)
  · grind

variable (game : System S A E) (earned : List K)

/-- Removing milestone events recovers the exact source run, including
rejected inputs and the order of the original signals. -/
theorem project (s : S × List K) (path : List A) :
    ((plan.system game earned).runFrom s path).map (fun c =>
      (⟨c.state.1,c.signals.filterMap Event.original⟩ : Change S E)) =
    game.runFrom s.1 path := by
  induction path generalizing s with
  | nil => rfl
  | cons a path ih =>
    have step : (plan.system game earned).step s a =
        (game.step s.1 a).map (plan.wrap s) := rfl
    rw [System.runFrom,step,System.runFrom]
    cases h : game.step s.1 a with
    | none => rfl
    | some c =>
      have tail := ih (plan.wrap s c).state
      change _ = game.runFrom c.state path at tail
      cases t : (plan.system game earned).runFrom (plan.wrap s c).state path <;>
        simp [← tail,t,List.filterMap_append,original_wrap]

theorem run_record {s : S × List K} {path : List A}
    {out : Change (S × List K) (Event E K)} (valid : s.2.Nodup)
    (run : (plan.system game earned).runFrom s path = some out) :
    out.state.2 = s.2 ++ out.signals.filterMap Event.reward ∧ out.state.2.Nodup := by
  apply (plan.system game earned).run_receipts Prod.snd Event.reward _ valid run
  intro state a c nd step
  obtain ⟨source,_,rfl⟩ := Option.map_eq_some_iff.mp step
  exact ⟨plan.wrap_record state source,plan.wrap_nodup state source nd⟩

/-- Each first reward occurs at most once and excludes all saved keys. -/
theorem replay_rewards {path : List A} {out : Change (S × List K) (Event E K)}
    (run : (plan.system game earned).replay path = some out) :
    out.state.2 = earned.eraseDups ++ out.signals.filterMap Event.reward ∧
    (earned.eraseDups ++ out.signals.filterMap Event.reward).Nodup := by
  obtain ⟨eq,nd⟩ := plan.run_record game earned (eraseDups_nodup earned) run
  exact ⟨eq,eq ▸ nd⟩

end Milestone
end Gamelib
