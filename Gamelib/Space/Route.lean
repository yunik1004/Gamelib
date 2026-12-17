import Gamelib.Core.Grouping.Distinct
import Gamelib.Space.Network
import Std.Data.HashSet

/-! Search for any matching destination and replay the selected edges. -/

namespace Gamelib.Network
variable {S : Type} [DecidableEq S] (g : Network S)

/-- Replay destinations in order. The first invalid edge stops the replay. -/
def follow (start : S) : List S → Option S
  | [] => some start
  | t::rest => if t ∈ g.neighbors start then follow t rest else none

/-- Resume a replay from the endpoint of a valid prefix. -/
theorem follow_append (start : S) (xs ys : List S) :
    g.follow start (xs ++ ys) = (g.follow start xs).bind (fun t => g.follow t ys) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ g.neighbors start <;> simp [follow,h,ih]

/-- The first rejected move. Its zero-based index counts completed edges. -/
structure BlockedEdge (S : Type) where
  index : Nat
  source : S
  destination : S
  deriving DecidableEq, Repr

private def checkFrom (s : S) (offset : Nat) : List S → Except (BlockedEdge S) S
  | [] => .ok s
  | t :: ts =>
    if t ∈ g.neighbors s then checkFrom t (offset + 1) ts
    else .error ⟨offset,s,t⟩

/-- Replay a route, stopping at the first missing directed edge. -/
def followChecked (start : S) (steps : List S) : Except (BlockedEdge S) S :=
  g.checkFrom start 0 steps

/-- Checked and ordinary replay agree on the endpoint of every valid route. -/
theorem followChecked_ok_iff (start : S) (steps : List S) (t : S) :
    g.followChecked start steps = .ok t ↔ g.follow start steps = some t := by
  unfold followChecked
  generalize 0 = offset
  induction steps generalizing start offset with
  | nil => simp [checkFrom,follow]
  | cons x xs ih =>
    by_cases h : x ∈ g.neighbors start <;> simp [checkFrom,follow,h,ih]

private theorem checkFrom_error (start : S) (steps : List S) (offset : Nat) (b : BlockedEdge S) :
    g.checkFrom start offset steps = .error b ↔
      ∃ pre post, steps = pre ++ b.destination :: post ∧ b.index = offset + pre.length ∧
        g.follow start pre = some b.source ∧ b.destination ∉ g.neighbors b.source := by
  induction steps generalizing start offset with
  | nil => simp [checkFrom]
  | cons x xs ih =>
    constructor
    · rw [checkFrom]
      split
      · rename_i edge
        intro h
        obtain ⟨pre,post,rfl,idx,ok,bad⟩ := (ih x _).mp h
        exact ⟨x :: pre,post,rfl,by simp; omega,by simp [follow,edge,ok],bad⟩
      · rename_i bad
        intro h
        cases Except.error.inj h
        exact ⟨[],xs,rfl,rfl,rfl,bad⟩
    · rintro ⟨pre,post,split,idx,ok,bad⟩
      cases pre with
      | nil =>
        simp [follow] at ok
        subst start
        simp at split idx
        rw [split.1,checkFrom,ite_eq_right bad,← idx]
      | cons y pre =>
        simp only [List.cons_append,List.cons.injEq] at split
        obtain ⟨rfl,rfl⟩ := split
        rw [follow] at ok
        split at ok
        · rename_i edge
          rw [checkFrom,ite_eq_left edge]
          exact (ih x _).mpr ⟨pre,post,rfl,by simp at idx; omega,ok,bad⟩
        · contradiction

/-- The prefix reaches the reported source and the very next edge is missing. -/
theorem followChecked_error_iff (start : S) (steps : List S) (b : BlockedEdge S) :
    g.followChecked start steps = .error b ↔
      ∃ pre post, steps = pre ++ b.destination :: post ∧ b.index = pre.length ∧
        g.follow start pre = some b.source ∧ b.destination ∉ g.neighbors b.source := by
  simpa [followChecked] using g.checkFrom_error start steps 0 b

/-- Replacing the blocked move and its suffix only requires checking the new steps
from the reported source. -/
theorem follow_replace {start : S} {steps : List S} {b : BlockedEdge S}
    (blocked : g.followChecked start steps = .error b) (replacement : List S) :
    g.follow start (steps.take b.index ++ replacement) = g.follow b.source replacement := by
  obtain ⟨pre,post,rfl,idx,ok,_⟩ := (g.followChecked_error_iff start steps b).mp blocked
  rw [idx,List.take_left,follow_append,ok]
  rfl

theorem follow_append_singleton (s : S) (xs : List S) (y : S) :
    g.follow s (xs ++ [y]) = some y ↔ ∃ t, g.follow s xs = some t ∧ y ∈ g.neighbors t := by
  rw [follow_append]
  cases g.follow s xs <;> simp [follow]

private theorem lastEdge {s t y : S} {xs : List S}
    (h : g.follow s (xs ++ [y]) = some t) : ∃ u, g.follow s xs = some u ∧ t ∈ g.neighbors u := by
  rw [follow_append] at h
  cases eq : g.follow s xs with
  | none => simp [eq] at h
  | some u =>
    by_cases e : y ∈ g.neighbors u <;> simp [eq,follow,e] at h
    exact ⟨u,rfl,h ▸ e⟩

/-- Every successful replay gives a walk of the same length. -/
theorem follow_walk {start t : S} {steps : List S} (h : g.follow start steps = some t) :
    g.Walk start t steps.length := by
  obtain ⟨xs,rfl⟩ : ∃ xs : List S, xs.reverse = steps := ⟨_,List.reverse_reverse steps⟩
  induction xs generalizing t with
  | nil => simp [follow] at h; subst t; exact .here
  | cons y xs ih =>
    rw [List.reverse_cons] at h
    obtain ⟨u,hu,e⟩ := g.lastEdge h
    simpa using (ih hu).snoc e

variable [Hashable S]

-- Keep the first incoming path for each newly discovered node.
@[inline] private def push (acc : Std.HashSet S × List (S × List S)) (t : S)
    (path : Unit → List S) : Std.HashSet S × List (S × List S) :=
  let (known, marked) := acc.1.containsThenInsert t
  (marked, if known then acc.2 else (t,path ()) :: acc.2)

private def visit (acc : Std.HashSet S × List (S × List S)) (p : S × List S) :=
  push acc p.1 (fun _ => p.2)

private def advance (marked : Std.HashSet S) (layer : List (S × List S)) :=
  let result := layer.foldl (fun acc p =>
    (g.neighbors p.1).foldl (fun a t => push a t (fun _ => t::p.2)) acc) (marked,[])
  (result.1,result.2.reverse)

private theorem visit_spec (seen : Std.HashSet S) (out xs : List (S × List S)) :
    (xs.foldl visit (seen,out)).2.reverse =
      out.reverse ++ distinctFirstBy Prod.fst (xs.filter fun p => !seen.contains p.1) ∧
    ∀ y, y ∈ (xs.foldl visit (seen,out)).1 ↔ y ∈ seen ∨ y ∈ xs.map Prod.fst := by
  induction xs generalizing seen out with
  | nil => simp [show distinctFirstBy (@Prod.fst S (List S)) [] = [] from rfl]
  | cons x xs ih =>
    simp only [List.foldl_cons,visit,push,Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd]
    obtain ⟨h,mem⟩ := ih (seen.insert x.1) (if seen.contains x.1 then out else x :: out)
    refine ⟨?_, fun y => ?_⟩
    · rw [h]
      by_cases hx : x.1 ∈ seen
      · have same : (fun p : S × List S => !(seen.insert x.1).contains p.1) =
            (fun p => !seen.contains p.1) := by
          funext p
          simp
          grind only
        rw [same]
        simp [hx]
      · simp [hx,distinctFirstBy_cons,List.filter_filter,BEq.comm]
    · simp only [mem,Std.HashSet.mem_insert,beq_iff_eq,List.map_cons,List.mem_cons]
      grind only

private theorem advance_spec (marked : Std.HashSet S) (layer : List (S × List S)) :
    (g.advance marked layer).2 = (distinctFirstBy Prod.fst <| (layer.flatMap fun p =>
      (g.neighbors p.1).map fun t => (t,t::p.2)).filter fun p => !marked.contains p.1) ∧
    ∀ x, x ∈ (g.advance marked layer).1 ↔ x ∈ marked ∨ x ∈ (g.advance marked layer).2.map Prod.fst := by
  let rows := layer.flatMap fun p => (g.neighbors p.1).map fun t => (t,t::p.2)
  have eq : g.advance marked layer =
      ((rows.foldl visit (marked,[])).1,(rows.foldl visit (marked,[])).2.reverse) := by
    simp [advance,rows,List.foldl_flatMap,List.foldl_map,visit]
  rw [eq]
  obtain ⟨order,mem⟩ := visit_spec marked [] rows
  simp only [List.reverse_nil,List.nil_append] at order
  refine ⟨order,fun x => ?_⟩
  rw [mem,order,distinctFirstBy_keys,List.mem_eraseDups]
  simp
  grind only

private theorem advance_keys (marked : Std.HashSet S) (layer : List (S × List S)) (y : S) :
    y ∈ (g.advance marked layer).2.map Prod.fst ↔
      (∃ s ∈ layer.map Prod.fst, y ∈ g.neighbors s) ∧ y ∉ marked := by
  rw [(g.advance_spec marked layer).1,distinctFirstBy_keys,List.mem_eraseDups]
  simp [List.mem_flatMap]
  grind only

private def bfs (target : S → Bool) (seen : Std.HashSet S) (layer : List (S × List S))
    (fuel : Nat) : Option (List S) :=
  match layer.find? (fun p => target p.1) with
  | some p => some p.2.reverse
  | none =>
    match fuel with
    | 0 => none
    | n+1 =>
      if layer.isEmpty then none else
        let (marked, next) := g.advance seen layer
        bfs target marked next n

private def result (start : S) (target : S → Bool) (limit : Nat) : Option (List S) → Prop
  | none => ∀ t n, g.Walk start t n → n ≤ limit → target t = false
  | some steps => (∃ t, g.follow start steps = some t ∧ target t) ∧ steps.length ≤ limit ∧
      ∀ t n, g.Walk start t n → target t → steps.length ≤ n

private theorem bfs_spec (start : S) (target : S → Bool)
    (seen : Std.HashSet S) (visited : List S) (layer : List (S × List S)) (depth fuel : Nat)
    (marked : ∀ x, x ∈ seen ↔ x ∈ layer.map Prod.fst ++ visited)
    (replay : ∀ p ∈ layer, g.follow start p.2.reverse = some p.1 ∧ p.2.length = depth)
    (seed : start ∈ layer.map Prod.fst ++ visited)
    (miss : ∀ v ∈ visited, target v = false)
    (closed : ∀ s ∈ visited, ∀ t ∈ g.neighbors s, t ∈ layer.map Prod.fst ++ visited)
    (early : ∀ t n, g.Walk start t n → n < depth → t ∈ visited) :
    g.result start target (depth + fuel) (g.bfs target seen layer fuel) := by
  induction fuel generalizing seen visited layer depth
  all_goals
    rw [bfs]
    cases hit : layer.find? (fun p => target p.1)
    case some p =>
      obtain ⟨route,len⟩ := replay p (List.mem_of_find?_eq_some hit)
      refine ⟨⟨p.1,route,List.find?_some (p := fun p : S × List S => target p.1) hit⟩,?_,?_⟩
      · simp [len]
      · intro t n w done
        rw [List.length_reverse,len]
        exact Nat.le_of_not_gt fun short => by simp [miss t (early t n w short)] at done
  all_goals
    have missed : ∀ v ∈ layer.map Prod.fst ++ visited, target v = false := by
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hit p hp)
      · exact miss v h
    have covered : ∀ t n, g.Walk start t n → n ≤ depth → t ∈ layer.map Prod.fst ++ visited := by
      intro t n w le
      cases w with
      | here => exact seed
      | snoc p e => exact closed _ (early _ _ p (by omega)) _ e
  · exact fun t n w le => missed t (covered t n w le)
  rename_i n ih
  by_cases empty : layer = []
  · subst layer
    simp only [List.map_nil,List.nil_append] at seed closed
    simp only [List.isEmpty_nil, ↓reduceIte]
    exact fun t _ w _ => miss t (w.pathTo.stays (· ∈ visited) seed closed)
  simp only [List.isEmpty_iff, empty, ↓reduceIte]
  let acc := layer.map Prod.fst ++ visited
  let more := (g.advance seen layer).2
  have keys (x : S) : x ∈ more.map Prod.fst ↔
      (∃ s ∈ layer.map Prod.fst, x ∈ g.neighbors s) ∧ x ∉ acc := by
    rw [show more = (g.advance seen layer).2 from rfl,g.advance_keys,marked]
  rw [show depth + (n + 1) = depth + 1 + n by omega]
  apply ih (g.advance seen layer).1 acc more (depth+1)
  · intro x
    simp only [(g.advance_spec seen layer).2,marked,more,acc,List.mem_append]
    exact or_comm
  · intro p hp
    unfold more at hp
    rw [(g.advance_spec seen layer).1] at hp
    have h := (List.mem_filter.mp (distinctFirstBy_subset _ _ hp)).1
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
    obtain ⟨t,e,rfl⟩ := List.mem_map.mp h
    obtain ⟨route,len⟩ := replay q hq
    simp only [List.reverse_cons,List.length_cons,len,g.follow_append_singleton]
    exact ⟨⟨_,route,e⟩,trivial⟩
  · exact List.mem_append_right _ seed
  · exact missed
  · intro s hs t e
    by_cases h : t ∈ acc
    · exact List.mem_append_right _ h
    rcases List.mem_append.mp hs with mem | mem
    · exact List.mem_append_left _ ((keys t).mpr ⟨⟨s,mem,e⟩,h⟩)
    · exact (h (closed s mem t e)).elim
  · exact fun t k w lt => covered t k w (by omega)

/-- Find a shortest route to any target within the inclusive edge limit.
Return the destinations after the start, breaking ties by neighbor order. -/
def route (start : S) (target : S → Bool) (limit : Nat) :=
  g.bfs target {start} [(start,[])] limit

private theorem route_spec (start : S) (target : S → Bool) (limit : Nat) :
    g.result start target limit (g.route start target limit) := by
  simpa [route] using g.bfs_spec start target {start} [] [(start,[])] 0 limit
    (by simp; exact fun _ => eq_comm) (by simp [follow]) (by simp) (by simp) (by simp) (by simp)

variable {start t : S} {target : S → Bool} {limit n : Nat} {steps : List S}

private theorem route_hit (h : g.route start target limit = some steps) :
    (∃ v, g.follow start steps = some v ∧ target v) ∧ steps.length ≤ limit ∧
      ∀ v k, g.Walk start v k → target v → steps.length ≤ k := by
  have spec := g.route_spec start target limit
  rwa [h,result] at spec

/-- Replaying a returned route reaches a target. -/
theorem route_sound (h : g.route start target limit = some steps) :
    ∃ v, g.follow start steps = some v ∧ target v := (g.route_hit h).1

/-- The route never exceeds the supplied edge limit. -/
theorem route_le (h : g.route start target limit = some steps) :
    steps.length ≤ limit := (g.route_hit h).2.1

/-- No walk to any target uses fewer edges. -/
theorem route_minimal (h : g.route start target limit = some steps)
    (w : g.Walk start t n) (done : target t) : steps.length ≤ n :=
  (g.route_hit h).2.2 t n w done

/-- Failure excludes precisely the walks to a target within the limit. -/
theorem route_none_iff (start : S) (target : S → Bool) (limit : Nat) :
    g.route start target limit = none ↔
      ∀ t n, g.Walk start t n → n ≤ limit → target t = false := by
  constructor
  · intro h
    have spec := g.route_spec start target limit
    rwa [h,result] at spec
  · intro miss
    cases h : g.route start target limit with
    | none => rfl
    | some steps =>
      obtain ⟨v,r,done⟩ := g.route_sound h
      simp [miss v _ (g.follow_walk r) (g.route_le h)] at done

/-- For a single destination, counting the returned steps recovers the distance query. -/
theorem route_length_eq_distance (src dst : S) (limit : Nat) :
    (g.route src (· == dst) limit).map List.length = g.distance src dst limit := by
  cases h : g.route src (· == dst) limit with
  | none =>
    symm
    apply (g.distance_eq_none_iff src dst limit).mpr
    intro n w
    exact Nat.lt_of_not_le fun le => by
      have miss := (g.route_none_iff src (· == dst) limit).mp h dst n w le
      simp at miss
  | some xs =>
    obtain ⟨t,follow,hit⟩ := g.route_sound h
    have eq : t = dst := by simpa using hit
    subst t
    exact ((g.distance_eq_some_iff src dst limit xs.length).mpr
      ⟨g.route_le h, g.follow_walk follow, fun _ w => g.route_minimal h w (by simp)⟩).symm

end Gamelib.Network
