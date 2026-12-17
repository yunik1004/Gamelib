import Std.Data.HashSet

/-! Search directed paths up to an inclusive edge limit and identify targets beyond it. -/

namespace Gamelib

/-- An adjacency function can close over the current world or UI state. -/
structure Network (Node : Type) where
  neighbors : Node → List Node

namespace Network
variable {N : Type} [DecidableEq N] (g : Network N)

/-- Search one frontier per depth. Keep the original order and multiplicity of missed targets. -/
private def search (targets seen frontier : List N) (depth : Nat) : Nat → Nat × List N
  | 0 => (depth, targets.filter (!frontier.contains ·))
  | fuel+1 =>
    let pending := targets.filter (!frontier.contains ·)
    if pending.isEmpty || frontier.isEmpty then (depth, pending)
    else
      let visited := frontier ++ seen
      let next := ((frontier.flatMap g.neighbors).filter (!visited.contains ·)).eraseDups
      search pending visited next (depth+1) fuel

/-- Shortest path length in edges, including paths of exactly the supplied limit. -/
def distance (src dst : N) (limit : Nat) : Option Nat :=
  let (depth, pending) := g.search [dst] [] [src] 0 limit
  if pending.isEmpty then some depth else none

-- A shorter search either stops at the same frontier or runs out of fuel
-- with at least one target pending.
private theorem search_restrict (targets seen frontier : List N) (depth : Nat)
    {small large : Nat} (le : small ≤ large) :
    let result := g.search targets seen frontier depth large
    let earlier := g.search targets seen frontier depth small
    depth ≤ result.1 ∧
      (if result.1 ≤ depth + small then earlier = result else earlier.2.isEmpty = false) := by
  induction large generalizing targets seen frontier depth small with
  | zero =>
    have : small = 0 := by omega
    simp [this, search]
  | succ large ih =>
    dsimp only
    rw [search]
    split
    · rename_i stop
      cases small <;> simp only [search, stop, ↓reduceIte] <;> simp
    · rename_i more
      let pending := targets.filter (!frontier.contains ·)
      let visited := frontier ++ seen
      let next := ((frontier.flatMap g.neighbors).filter (!visited.contains ·)).eraseDups
      cases small with
      | zero =>
        have later := (ih pending visited next (depth+1) (Nat.zero_le large)).1
        have left : pending.isEmpty = false := by
          simp only [Bool.or_eq_true, not_or] at more
          exact Bool.eq_false_iff.mpr more.1
        have beyond : ¬ (g.search pending visited next (depth+1) large).1 ≤ depth + 0 := by omega
        exact ⟨Nat.le_trans (Nat.le_succ _) later, by rw [ite_eq_right beyond]; exact left⟩
      | succ small =>
        obtain ⟨later, same⟩ := ih pending visited next (depth+1) (Nat.le_of_succ_le_succ le)
        rw [search, ite_eq_right more, show depth + small.succ = depth+1+small by omega]
        exact ⟨Nat.le_trans (Nat.le_succ _) later, same⟩

/-- Restrict a distance query to a smaller inclusive edge limit. A result
outside the new limit becomes `none`. -/
theorem distance_restrict (src dst : N) {small large : Nat} (le : small ≤ large) :
    (g.distance src dst large).filter (fun d => decide (d ≤ small)) =
      g.distance src dst small := by
  have h := (g.search_restrict [dst] [] [src] 0 le).2
  simp only [Nat.zero_add] at h
  unfold distance
  split at h <;> simp [*] <;> grind

/-- A successful distance query never exceeds its inclusive edge limit. -/
theorem distance_le {src dst : N} {limit d : Nat} (found : g.distance src dst limit = some d) :
    d ≤ limit := by
  have h := g.distance_restrict src dst (Nat.le_refl limit)
  simpa [found] using h

theorem zero (src dst : N) : g.distance src dst 0 = some 0 ↔ src = dst := by
  by_cases h : src = dst
  · subst dst; simp [distance, search]
  · simp [distance, search, h, Ne.symm h]

/-- Keep targets not reached through `limit` edges, preserving order and duplicates.
A target outside the search radius may still have a longer path. -/
def unreachable (start : N) (targets : List N) (limit : Nat) :=
  (g.search targets [] [start] 0 limit).2

-- Searching for several targets shares frontier expansion, but one target
-- cannot affect whether another target remains in the result.
private theorem search_filter (targets seen frontier : List N) (depth fuel : Nat) :
    (g.search targets seen frontier depth fuel).2 =
      targets.filter fun t => !(g.search [t] seen frontier depth fuel).2.isEmpty := by
  induction fuel generalizing targets seen frontier depth with
  | zero =>
    simp only [search]
    apply congrArg (fun p => targets.filter p)
    funext t
    by_cases h : t ∈ frontier <;> simp [h]
  | succ fuel ih =>
    let pending := targets.filter (!frontier.contains ·)
    let visited := frontier ++ seen
    let next := ((frontier.flatMap g.neighbors).filter (!visited.contains ·)).eraseDups
    have test (t : N) : (!(g.search [t] seen frontier depth (fuel+1)).2.isEmpty) =
        ((frontier.isEmpty || !(g.search [t] visited next (depth+1) fuel).2.isEmpty) &&
          !frontier.contains t) := by
      rw [search]
      by_cases h : t ∈ frontier
      · simp [h]
      · by_cases f : frontier = [] <;> simp [h, f, visited, next]
    simp only [test, ← List.filter_filter]
    rw [search]
    split
    · rename_i stop
      rcases Bool.or_eq_true_iff.mp stop with empty | empty
      · rw [List.isEmpty_iff.mp empty]; rfl
      · simp only [empty, Bool.true_or]; simp
    · rename_i more
      have active : frontier.isEmpty = false := by grind
      simp only [active, Bool.false_or]
      exact ih pending visited next (depth+1)

/-- A multi-target search keeps exactly the entries whose individual distance
queries fail at the same limit, in the same order and with the same multiplicity. -/
theorem unreachable_eq_filter (start : N) (targets : List N) (limit : Nat) :
    g.unreachable start targets limit =
      targets.filter fun t => (g.distance start t limit).isNone := by
  rw [unreachable, search_filter]
  apply congrArg (fun p => targets.filter p)
  funext t
  unfold distance
  cases g.search [t] [] [start] 0 limit with
  | mk depth pending => cases pending <;> rfl

section Indexed
variable [Hashable N]

-- Visit each neighbor list directly so a wide layer needs no combined edge list.
private def visit (acc : Std.HashSet N × List N) (x : N) : Std.HashSet N × List N :=
  let (known, marked) := acc.1.containsThenInsert x
  (marked, if known then acc.2 else x :: acc.2)

private def expandNeighbors (seen : Std.HashSet N) (frontier : List N) :=
  let result := frontier.foldl (fun acc x => (g.neighbors x).foldl visit acc) (seen, [])
  (result.1, result.2.reverse)

private theorem discover_spec (seen : Std.HashSet N) (out xs : List N) :
    (xs.foldl visit (seen,out)).2.reverse = out.reverse ++ (xs.filter fun y => !seen.contains y).eraseDups ∧
    ∀ y, y ∈ (xs.foldl visit (seen,out)).1 ↔ y ∈ seen ∨ y ∈ xs := by
  induction xs generalizing seen out with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,visit,Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd]
    obtain ⟨h, mem⟩ := ih (seen.insert x) (if seen.contains x then out else x :: out)
    refine ⟨?_, fun y => ?_⟩
    · rw [h]
      by_cases hx : x ∈ seen
      · have same : (fun y => !(seen.insert x).contains y) = (fun y => !seen.contains y) := by
          funext y
          simp
          grind
        rw [same]
        simp [hx]
      · simp [hx,List.eraseDups_cons,List.filter_filter,BEq.comm]
    · simp only [mem,Std.HashSet.mem_insert,beq_iff_eq,List.mem_cons]
      grind

private theorem expand_rows (seen : Std.HashSet N) (frontier : List N) :
    (g.expandNeighbors seen frontier).2 =
      ((frontier.flatMap g.neighbors).filter fun x => !seen.contains x).eraseDups := by
  unfold expandNeighbors
  rw [← List.foldl_flatMap]
  exact (discover_spec seen [] _).1

private theorem mem_expand (seen : Std.HashSet N) (frontier : List N) (x : N) :
    x ∈ (g.expandNeighbors seen frontier).1 ↔ x ∈ seen ∨ x ∈ (g.expandNeighbors seen frontier).2 := by
  rw [expand_rows]
  unfold expandNeighbors
  rw [← List.foldl_flatMap]
  simp only [(discover_spec seen [] _).2 x, List.mem_eraseDups, List.mem_filter]
  simp
  grind

private def removeReached (pending : Std.HashSet N) (frontier : List N) :=
  frontier.foldl (fun left x => left.erase x) pending

private theorem mem_removeReached (pending : Std.HashSet N) (frontier : List N) (x : N) :
    x ∈ removeReached pending frontier ↔ x ∈ pending ∧ x ∉ frontier := by
  induction frontier generalizing pending with
  | nil => simp [removeReached]
  | cons a rest ih =>
    change x ∈ removeReached (pending.erase a) rest ↔ _
    rw [ih, Std.HashSet.mem_erase]
    simp
    grind

private theorem pending_empty (targets : List N) (pending : Std.HashSet N)
    (subset : ∀ x ∈ pending, x ∈ targets) :
    pending.isEmpty = (targets.filter pending.contains).isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp only [Std.HashSet.isEmpty_iff_forall_not_mem, List.isEmpty_iff, List.filter_eq_nil_iff,
    Std.HashSet.contains_iff_mem]
  exact ⟨fun h x _ => h x, fun h x hx => h x (subset x hx) hx⟩

-- Mark nodes on discovery. Filter the original targets only when returning a result.
private def searchIndexed (targets : List N) (pending marked : Std.HashSet N)
    (frontier : List N) (depth : Nat) : Nat → Nat × List N
  | 0 => (depth, targets.filter (removeReached pending frontier).contains)
  | fuel+1 =>
    let left := removeReached pending frontier
    if left.isEmpty || frontier.isEmpty then (depth, targets.filter left.contains)
    else
      let (visited, next) := g.expandNeighbors marked frontier
      searchIndexed targets left visited next (depth+1) fuel

private theorem searchIndexed_eq (targets : List N) (pending marked : Std.HashSet N)
    (seen frontier : List N) (depth fuel : Nat)
    (subset : ∀ x ∈ pending, x ∈ targets)
    (covers : ∀ x, x ∈ marked ↔ x ∈ frontier ++ seen) :
    g.searchIndexed targets pending marked frontier depth fuel =
      g.search (targets.filter pending.contains) seen frontier depth fuel := by
  have remaining (pending : Std.HashSet N) (frontier : List N) :
      (targets.filter pending.contains).filter (!frontier.contains ·) =
      targets.filter (removeReached pending frontier).contains := by
    rw [List.filter_filter]
    apply congrArg (fun p => targets.filter p)
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [mem_removeReached, and_comm]
  induction fuel generalizing pending marked seen frontier depth with
  | zero => rw [searchIndexed, search, remaining]
  | succ k ih =>
    rw [searchIndexed, search, remaining]
    have sub : ∀ x ∈ removeReached pending frontier, x ∈ targets :=
      fun x h => subset x ((mem_removeReached _ _ _).mp h).1
    simp only [pending_empty targets _ sub]
    split
    · rfl
    · have eq : (g.expandNeighbors marked frontier).2 =
          ((frontier.flatMap g.neighbors).filter (!(frontier ++ seen).contains ·)).eraseDups := by
        rw [expand_rows]
        have same : marked.contains = (frontier ++ seen).contains := by
          funext x
          apply Bool.eq_iff_iff.mpr
          simp [covers]
        rw [same]
      rw [← eq]
      apply ih _ _ _ _ _ sub
      intro x
      rw [mem_expand, covers, List.mem_append, List.mem_append, List.mem_append]
      grind

private def indexed (start : N) (targets : List N) (limit : Nat) :=
  g.searchIndexed targets (.ofList targets) (.ofList [start]) [start] 0 limit

private theorem indexed_eq (start : N) (targets : List N) (limit : Nat) :
    g.indexed start targets limit = g.search targets [] [start] 0 limit := by
  unfold indexed
  rw [searchIndexed_eq _ _ _ _ [] _ _ _ (by simp) (by simp; exact fun _ => eq_comm)]
  have all : targets.filter (Std.HashSet.ofList targets).contains = targets := by
    simp [List.filter_eq_self]
  rw [all]

/-- Search directed edges with hash sets for visited nodes and outstanding targets.
The starting node has distance zero and the limit is inclusive. -/
def distanceIndexed (src dst : N) (limit : Nat) : Option Nat :=
  let (depth, pending) := g.indexed src [dst] limit
  if pending.isEmpty then some depth else none

@[simp] theorem distanceIndexed_eq (src dst : N) (limit : Nat) :
    g.distanceIndexed src dst limit = g.distance src dst limit := by
  simp only [distanceIndexed, indexed_eq, distance]

/-- Keep missed targets in input order, including duplicates. The search removes
reached targets from a hash set and scans the original list once at the end. -/
def unreachableIndexed (start : N) (targets : List N) (limit : Nat) :=
  (g.indexed start targets limit).2

@[simp] theorem unreachableIndexed_eq (start : N) (targets : List N) (limit : Nat) :
    g.unreachableIndexed start targets limit = g.unreachable start targets limit := by
  simp only [unreachableIndexed, indexed_eq, unreachable]

end Indexed

end Network

/-- A path of any finite length. A terminal state needs no further moves. -/
inductive PathTo {S : Type} (next : S → List S) : S → S → Prop where
  | here (s : S) : PathTo next s s
  | step {s t u : S} : t ∈ next s → PathTo next t u → PathTo next s u

namespace PathTo
variable {S : Type} {next : S → List S} {s t : S}

theorem stays (p : PathTo next s t) (P : S → Prop) (start : P s)
    (closed : ∀ x, P x → ∀ y ∈ next x, P y) : P t := by
  induction p with
  | here => exact start
  | step h _ ih => exact ih (closed _ start _ h)

end PathTo


namespace PathTo
variable {S : Type} {next : S → List S} {s t u : S}

/-- Extend a finite path by one legal move. -/
theorem snoc (p : PathTo next s t) (h : u ∈ next t) : PathTo next s u := by
  induction p with
  | here => exact .step h (.here _)
  | step e _ ih => exact .step e (ih h)

end PathTo

namespace Network
variable {N : Type} [DecidableEq N]

/-- A directed walk of exactly `n` edges. Vertices may repeat. -/
inductive Walk (g : Network N) (src : N) : N → Nat → Prop where
  | here : Walk g src src 0
  | snoc {x y n} : Walk g src x n → y ∈ g.neighbors x → Walk g src y (n + 1)

omit [DecidableEq N] in
/-- Forget the edge count of a walk. -/
theorem Walk.pathTo {g : Network N} {src dst : N} {n : Nat} (w : g.Walk src dst n) :
    PathTo g.neighbors src dst := by
  induction w with
  | here => exact .here _
  | snoc _ e ih => exact ih.snoc e

variable (g : Network N)

-- Once a vertex leaves the frontier, each of its neighbors has been discovered.
private theorem expand_closed {seen frontier next : List N}
    (expanded : ∀ x ∈ seen, ∀ y ∈ g.neighbors x, y ∈ frontier ++ seen)
    (step : ∀ x, x ∈ next ↔ (∃ a ∈ frontier, x ∈ g.neighbors a) ∧ x ∉ frontier ++ seen) :
    ∀ x ∈ frontier ++ seen, ∀ y ∈ g.neighbors x, y ∈ next ++ (frontier ++ seen) := by
  intro x hx y hy
  by_cases hyv : y ∈ frontier ++ seen
  · exact List.mem_append_right _ hyv
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ ((step y).mpr ⟨⟨x,hx,hy⟩,hyv⟩)
  · exact absurd (expanded x hx y hy) hyv

private theorem search_walk (src dst : N) (seen frontier : List N) (depth fuel : Nat)
    (pending : dst ∉ seen)
    (initial : src ∈ frontier ++ seen)
    (sound : ∀ x ∈ frontier, g.Walk src x depth)
    (covered : ∀ x n, g.Walk src x n → n ≤ depth → x ∈ frontier ++ seen)
    (expanded : ∀ x ∈ seen, ∀ y ∈ g.neighbors x, y ∈ frontier ++ seen) :
    let result := g.search [dst] seen frontier depth fuel
    if result.2.isEmpty then g.Walk src dst result.1
    else ∀ n, g.Walk src dst n → depth + fuel < n := by
  induction fuel generalizing seen frontier depth with
  | zero =>
    rw [search]
    by_cases h : dst ∈ frontier
    · simpa [h] using sound dst h
    · simp [h]
      intro n w
      exact Nat.lt_of_not_le fun le => (List.mem_append.mp (covered dst n w le)).elim h pending
  | succ k ih =>
    rw [search]
    by_cases h : dst ∈ frontier
    · simpa [h] using sound dst h
    by_cases empty : frontier = []
    · subst frontier
      simp at initial expanded ⊢
      intro n w
      exact absurd (w.pathTo.stays (· ∈ seen) initial expanded) pending
    simp [h,empty]
    let visited := frontier ++ seen
    let next := ((frontier.flatMap g.neighbors).filter (!visited.contains ·)).eraseDups
    have step (x : N) : x ∈ next ↔ (∃ a ∈ frontier, x ∈ g.neighbors a) ∧ x ∉ visited := by
      simp [next]
    have done := g.expand_closed expanded step
    have ok : ∀ x ∈ next, g.Walk src x (depth + 1) := by
      intro x hx
      obtain ⟨a,ha,e⟩ := ((step x).mp hx).1
      exact (sound a ha).snoc e
    have all : ∀ x n, g.Walk src x n → n ≤ depth + 1 → x ∈ next ++ visited := by
      intro x n w le
      cases w with
      | here => exact List.mem_append_right _ initial
      | snoc p e => exact done _ (covered _ _ p (by omega)) _ e
    simpa [next, visited, Nat.add_right_comm depth 1 k, Nat.add_assoc] using
      ih visited next (depth + 1) (by simp [visited,h,pending])
        (List.mem_append_right _ initial) ok all done

private theorem distance_walk (src dst : N) (limit : Nat) :
    match g.distance src dst limit with
    | some d => g.Walk src dst d
    | none => ∀ n, g.Walk src dst n → limit < n := by
  have spec := g.search_walk src dst [] [src] 0 limit (by simp) (by simp)
    (by simp; exact .here) (by
      intro x n w le
      cases w with
      | here => simp
      | snoc => omega) (by simp)
  unfold distance
  simp only [Nat.zero_add] at spec
  split at spec <;> rename_i h <;> simpa [h] using spec

/-- A failed search rules out all walks within the limit, even on an infinite network. -/
theorem distance_eq_none_iff (src dst : N) (limit : Nat) :
    g.distance src dst limit = none ↔ ∀ n, g.Walk src dst n → limit < n := by
  have spec := g.distance_walk src dst limit
  cases h : g.distance src dst limit with
  | none => exact iff_of_true rfl (by simpa [h] using spec)
  | some d =>
    simp only [h] at spec
    exact iff_of_false (by simp) fun miss => Nat.not_lt_of_le (g.distance_le h) (miss d spec)

/-- A successful search returns the least edge count among all walks to the target. -/
theorem distance_eq_some_iff (src dst : N) (limit d : Nat) :
    g.distance src dst limit = some d ↔
      d ≤ limit ∧ g.Walk src dst d ∧ ∀ n, g.Walk src dst n → d ≤ n := by
  have shortest (k : Nat) (found : g.distance src dst limit = some k) :
      g.Walk src dst k ∧ ∀ n, g.Walk src dst n → k ≤ n := by
    refine ⟨by simpa [found] using g.distance_walk src dst limit, ?_⟩
    intro n w
    apply Nat.le_of_not_lt
    intro lt
    have miss := (g.distance_restrict src dst (Nat.le_trans (Nat.le_of_lt lt) (g.distance_le found))).symm
    rw [found] at miss
    have none : g.distance src dst n = Option.none := by simpa [Option.filter, Nat.not_le_of_lt lt] using miss
    exact Nat.lt_irrefl n ((g.distance_eq_none_iff src dst n).mp none n w)
  constructor
  · exact fun h => ⟨g.distance_le h, shortest d h⟩
  · rintro ⟨le,w,minimal⟩
    cases h : g.distance src dst limit with
    | none => exact absurd ((g.distance_eq_none_iff src dst limit).mp h d w) (Nat.not_lt_of_le le)
    | some k =>
      obtain ⟨p,m⟩ := shortest k h
      exact congrArg some (Nat.le_antisymm (m d w) (minimal k p))

/-- Each new vertex consumes at least one entry of the finite search space. -/
theorem remaining_lt (nodes seen fresh : List N) {x : N}
    (hx : x ∈ nodes) (hn : x ∉ seen) (hf : x ∈ fresh) :
    (nodes.filter fun v => !(fresh ++ seen).contains v).length <
    (nodes.filter fun v => !seen.contains v).length := by
  let rest := nodes.filter fun v => !seen.contains v
  have mem : x ∈ rest := by simp [rest, hx, hn]
  have sub : (rest.filter fun v => !fresh.contains v).Sublist rest := List.filter_sublist
  have ne : (rest.filter fun v => !fresh.contains v) ≠ rest := by
    intro eq
    have : x ∈ rest.filter fun v => !fresh.contains v := eq.symm ▸ mem
    simp [hf] at this
  have lt := Nat.lt_of_le_of_ne sub.length_le (fun e => ne (sub.eq_of_length e))
  simpa [rest, List.filter_filter, Bool.and_comm] using lt

variable (g : Network N) (nodes : List N)
  (closed : ∀ a ∈ nodes, ∀ b ∈ g.neighbors a, b ∈ nodes)

include closed in
private theorem search_spec (start : N) (hs : start ∈ nodes)
    (targets seen frontier : List N) (depth fuel : Nat)
    (bound : (nodes.filter fun v => !seen.contains v).length ≤ fuel)
    (fresh : ∀ x ∈ frontier, x ∉ seen)
    (initial : start ∈ frontier ++ seen)
    (sound : ∀ x ∈ frontier ++ seen, PathTo g.neighbors start x)
    (expanded : ∀ x ∈ seen, ∀ y ∈ g.neighbors x, y ∈ frontier ++ seen)
    (dst : N) (pending : dst ∈ targets → dst ∉ seen) :
    dst ∈ (g.search targets seen frontier depth fuel).2 ↔
      dst ∈ targets ∧ ¬ PathTo g.neighbors start dst := by
  induction fuel generalizing targets seen frontier depth
  all_goals
    have finish (stop : frontier = [] ∨ (targets.filter (!frontier.contains ·)) = []) :
        dst ∈ targets.filter (!frontier.contains ·) ↔
          dst ∈ targets ∧ ¬ PathTo g.neighbors start dst := by
      simp only [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      constructor
      · rintro ⟨h, miss⟩
        refine ⟨h, fun p => ?_⟩
        rcases stop with e | e
        · subst frontier
          simp only [List.nil_append] at initial expanded
          exact pending h (p.stays (· ∈ seen) initial expanded)
        · have : dst ∈ targets.filter (!frontier.contains ·) := by simp [h, miss]
          rw [e] at this; contradiction
      · rintro ⟨h, no⟩
        exact ⟨h, fun m => no (sound dst (List.mem_append_left _ m))⟩
    have dec (h : frontier ≠ []) :
        (nodes.filter fun v => !(frontier ++ seen).contains v).length <
        (nodes.filter fun v => !seen.contains v).length := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
      exact remaining_lt nodes seen frontier
        ((sound x (List.mem_append_left _ hx)).stays (· ∈ nodes) hs closed) (fresh x hx) hx
    rw [search]
  case zero =>
    apply finish
    left
    by_cases h : frontier = []
    · exact h
    · have := dec h
      omega
  case succ n ih =>
    split
    · rename_i h
      simp only [Bool.or_eq_true, List.isEmpty_iff] at h
      exact finish h.symm
    · rename_i h
      have nz : frontier ≠ [] := by intro e; simp [e] at h
      have lt := dec nz
      let visited := frontier ++ seen
      let next := ((frontier.flatMap g.neighbors).filter (!visited.contains ·)).eraseDups
      have step (x : N) : x ∈ next ↔ (∃ a ∈ frontier, x ∈ g.neighbors a) ∧ x ∉ visited := by
        simp [next]
      have ok : ∀ x ∈ next ++ visited, PathTo g.neighbors start x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a,ha,e⟩ := ((step x).mp hx).1
          exact (sound a (List.mem_append_left _ ha)).snoc e
        · exact sound x hx
      have done := g.expand_closed expanded step
      have hp : dst ∈ targets.filter (!frontier.contains ·) → dst ∉ visited := by
        simp [visited]
        exact fun h miss => ⟨miss,pending h⟩
      rw [ih _ visited next _ (by unfold visited; omega) (fun x hx => ((step x).mp hx).2)
        (List.mem_append_right _ initial) ok done hp]
      simp only [List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
        ⟨⟨h.1,fun m => h.2 (sound dst (List.mem_append_left _ m))⟩,h.2⟩⟩

include closed in
/-- On a closed finite network, one expansion per listed node suffices for every target. -/
theorem mem_unreachable (start : N) (hs : start ∈ nodes) (targets : List N) (dst : N) :
    dst ∈ g.unreachable start targets nodes.length ↔
      dst ∈ targets ∧ ¬ PathTo g.neighbors start dst := by
  exact g.search_spec nodes closed start hs targets [] [start] 0 nodes.length
    (List.length_filter_le _ _) (by simp) (by simp)
    (by simp; exact .here _) (by simp) dst (by simp)

end Network

end Gamelib
