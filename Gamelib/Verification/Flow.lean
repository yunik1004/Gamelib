import Gamelib.Verification.Allocation

namespace Gamelib.Transitions
variable {S A : Type} [DecidableEq S] [DecidableEq A] (edges : Transitions S A)

/-- Apply the first-match rule before searching the graph. -/
def effective : Network S :=
  ⟨fun s => ((edges.filter (·.source == s)).map Edge.action).eraseDups.filterMap (edges.step s)⟩

theorem mem_effective (s t : S) :
    t ∈ edges.effective.neighbors s ↔ ∃ a, edges.step s a = some t := by
  simp only [effective, List.mem_filterMap, List.mem_eraseDups, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ha⟩
    unfold step at ha
    cases h : edges.find? (fun e => e.source == s && e.action == a) with
    | none => simp [h] at ha
    | some e =>
      have ok := List.find?_some h
      simp at ok
      exact ⟨e, ⟨List.mem_of_find?_eq_some h, by simp [ok.1]⟩, ok.2⟩

/-- Replay actions in order. The first matching row wins. An unhandled action rejects the trace. -/
def follow (s : S) (actions : List A) : Option S :=
  actions.foldlM edges.step s

theorem follow_append (s : S) (xs ys : List A) :
    edges.follow s (xs ++ ys) = (edges.follow s xs).bind (fun t => edges.follow t ys) :=
  List.foldlM_append

/-- Every path in the effective network has an action sequence that realizes it. -/
theorem path_iff_follow (s t : S) :
    PathTo edges.effective.neighbors s t ↔ ∃ xs, edges.follow s xs = some t := by
  constructor
  · intro path
    induction path with
    | here => exact ⟨[],rfl⟩
    | @step x y z h _ ih =>
      obtain ⟨a,ha⟩ := (edges.mem_effective x y).mp h
      obtain ⟨xs,hxs⟩ := ih
      exact ⟨a :: xs,by simpa [follow,ha] using hxs⟩
  · rintro ⟨xs,h⟩
    induction xs generalizing s with
    | nil =>
      have eq : s = t := Option.some.inj h
      subst t
      exact .here _
    | cons a xs ih =>
      cases ha : edges.step s a with
      | none => simp [follow,ha] at h
      | some u =>
        exact .step ((edges.mem_effective s u).mpr ⟨a,ha⟩) (ih u (by simpa [follow,ha] using h))

structure Audit (S A : Type) where
  collisions : List (S × A)
  undeclared : List S
  unreachable : List S
  stranded : List S
  deriving Repr, DecidableEq

/-- Explore declared and referenced states. Report reachable states without a path to any goal. -/
def audit (states : List S) (start : S) (goals : List S) : Audit S A :=
  let keys := edges.map fun e => (e.source, e.action)
  let nodes := (start :: goals ++ edges.flatMap (fun e => [e.source,e.target]) ++ states).eraseDups
  let net := edges.effective
  let missed := net.unreachable start nodes nodes.length
  let layers := layersTo nodes net.neighbors goals nodes.length
  let escapable := layers.getLast?.getD []
  { collisions := keys.eraseDups.filter fun k => keys.count k > 1
    undeclared := nodes.filter (!states.contains ·)
    unreachable := states.eraseDups.filter missed.contains
    stranded := nodes.filter fun s => !missed.contains s && !escapable.contains s }

variable (states : List S) (start : S) (goals : List S)

/-- A collision counts repeated rows even when their destinations agree. -/
theorem mem_collisions (key : S × A) :
    key ∈ (edges.audit states start goals).collisions ↔
      1 < (edges.map fun e => (e.source,e.action)).count key := by
  simp only [audit, List.mem_filter, List.mem_eraseDups, decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.count_pos_iff.mp (Nat.lt_trans Nat.zero_lt_one h),h⟩⟩

theorem collisions_eq_nil_iff :
    (edges.audit states start goals).collisions = [] ↔ edges.deterministic = true := by
  simp only [List.eq_nil_iff_forall_not_mem, mem_collisions, Nat.not_lt,
    deterministic, decide_eq_true_eq, List.nodup_iff_count]

/-- All references count, including destinations of shadowed rows and unreachable goals. -/
theorem mem_undeclared (s : S) :
    s ∈ (edges.audit states start goals).undeclared ↔
      s ∉ states ∧ (s = start ∨ s ∈ goals ∨ ∃ e ∈ edges, s = e.source ∨ s = e.target) := by
  simp only [audit, List.mem_filter, List.mem_eraseDups, List.mem_append,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem, or_assoc]
  grind

private abbrev scope :=
  (start :: goals ++ edges.flatMap (fun e => [e.source,e.target]) ++ states).eraseDups

private theorem closed_scope (x : S) (_ : x ∈ edges.scope states start goals)
    (y : S) (hy : y ∈ edges.effective.neighbors x) : y ∈ edges.scope states start goals := by
  obtain ⟨a,ha⟩ := (edges.mem_effective x y).mp hy
  unfold step at ha
  cases h : edges.find? (fun e => e.source == x && e.action == a) with
  | none => simp [h] at ha
  | some e =>
    have he : e ∈ edges := List.mem_of_find?_eq_some h
    simp [h] at ha
    have mem : y ∈ edges.flatMap (fun e => [e.source,e.target]) :=
      List.mem_flatMap.mpr ⟨e,he,by simp [ha]⟩
    simp only [scope, List.mem_eraseDups, List.mem_append]
    exact .inl (.inr mem)

/-- All states reachable by any successful replay. The start comes first, then
states in order of first mention as a source or destination. A shadowed row
cannot make its target reachable. -/
def reachableStates : List S :=
  let nodes := edges.scope [] start []
  let missed := edges.effective.unreachable start nodes nodes.length
  nodes.filter fun s => !missed.contains s

theorem reachableStates_nodup : (edges.reachableStates start).Nodup := by
  unfold reachableStates scope
  exact List.Nodup.sublist List.filter_sublist (eraseDups_nodup _)

theorem mem_reachableStates (s : S) :
    s ∈ edges.reachableStates start ↔ ∃ path, edges.follow start path = some s := by
  have closed := edges.closed_scope [] start []
  have init : start ∈ edges.scope [] start [] := by simp [scope]
  have missed := edges.effective.mem_unreachable _ closed start init (edges.scope [] start []) s
  rw [← edges.path_iff_follow]
  simp only [reachableStates,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,missed]
  constructor
  · exact fun h => Classical.byContradiction fun no => h.2 ⟨h.1,no⟩
  · exact fun hit => ⟨hit.stays _ init closed,fun absent => absent.2 hit⟩

/-- Exactly the declared states that no finite first-match path can reach. -/
theorem mem_unreachable (s : S) :
    s ∈ (edges.audit states start goals).unreachable ↔
      s ∈ states ∧ ¬ PathTo edges.effective.neighbors start s := by
  have h := edges.effective.mem_unreachable _ (edges.closed_scope states start goals)
    start (by simp [scope]) (edges.scope states start goals) s
  simp only [audit, List.mem_filter, List.mem_eraseDups, List.contains_iff_mem]
  rw [h]
  exact ⟨fun x => ⟨x.1,x.2.2⟩, fun x => ⟨x.1,by simp [scope,x.1],x.2⟩⟩

/-- A reachable state is stranded exactly when no finite path leads to any goal.
The start and every referenced state participate even if absent from the declared list. -/
theorem mem_stranded (s : S) :
    s ∈ (edges.audit states start goals).stranded ↔
      PathTo edges.effective.neighbors start s ∧
        ¬ ∃ t ∈ goals, PathTo edges.effective.neighbors s t := by
  have cl := edges.closed_scope states start goals
  have init : start ∈ edges.scope states start goals := by simp [scope]
  have h := edges.effective.mem_unreachable _ cl start init (edges.scope states start goals) s
  simp only [audit, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem]
  rw [h]
  constructor
  · rintro ⟨hs,reach,stuck⟩
    exact ⟨Classical.byContradiction (fun no => reach ⟨hs,no⟩),
      fun escape => stuck ((mem_last_layersTo _ _ cl goals s hs).mpr escape)⟩
  · rintro ⟨path,no⟩
    have hs := path.stays (· ∈ edges.scope states start goals) init cl
    exact ⟨hs,fun bad => bad.2 path,fun hit => no ((mem_last_layersTo _ _ cl goals s hs).mp hit)⟩

/-- An empty stranded list certifies an escape from every reachable state. -/
theorem stranded_eq_nil_iff :
    (edges.audit states start goals).stranded = [] ↔
      ∀ s, PathTo edges.effective.neighbors start s →
        ∃ t ∈ goals, PathTo edges.effective.neighbors s t := by
  constructor
  · intro empty s path
    exact Classical.byContradiction fun no => by
      have h := (edges.mem_stranded states start goals s).mpr ⟨path,no⟩
      rw [empty] at h
      contradiction
  · intro escape
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro s h
    obtain ⟨path,no⟩ := (edges.mem_stranded states start goals s).mp h
    exact no (escape s path)

/-- Every accepted trace can be extended to reach a goal, allowing an empty extension. -/
theorem stranded_eq_nil_iff_follow :
    (edges.audit states start goals).stranded = [] ↔
      ∀ xs s, edges.follow start xs = some s →
        ∃ ys t, t ∈ goals ∧ edges.follow start (xs ++ ys) = some t := by
  rw [stranded_eq_nil_iff]
  constructor
  · intro safe xs s h
    obtain ⟨t,ht,path⟩ := safe s ((edges.path_iff_follow start s).mpr ⟨xs,h⟩)
    obtain ⟨ys,hy⟩ := (edges.path_iff_follow s t).mp path
    exact ⟨ys,t,ht,by simp [follow_append,h,hy]⟩
  · intro extend s path
    obtain ⟨xs,h⟩ := (edges.path_iff_follow start s).mp path
    obtain ⟨ys,t,ht,hy⟩ := extend xs s h
    exact ⟨t,ht,(edges.path_iff_follow s t).mpr ⟨ys,by simpa [follow_append,h] using hy⟩⟩

end Gamelib.Transitions
