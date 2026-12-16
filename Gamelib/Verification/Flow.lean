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

end Gamelib.Transitions
