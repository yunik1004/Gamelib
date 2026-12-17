import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.SublistCost
import Gamelib.Space.Reverse
import Gamelib.Verification.FlowRepair
import Gamelib.Verification.FlowRoute.Audit
import Gamelib.Verification.FlowRoute.Indexed

/-! Rule out impossible escapes before comparing the costs of proposed repairs. -/

namespace Gamelib.Transitions
variable {S A : Type} [DecidableEq S] [DecidableEq A] [Hashable S] [Hashable A]
  (edges : Transitions S A) (start : S) (goals : List S) (candidates : Transitions S A)
  (cost : Edge S A → Nat) (budget : Nat)

private def eligible (idx : Index S A) (e : Edge S A) :=
  (idx.step e.source e.action).isNone && decide (cost e ≤ budget)

private def possible (idx : Index S A) : Network S :=
  let targets := groupValuesByKey Edge.source Edge.target candidates
  ⟨fun s => idx.effective.neighbors s ++ targets.getD s []⟩

private def domain :=
  distinctFirst (start :: edges.map Edge.target ++ candidates.map Edge.target)

private def blockedWith (idx : Index S A) : List S :=
  let net := possible candidates idx
  let stuck := Std.HashSet.ofList (net.cannotReach (edges.domain start candidates) goals)
  (Internal.regionFrom edges idx start).filter stuck.contains

/-- Originally reachable states with no route even if all individually affordable
proposals for unbound inputs could coexist. The order follows `reachableStates`.
An empty list does not guarantee an affordable repair. -/
def blockedEscapes : List S :=
  let idx := edges.index
  edges.blockedWith start goals (candidates.filter (eligible cost budget idx)) idx

private theorem mem_possible (s t : S) :
    t ∈ (possible candidates edges.index).neighbors s ↔
      t ∈ edges.effective.neighbors s ∨
        ∃ e ∈ candidates, e.source = s ∧ e.target = t := by
  simp [possible,groupValuesByKey_lookup,List.mem_map]
  grind

private theorem closed_possible (s : S) (_ : s ∈ edges.domain start candidates)
    (t : S) (h : t ∈ (possible candidates edges.index).neighbors s) :
    t ∈ edges.domain start candidates := by
  rw [mem_possible] at h
  simp only [domain,distinctFirst_eq,List.mem_eraseDups,List.mem_append,List.mem_cons,List.mem_map]
  rcases h with step | ⟨e,he,_,rfl⟩
  · obtain ⟨a,ha⟩ := (edges.mem_effective s t).mp step
    obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact .inl (.inr ⟨e,List.mem_of_find?_eq_some found,rfl⟩)
  · exact .inr ⟨e,he,rfl⟩

private theorem possible_path {rows : Transitions S A} (sub : rows.Sublist candidates)
    (cheap : (rows.map cost).sum ≤ budget) {s t : S}
    (run : PathTo (edges ++ rows).effective.neighbors s t) :
    PathTo (possible (candidates.filter (eligible cost budget edges.index)) edges.index).neighbors s t := by
  induction run with
  | here => exact .here _
  | @step x y z h _ ih =>
    refine .step ((edges.mem_possible _ x y).mpr ?_) ih
    obtain ⟨a,ha⟩ := ((edges ++ rows).mem_effective x y).mp h
    rw [step_append] at ha
    cases old : edges.step x a with
    | some u =>
      simp [old] at ha
      exact .inl ((edges.mem_effective x y).mpr ⟨a,ha ▸ old⟩)
    | none =>
      have selected : rows.step x a = some y := by simpa [old] using ha
      obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp selected
      have key := List.find?_some found
      simp at key
      have mem := List.mem_of_find?_eq_some found
      refine .inr ⟨e,List.mem_filter.mpr ⟨sub.subset mem,?_⟩,key.1,rfl⟩
      simp [eligible,key.1,key.2,old]
      obtain ⟨left,right,eq⟩ := List.append_of_mem mem
      rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at cheap
      omega

/-- A blocked state rules out every candidate subsequence within the budget. -/
theorem blockedEscapes_sound (h : edges.blockedEscapes start goals candidates cost budget ≠ []) :
    edges.repairEscapes? start goals candidates cost budget = none := by
  apply (edges.repairEscapes_none_iff start goals candidates cost budget).mpr
  intro rows sub cheap ok
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ h
  have region : Internal.regionFrom edges edges.index start = edges.reachableStates start :=
    edges.reachableStatesIndexed_eq start
  simp [blockedEscapes,blockedWith,region] at hs
  obtain ⟨path,hit⟩ := (edges.mem_reachableStates start s).mp hs.1
  obtain ⟨rest,t,goal,run⟩ := ok path s (edges.follow_append_rows rows hit)
  rw [follow_append,edges.follow_append_rows rows hit] at run
  have escape := ((edges ++ rows).path_iff_follow s t).mpr ⟨rest,run⟩
  have stuck := (Network.mem_cannotReach _ _ (edges.closed_possible start
      (candidates.filter (eligible cost budget edges.index)))
    goals s).mp hs.2
  exact stuck.2 ⟨t,goal,edges.possible_path candidates cost budget sub cheap escape⟩

-- The original binding wins regardless of where the proposal occurs.
omit [Hashable S] [Hashable A] in
private theorem ignore_bound (e : Edge S A) (bound : edges.step e.source e.action ≠ none)
    (before after : Transitions S A) :
    (edges ++ (before ++ e :: after)).step = (edges ++ (before ++ after)).step := by
  funext s a
  simp only [step_append]
  cases old : edges.step s a with
  | some t => rfl
  | none =>
    have miss : ¬ (e.source = s ∧ e.action = a) := by
      rintro ⟨rfl,rfl⟩
      contradiction
    have skip : step (e :: after) s a = after.step s a := by
      simp [step,miss]
    rw [skip]

private theorem drop_ineligible (e : Edge S A)
    (skip : eligible cost budget edges.index e = false) (cheap : cost e ≤ budget)
    (before after : Transitions S A)
    (ok : ((edges ++ (before ++ e :: after)).audit [] start goals).stranded.isEmpty) :
    ((edges ++ (before ++ after)).audit [] start goals).stranded.isEmpty := by
  have bound : edges.step e.source e.action ≠ none := by
    intro h
    simp [eligible,h,cheap] at skip
  rw [List.isEmpty_iff,stranded_eq_nil_iff_follow] at ok ⊢
  unfold follow at ok ⊢
  rw [edges.ignore_bound e bound before after] at ok
  exact ok

/-- Return an empty repair if the original table works. Otherwise reject
blocked states and search only individually affordable proposals for inputs
unbound in the original table. Keep competing proposals in their original order.
Ties and the inclusive cost bound match `repairEscapes?`. -/
def repairEscapesIndexed? : Option (Transitions S A) :=
  if (edges.auditIndexed [] start goals).stranded.isEmpty then some [] else
  let idx := edges.index
  let extra := candidates.filter (eligible cost budget idx)
  if (edges.blockedWith start goals extra idx).isEmpty then
    SublistCost.cheapest? cost extra
      (fun rows => !rows.isEmpty && ((edges ++ rows).auditIndexed [] start goals).stranded.isEmpty) budget
  else none

@[simp] theorem repairEscapesIndexed_eq :
    edges.repairEscapesIndexed? start goals candidates cost budget =
      edges.repairEscapes? start goals candidates cost budget := by
  unfold repairEscapesIndexed?
  split
  · rename_i clean
    rw [auditIndexed_eq,List.isEmpty_iff,stranded_eq_nil_iff_follow] at clean
    exact ((edges.repairEscapes_empty_iff start goals candidates cost budget).mpr clean).symm
  rename_i failed
  dsimp only
  split
  · have skipEmpty :
        (fun rows : Transitions S A =>
          !rows.isEmpty && ((edges ++ rows).auditIndexed [] start goals).stranded.isEmpty) =
        (fun rows => ((edges ++ rows).audit [] start goals).stranded.isEmpty) := by
      funext rows
      cases rows <;> simp [← auditIndexed_eq,failed]
    rw [skipEmpty]
    rw [SublistCost.cheapest_filter cost candidates _ budget _ (fun e _ =>
      edges.drop_ineligible start goals cost budget e)]
    unfold repairEscapes?
    split
    · rename_i no
      have spec := SublistCost.cheapest_spec cost candidates
        (fun rows => ((edges ++ rows).audit [] start goals).stranded.isEmpty) budget
      split at spec
      · assumption
      · rename_i rows result
        have ok := ((edges ++ rows).stranded_eq_nil_iff_follow [] start goals).mp
          (List.isEmpty_iff.mp spec.2.1)
        obtain ⟨xs,t,goal,hit⟩ := ok [] start rfl
        have sub := (List.Sublist.append (List.Sublist.refl edges) spec.1).subset
        simp [hasGoalCandidate_of_follow _ sub hit goal] at no
    · rfl
  · rename_i blocked
    exact (edges.blockedEscapes_sound start goals candidates cost budget
      (by simpa only [blockedEscapes,List.isEmpty_iff] using blocked)).symm

end Gamelib.Transitions
