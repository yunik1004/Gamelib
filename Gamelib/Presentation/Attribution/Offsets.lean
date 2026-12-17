import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Feedback.Plan

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

/-- Inclusive bounds on target time minus source time, in the trace's time unit. -/
structure Offset where
  source : Nat
  target : Nat
  lag : Interval Int

def Offset.valid (size : Nat) (o : Offset) : Bool :=
  o.source < size && o.target < size && o.source != o.target

def Offset.allows (o : Offset) (a b : Nat) (ta tb : Nat) : Bool :=
  if a == o.source && b == o.target then decide (o.lag.contains ((tb : Int) - ta))
  else if b == o.source && a == o.target then decide (o.lag.contains ((ta : Int) - tb))
  else true

/-- Constrain each pair of distinct rule indices to start at most `ticks`
apart. Repeated indices add no constraints. -/
def Offset.group (indices : List Nat) (ticks : Nat) : List Offset :=
  let ids := indices.eraseDups
  ids.flatMap fun i =>
    (ids.filter (i < ·)).map fun j =>
      ⟨i,j,⟨-(ticks : Int),ticks,by omega⟩⟩

theorem Offset.group_allows_iff (indices : List Nat) (ticks a b ta tb : Nat) :
    ((group indices ticks).all fun o => o.allows a b ta tb) ↔
      (a ∈ indices → b ∈ indices → a ≠ b → ta ≤ tb + ticks ∧ tb ≤ ta + ticks) := by
  simp only [group,List.all_eq_true,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_eraseDups,decide_eq_true_eq]
  constructor
  · intro ok ha hb ne
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · have h := ok _ ⟨a,ha,b,⟨hb,lt⟩,rfl⟩
      simp [allows,Interval.contains] at h
      omega
    · have h := ok _ ⟨b,hb,a,⟨ha,gt⟩,rfl⟩
      simp [allows,Interval.contains,ne] at h
      omega
  · rintro ok _ ⟨i,hi,j,⟨hj,lt⟩,rfl⟩
    unfold allows
    split
    · rename_i h
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      have := ok hi hj (by omega)
      simp [Interval.contains]
      omega
    split
    · rename_i h
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      have := ok hj hi (by omega)
      simp [Interval.contains]
      omega
    · rfl

theorem Offset.group_valid {indices : List Nat} {size : Nat}
    (inside : ∀ i ∈ indices, i < size) (ticks : Nat) :
    ∀ o ∈ group indices ticks, o.valid size := by
  simp only [group,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_eraseDups,
    decide_eq_true_eq]
  rintro _ ⟨i,hi,j,⟨hj,lt⟩,rfl⟩
  simp [valid,inside i hi,inside j hj,Nat.ne_of_lt lt]

section Directed
omit [DecidableEq E] [DecidableEq C] [DecidableEq I]
variable (lag : CueRule E C I → CueRule E C I → Option (Interval Int))

/-- Generate signed time bounds for ordered pairs of distinct rules.
Returning bounds in both directions requires both to hold. -/
def offsetsBy : List Offset :=
  let rules := plan.rules.zipIdx
  rules.flatMap fun (r,i) => rules.filterMap fun (s,j) =>
    if i = j then none else (lag r s).map fun range => ⟨i,j,range⟩

theorem mem_offsetsBy (o : Offset) :
    o ∈ plan.offsetsBy lag ↔ o.source ≠ o.target ∧
      ∃ r s, plan.rules[o.source]? = some r ∧ plan.rules[o.target]? = some s ∧
        lag r s = some o.lag := by
  obtain ⟨i,j,w⟩ := o
  simp only [offsetsBy,List.mem_flatMap,Prod.exists,List.mem_zipIdx_iff_getElem?,
    List.mem_filterMap]
  constructor
  · rintro ⟨r,a,ha,s,b,hb,h⟩
    split at h
    · contradiction
    obtain ⟨range,hr,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ⟨by assumption,r,s,ha,hb,hr⟩
  · rintro ⟨ne,r,s,ha,hb,h⟩
    exact ⟨r,i,ha,s,j,hb,by simp [ne,h]⟩

theorem offsetsBy_valid : ∀ o ∈ plan.offsetsBy lag, o.valid plan.rules.length := by
  intro o mem
  obtain ⟨ne,_,_,ha,hb,_⟩ := (plan.mem_offsetsBy lag o).mp mem
  simp [Offset.valid,ne,(List.getElem?_eq_some_iff.mp ha).choose,
    (List.getElem?_eq_some_iff.mp hb).choose]

theorem offsetsBy_allows_iff (a b ta tb : Nat) :
    ((plan.offsetsBy lag).all fun o => o.allows a b ta tb) ↔
      ∀ r s, plan.rules[a]? = some r → plan.rules[b]? = some s → a ≠ b →
        (∀ w, lag r s = some w → w.contains ((tb : Int) - ta)) ∧
        (∀ w, lag s r = some w → w.contains ((ta : Int) - tb)) := by
  rw [List.all_eq_true]
  constructor
  · intro ok r s ha hb ne
    constructor
    · intro w h
      have hit := ok ⟨a,b,w⟩ ((plan.mem_offsetsBy lag _).mpr ⟨ne,r,s,ha,hb,h⟩)
      simpa [Offset.allows] using hit
    · intro w h
      have hit := ok ⟨b,a,w⟩ ((plan.mem_offsetsBy lag _).mpr ⟨Ne.symm ne,s,r,hb,ha,h⟩)
      simpa [Offset.allows,ne] using hit
  · intro ok o mem
    obtain ⟨ne,r,s,ha,hb,h⟩ := (plan.mem_offsetsBy lag o).mp mem
    unfold Offset.allows
    split
    · rename_i eq
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact decide_eq_true ((ok r s ha hb ne).1 _ h)
    split
    · rename_i eq
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact decide_eq_true ((ok s r hb ha (Ne.symm ne)).2 _ h)
    · rfl

end Directed

/-- Apply channel timing rules separately to each trigger ID. -/
def triggerOffsets (lag : C → C → Option (Interval Int)) :=
  plan.offsetsBy fun r s =>
    if r.trigger.event = s.trigger.event then lag r.channel s.channel else none

omit [DecidableEq C] [DecidableEq I] in
theorem triggerOffsets_allows_iff (lag : C → C → Option (Interval Int)) (a b ta tb : Nat) :
    ((plan.triggerOffsets lag).all fun o => o.allows a b ta tb) ↔
      ∀ r s, plan.rules[a]? = some r → plan.rules[b]? = some s → a ≠ b →
        r.trigger.event = s.trigger.event →
        (∀ w, lag r.channel s.channel = some w → w.contains ((tb : Int) - ta)) ∧
        (∀ w, lag s.channel r.channel = some w → w.contains ((ta : Int) - tb)) := by
  rw [triggerOffsets,offsetsBy_allows_iff]
  constructor
  · intro ok r s ha hb ne same
    simpa only [same,ite_true] using ok r s ha hb ne
  · intro ok r s ha hb ne
    by_cases same : r.trigger.event = s.trigger.event
    · simpa only [same,ite_true] using ok r s ha hb ne same
    · simp [same,Ne.symm same]

/-- Allow the target to arrive earlier or later relative to the source. -/
def Offset.extend (early late : Nat) (o : Offset) : Offset :=
  { o with lag := ⟨o.lag.first - early,o.lag.last + late,by have := o.lag.ordered; omega⟩ }

/-- Expand both endpoints by the same number of ticks. -/
def Offset.widen (ticks : Nat) (o : Offset) : Offset := o.extend ticks ticks

/-- Starting a slack search with a zero-width group minimizes the largest
time difference between cues assigned to distinct selected rules. -/
theorem Offset.widen_group_zero (indices : List Nat) (ticks : Nat) :
    ((group indices 0).map (widen ticks)) = group indices ticks := by
  simp [group,List.map_flatMap,Function.comp_def,widen,extend]

section Groups
variable {K : Type} [DecidableEq K] (key : CueRule E C I → Option K)
omit [DecidableEq E] [DecidableEq C] [DecidableEq I]

private def indicesFor (k : K) :=
  plan.rules.zipIdx.filterMap fun (rule,i) => if key rule = some k then some i else none

private theorem mem_indicesFor (k : K) (i : Nat) :
    i ∈ plan.indicesFor key k ↔ ∃ r, plan.rules[i]? = some r ∧ key r = some k := by
  simp only [indicesFor,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨r,j,atIndex,h⟩
    split at h
    · cases h
      exact ⟨r,atIndex,by assumption⟩
    · contradiction
  · rintro ⟨r,h,hit⟩
    exact ⟨r,i,h,by simp [hit]⟩

/-- Apply a separate timing bound within each selected group. Rules mapped to
`none` still participate in assignment but add no pairwise constraints. -/
def groupOffsets (ticks : Nat) : List Offset :=
  (plan.rules.filterMap key).eraseDups.flatMap fun k =>
    Offset.group (plan.indicesFor key k) ticks

theorem groupOffsets_valid (ticks : Nat) :
    ∀ o ∈ plan.groupOffsets key ticks, o.valid plan.rules.length := by
  intro o mem
  obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp mem
  apply Offset.group_valid _ ticks o hit
  intro i h
  obtain ⟨_,found,_⟩ := (plan.mem_indicesFor key k i).mp h
  exact (List.getElem?_eq_some_iff.mp found).choose

theorem groupOffsets_allows_iff (ticks a b ta tb : Nat) :
    ((plan.groupOffsets key ticks).all fun o => o.allows a b ta tb) ↔
      ∀ r s k, plan.rules[a]? = some r → plan.rules[b]? = some s →
        key r = some k → key s = some k → a ≠ b →
        ta ≤ tb + ticks ∧ tb ≤ ta + ticks := by
  simp only [groupOffsets,List.all_flatMap,List.all_eq_true,List.mem_eraseDups]
  constructor
  · intro ok r s k ha hb ka kb
    have mem := List.mem_filterMap.mpr ⟨r,List.mem_of_getElem? ha,ka⟩
    exact (Offset.group_allows_iff _ _ _ _ _ _).mp (List.all_eq_true.mpr (ok k mem))
      ((plan.mem_indicesFor key k a).mpr ⟨r,ha,ka⟩)
      ((plan.mem_indicesFor key k b).mpr ⟨s,hb,kb⟩)
  · intro ok k _
    apply List.all_eq_true.mp
    apply (Offset.group_allows_iff _ _ _ _ _ _).mpr
    intro ha hb
    obtain ⟨r,ra,ka⟩ := (plan.mem_indicesFor key k a).mp ha
    obtain ⟨s,sb,kb⟩ := (plan.mem_indicesFor key k b).mp hb
    exact ok r s k ra sb ka kb

theorem widen_groupOffsets_zero (ticks : Nat) :
    (plan.groupOffsets key 0).map (Offset.widen ticks) = plan.groupOffsets key ticks := by
  simp only [groupOffsets,List.map_flatMap,Offset.widen_group_zero]

end Groups

end Gamelib.CuePlan
