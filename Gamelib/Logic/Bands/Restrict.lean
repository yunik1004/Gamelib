import Gamelib.Logic.Bands.Restrict.Basic
import Gamelib.Logic.Bands.Indexed
import Gamelib.Core.Grouping.Memo

/-! Reuse a successful range check when restricting candidate settings. -/

namespace Gamelib.Band.Internal

variable {K R O : Type} [DecidableEq K] [Hashable K] (required : List (K × Band R))

/-- Intersect optional rows with a shared table of required ranges. -/
def restrictTable (table : Std.HashMap K (Band Unit)) : Memoized (K × Band O) (K × Band O) :=
  ⟨fun p => (p.1,p.2.intersect (table.getD p.1 ⟨"",0,none,()⟩))⟩

/-- Reuse the intersections produced by a successful feasibility check. -/
@[noinline] def restrictRanges (ranges : List (K × Band Unit)) :
    Memoized (K × Band O) (K × Band O) :=
  restrictTable (firstByKey Prod.fst Prod.snd ranges)

private theorem lookup_ranges (keys : List K) (f : K → Band Unit) (k : K) :
    (firstByKey Prod.fst Prod.snd (keys.map fun j => (j,f j)))[k]? =
      if k ∈ keys then some (f k) else none := by
  rw [firstByKey_lookup]
  induction keys with
  | nil => simp
  | cons j rest ih =>
    by_cases eq : j = k
    · subst j
      simp
    · simp only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm eq),ih]
      simp [Ne.symm eq]

theorem restrictRanges_eq {ranges} (h : feasibleRangesIndexed required = .ok ranges) :
    restrictRanges (O := O) ranges = restrictBy required := by
  rw [feasibleRangesIndexed_eq,feasibleRanges,collectRanges_eq] at h
  split at h
  · contradiction
  cases h
  apply congrArg Memoized.mk
  funext p
  have lookup : (groupValuesByKey Prod.fst Prod.snd required).getD p.1 [] =
      atKey required p.1 := groupValuesByKey_snd required p.1
  simp only [Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_map,
    lookup_ranges,List.mem_eraseDups]
  split
  · rw [← lookup,Std.HashMap.getD_eq_getD_getElem?]
    cases (groupValuesByKey Prod.fst Prod.snd required)[p.1]? <;> rfl
  · rename_i absent
    have empty : atKey required p.1 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r hr
      exact absent (List.mem_map_of_mem (f := Prod.fst) ((mem_atKey _ _ _).mp hr))
    rw [empty,Std.HashMap.getD_eq_getD_getElem?] at lookup
    cases eq : (groupValuesByKey Prod.fst Prod.snd required)[p.1]? with
    | none => rfl
    | some rows =>
      rw [eq] at lookup
      change rows = [] at lookup
      subst rows
      rfl

end Gamelib.Band.Internal
