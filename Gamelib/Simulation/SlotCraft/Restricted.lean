import Gamelib.Simulation.SlotCraft.Basic

/-! Spend and repack ingredients in a selected set of slots. -/

namespace Gamelib.SlotBag
variable {S K : Type} [DecidableEq S] [DecidableEq K] (bag : SlotBag S K)

/-- Keep the selected slots in declaration order with their original limits. -/
def restrict (allow : S → Bool) : SlotBag S K :=
  { bag with slots := bag.slots.filter allow }

/-- Spend and repack only in selected slots. Reject invalid locked cells.
Keep every other cell, including unlisted ones, unchanged. -/
def craftWithin (allow : S → Bool) (s : State S K) (e : Exchange K) :
    Option (State S K) := do
  if !(bag.restrict fun i => !allow i).valid s then none
  else
    let part := bag.restrict allow
    let t ← part.craft s e
    return fun i => if i ∈ part.slots then t i else s i

/-- A permitted result must pay from the selected slots alone. -/
def Permitted (allow : S → Bool) (s : State S K) (e : Exchange K) (t : State S K) : Prop :=
  bag.valid t ∧
  (∀ i, i ∉ (bag.restrict allow).slots → t i = s i) ∧
  e.settle (Exchange.amount ((bag.restrict allow).items s)) =
    some (Exchange.amount ((bag.restrict allow).items t))

theorem craftWithin_sound {allow : S → Bool} {s t : State S K} {e : Exchange K}
    (h : bag.craftWithin allow s e = some t) : bag.Permitted allow s e t := by
  unfold craftWithin at h
  split at h <;> try contradiction
  rename_i locked
  simp only [Bool.not_eq_true',Bool.not_eq_false] at locked
  obtain ⟨u,found,out⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj out
  obtain ⟨live,paid⟩ := (bag.restrict allow).craft_sound found
  refine ⟨List.all_eq_true.mpr fun i hi => ?_, fun i outside => ite_eq_right outside, ?_⟩
  · dsimp only
    by_cases active : i ∈ (bag.restrict allow).slots
    · rw [ite_eq_left active]
      exact List.all_eq_true.mp live i active
    · rw [ite_eq_right active]
      exact List.all_eq_true.mp locked i (by simp [restrict,hi] at active ⊢; exact active)
  · refine paid.trans (congrArg some (congrArg Exchange.amount ?_))
    apply filterMap_cells_congr
    intro i hi
    exact (ite_eq_left (List.mem_eraseDups.mp hi)).symm

theorem craftWithin_iff (allow : S → Bool) (s : State S K) (e : Exchange K) :
    (∃ t, bag.craftWithin allow s e = some t) ↔ ∃ t, bag.Permitted allow s e t := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,bag.craftWithin_sound h⟩
  · rintro ⟨t,valid,same,paid⟩
    have locked : (bag.restrict fun i => !allow i).valid s := by
      apply List.all_eq_true.mpr
      intro i hi
      obtain ⟨mem,off⟩ := List.mem_filter.mp hi
      rw [← same i (by simp [restrict,mem] at off ⊢; exact off)]
      exact List.all_eq_true.mp valid i mem
    have live : (bag.restrict allow).valid t :=
      List.all_eq_true.mpr fun i hi => List.all_eq_true.mp valid i (List.mem_filter.mp hi).1
    obtain ⟨u,found⟩ := ((bag.restrict allow).craft_iff s e).mpr ⟨t,live,paid⟩
    simp [craftWithin,locked,found]

theorem amount_partition (allow : S → Bool) (s : State S K) :
    Exchange.amount (bag.items s) = fun k =>
      Exchange.amount ((bag.restrict allow).items s) k +
      Exchange.amount ((bag.restrict fun i => !allow i).items s) k := by
  funext k
  have perm := (List.filter_append_perm allow bag.slots.eraseDups).filterMap s
  rw [List.filterMap_append,filter_eraseDups,filter_eraseDups] at perm
  have counts := ((perm.filter (fun x => x.1 == k)).map Prod.snd).sum_nat
  rw [List.filter_append,List.map_append,List.sum_append] at counts
  exact counts.symm

/-- Including protected items on both sides gives the same full-bag ledger. -/
theorem craftWithin_settle {allow : S → Bool} {s t : State S K} {e : Exchange K}
    (h : bag.craftWithin allow s e = some t) :
    e.settle (Exchange.amount (bag.items s)) = some (Exchange.amount (bag.items t)) := by
  obtain ⟨_,same,paid⟩ := bag.craftWithin_sound h
  let frozen := bag.restrict fun i => !allow i
  have stable : frozen.items t = frozen.items s := by
    apply filterMap_cells_congr
    intro i hi
    apply same
    simp [frozen,restrict] at hi ⊢
    exact fun _ => hi.2
  have single : Exchange.run (Exchange.amount ((bag.restrict allow).items s)) [e] =
      some (Exchange.amount ((bag.restrict allow).items t)) := by
    simp [Exchange.run,paid]
  have full := Exchange.run_add single (Exchange.amount (frozen.items s))
  rw [bag.amount_partition allow s,bag.amount_partition allow t,stable]
  simpa [Exchange.run] using full

end Gamelib.SlotBag
