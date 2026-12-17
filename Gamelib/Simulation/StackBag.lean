import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Grouping.Distinct
import Gamelib.Simulation.Exchange.Basic
import Gamelib.Simulation.Exchange.Indexed

namespace Gamelib

/-- Each slot holds one kind. A zero limit excludes that kind. -/
structure StackBag (K : Type) where
  slots : Nat
  limit : K → Nat

namespace StackBag
variable {K : Type}

/-- Slots for one allowed kind, rounded up without expanding the units. -/
def stacks (cap : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => n / cap + 1

theorem stacks_le_iff {cap : Nat} (pos : 0 < cap) (units slots : Nat) :
    stacks cap units ≤ slots ↔ units ≤ slots * cap := by
  cases units with
  | zero => simp [stacks]
  | succ n => exact Nat.div_lt_iff_lt_mul pos

inductive Fault (K : Type) where
  | unfunded
  | excluded (kind : K)
  | full (required available : Nat)
  deriving Repr, DecidableEq

variable [DecidableEq K]

private def rows (keys : List K) (s : Stock K) :=
  (keys.filter fun k => 0 < s k).map fun k => (k, s k)

private theorem rows_count (keys : List K) (nd : keys.Nodup) (s : Stock K) (k : K) :
    Exchange.amount (rows keys s) k = if k ∈ keys then s k else 0 := by
  induction keys with
  | nil => simp [rows, Exchange.amount]
  | cons a t ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    specialize ih rest
    unfold rows Exchange.amount at *
    by_cases eq : k = a
    · subst a
      by_cases pos : 0 < s k <;> simp [pos, fresh] at ih ⊢ <;> omega
    · by_cases pos : 0 < s a <;> simp [pos, eq, Ne.symm eq, ih]

/-- Merge repeated kinds, keeping the first occurrence and dropping empty rows. -/
def pack (items : List (K × Nat)) :=
  rows (items.map Prod.fst).eraseDups (Exchange.amount items)

theorem pack_count (items : List (K × Nat)) :
    Exchange.amount (pack items) = Exchange.amount items := by
  funext k
  rw [pack, rows_count _ (eraseDups_nodup _)]
  split
  · rfl
  · rename_i h
    simp only [List.mem_eraseDups, List.mem_map, not_exists, not_and] at h
    exact (Exchange.amount_absent h).symm

theorem pack_nodup (items : List (K × Nat)) : ((pack items).map Prod.fst).Nodup := by
  simp only [pack,rows,List.map_map,Function.comp_def,List.map_id_fun']
  exact List.Nodup.sublist List.filter_sublist (eraseDups_nodup _)

private theorem packed_keys (xs : List (K × Nat)) (j : K) :
    j ∈ (xs.map Prod.fst).eraseDups.filter (fun i => 0 < Exchange.amount xs i) ↔
      0 < Exchange.amount xs j := by
  simp only [List.mem_filter,List.mem_eraseDups,decide_eq_true_eq]
  refine ⟨And.right,fun pos => ⟨?_,pos⟩⟩
  apply Classical.byContradiction
  intro absent
  have zero : Exchange.amount xs j = 0 :=
    Exchange.amount_absent fun x mem eq => absent (List.mem_map.mpr ⟨x,mem,eq⟩)
  omega

/-- Two inventories with the same totals pack to the same rows up to order. -/
theorem pack_perm_of_amount_eq {xs ys : List (K × Nat)}
    (counts : Exchange.amount xs = Exchange.amount ys) :
    (pack xs).Perm (pack ys) := by
  let keys := fun rows : List (K × Nat) =>
    (rows.map Prod.fst).eraseDups.filter (fun i => 0 < Exchange.amount rows i)
  have unique (rows) : (keys rows).Nodup :=
    List.Nodup.sublist List.filter_sublist (eraseDups_nodup _)
  have perm := (List.perm_ext_iff_of_nodup (unique xs) (unique ys)).mpr
    (fun j => by unfold keys; rw [packed_keys,packed_keys,counts])
  change ((keys xs).map (fun i => (i,Exchange.amount xs i))).Perm
    ((keys ys).map (fun i => (i,Exchange.amount ys i)))
  rw [counts]
  exact perm.map _

/-- Placing a pickup first combines its count with the original stock of
that kind. The other packed rows retain their order. -/
theorem pack_cons (k : K) (n : Nat) (items : List (K × Nat)) :
    pack ((k,n) :: items) =
      let total := n + Exchange.amount items k
      let rest := (pack items).filter (fun row => row.1 != k)
      if 0 < total then (k,total) :: rest else rest := by
  have same (j : K) (ne : j ≠ k) :
      Exchange.amount ((k,n) :: items) j = Exchange.amount items j := by
    simp [Exchange.amount,Ne.symm ne]
  have head : Exchange.amount ((k,n) :: items) k = n + Exchange.amount items k := by
    simp [Exchange.amount]
  have tail :
      rows (((items.map Prod.fst).filter fun j => j != k).eraseDups)
        (Exchange.amount ((k,n) :: items)) =
      (pack items).filter (fun row => row.1 != k) := by
    rw [← filter_eraseDups]
    simp only [rows,pack,List.filter_map,Function.comp_def,List.filter_filter]
    rw [List.filter_congr (p := fun j => decide (0 < Exchange.amount ((k,n) :: items) j) && (j != k))
      (q := fun j => (j != k) && decide (0 < Exchange.amount items j))
      (by intro j _; by_cases eq : j = k <;> simp [eq,same, Bool.and_comm])]
    apply List.map_congr_left
    intro j h
    have ne : j ≠ k := by simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1
    rw [same j ne]
  rw [pack,List.map_cons,List.eraseDups_cons]
  dsimp only
  rw [← tail]
  simp [rows,head,List.filter_cons]
  split
  · rw [List.map_cons,head]
    rfl
  · rfl

variable (bag : StackBag K)

private def check (items : List (K × Nat)) : Except (Fault K) Nat :=
  match items.find? (fun x => bag.limit x.1 == 0) with
  | some x => .error (.excluded x.1)
  | none =>
    let needed := sumBy (fun x => stacks (bag.limit x.1) x.2) items
    if needed ≤ bag.slots then .ok needed else .error (.full needed bag.slots)

/-- Minimum occupancy after merging, or the first excluded kind or slot deficit. -/
def occupancy (items : List (K × Nat)) := bag.check (pack items)

/-- A successful occupancy check counts the stacks of all packed rows. -/
theorem occupancy_ok_iff (items : List (K × Nat)) (n : Nat) :
    bag.occupancy items = .ok n ↔
      (∀ row ∈ pack items, 0 < bag.limit row.1) ∧
      ((pack items).map (fun row => stacks (bag.limit row.1) row.2)).sum = n ∧ n ≤ bag.slots := by
  unfold occupancy check
  split
  · rename_i found
    have eq := List.find?_some found
    simp only [reduceCtorEq,false_iff]
    exact fun h => Nat.ne_of_gt (h.1 _ (List.mem_of_find?_eq_some found)) (eq_of_beq eq)
  · rename_i none
    have pos : ∀ row ∈ pack items, 0 < bag.limit row.1 := by
      intro row mem
      exact Nat.pos_of_ne_zero fun eq => List.find?_eq_none.mp none row mem (beq_iff_eq.mpr eq)
    rw [and_iff_right pos]
    dsimp only [sumBy]
    split
    · rename_i fits
      rw [Except.ok.injEq]
      exact ⟨fun eq => ⟨eq,eq ▸ fits⟩,And.left⟩
    · rename_i full
      exact ⟨by intro h; contradiction,fun h => (full (h.1.symm ▸ h.2)).elim⟩

/-- When only one kind gains units, replace its old stack count with the new one.
The two inventories may split and order rows differently. -/
theorem occupancy_update {xs ys : List (K × Nat)} {used next : Nat} (k : K) (n : Nat)
    (before : bag.occupancy xs = .ok used) (after : bag.occupancy ys = .ok next)
    (counts : ∀ j, Exchange.amount ys j = Exchange.amount xs j + if j = k then n else 0) :
    next = used - stacks (bag.limit k) (Exchange.amount xs k) +
      stacks (bag.limit k) (Exchange.amount xs k + n) := by
  let slots := fun row : K × Nat => stacks (bag.limit row.1) row.2
  let other := (((pack xs).filter fun row => row.1 != k).map slots).sum
  have split (zs : List (K × Nat)) (m total : Nat) (ok : bag.occupancy zs = .ok total)
      (eq : ∀ j, Exchange.amount zs j = Exchange.amount xs j + if j = k then m else 0) :
      total = stacks (bag.limit k) (Exchange.amount xs k + m) + other := by
    have same : Exchange.amount zs = Exchange.amount ((k,m) :: xs) := by
      funext j
      rw [eq]
      by_cases h : j = k
      · simp [Exchange.amount,h,Nat.add_comm]
      · simp [Exchange.amount,h,Ne.symm h]
    have sum := ((pack_perm_of_amount_eq same).map slots).sum_nat
    rw [← ((bag.occupancy_ok_iff zs total).mp ok).2.1]
    refine sum.trans ?_
    rw [pack_cons]
    dsimp only
    rw [Nat.add_comm m]
    split
    · rfl
    · rename_i zero
      rw [Nat.eq_zero_of_not_pos zero,stacks,Nat.zero_add]
  have start := split xs 0 used before (by intro j; simp)
  have finish := split ys n next after counts
  rw [Nat.add_zero] at start
  omega

/-- Check capacity after all costs and outputs. The opening bag may be over capacity. -/
def settle (items : List (K × Nat)) (e : Exchange K) :
    Except (Fault K) (List (K × Nat)) :=
  match e.settle (Exchange.amount items) with
  | none => .error .unfunded
  | some s =>
    let out := rows ((items ++ e.outputs).map Prod.fst).eraseDups s
    match bag.check out with
    | .error f => .error f
    | .ok _ => .ok out

section Indexed

variable [Hashable K]

/-- Sum quantities by kind in a hash map. Even a zero row reserves its kind's
position if a later row contributes units. Drop kinds whose final total is zero. -/
def packIndexed (items : List (K × Nat)) :=
  rows (distinctFirst (items.map Prod.fst)) (Exchange.readStock (fun _ => 0) (Exchange.indexAmounts items))

theorem packIndexed_eq (items : List (K × Nat)) : packIndexed items = pack items := by
  rw [packIndexed,distinctFirst_eq,Exchange.readStock_indexAmounts,pack]

/-- Check the indexed inventory in first-occurrence order, reporting the same
excluded kind or slot deficit as `occupancy`. -/
def occupancyIndexed (items : List (K × Nat)) := bag.check (packIndexed items)

theorem occupancyIndexed_eq (items : List (K × Nat)) :
    bag.occupancyIndexed items = bag.occupancy items := by
  rw [occupancyIndexed,packIndexed_eq,occupancy]

/-- Index the opening stock, debit costs and credit outputs before checking
capacity. New kinds follow all opening kinds in first-output order. -/
def settleIndexed (items : List (K × Nat)) (e : Exchange K) :
    Except (Fault K) (List (K × Nat)) :=
  match e.settleIndexed (Exchange.readStock (fun _ => 0) (Exchange.indexAmounts items)) with
  | none => .error .unfunded
  | some s =>
    let out := rows (distinctFirst ((items ++ e.outputs).map Prod.fst)) s
    match bag.check out with
    | .error f => .error f
    | .ok _ => .ok out

theorem settleIndexed_eq (items : List (K × Nat)) (e : Exchange K) :
    bag.settleIndexed items e = bag.settle items e := by
  simp only [settleIndexed,Exchange.settleIndexed_eq,Exchange.readStock_indexAmounts,
    distinctFirst_eq,settle]

end Indexed

private theorem rows_settled {items : List (K × Nat)} {e : Exchange K} {s : Stock K}
    (h : e.settle (Exchange.amount items) = some s) :
    Exchange.amount (rows ((items ++ e.outputs).map Prod.fst).eraseDups s) = s := by
  funext k
  rw [rows_count _ (eraseDups_nodup _)]
  split
  · rfl
  · rename_i absent
    simp only [List.mem_eraseDups, List.mem_map, List.mem_append, not_exists, not_and] at absent
    have bal := e.balance _ _ h k
    rw [Exchange.amount_absent (fun x hx => absent x (.inl hx)),
        Exchange.amount_absent (fun x hx => absent x (.inr hx))] at bal
    omega

theorem settle_counts {items out : List (K × Nat)} {e : Exchange K}
    (ok : bag.settle items e = .ok out) :
    e.settle (Exchange.amount items) = some (Exchange.amount out) := by
  unfold settle at ok
  split at ok
  · contradiction
  · rename_i h
    dsimp only at ok
    split at ok
    · contradiction
    · cases Except.ok.inj ok
      rw [rows_settled h]
      exact h

/-- A slot allocation for rows with one positive total per kind. -/
def FitsRows (items : List (K × Nat)) : Prop :=
  ∃ allocate : K → Nat,
    (items.map fun x => allocate x.1).sum ≤ bag.slots ∧
    ∀ x ∈ items, x.2 ≤ allocate x.1 * bag.limit x.1

omit [DecidableEq K] in
private theorem lower_bound (items : List (K × Nat)) (allocate : K → Nat)
    (pos : ∀ x ∈ items, 0 < bag.limit x.1)
    (enough : ∀ x ∈ items, x.2 ≤ allocate x.1 * bag.limit x.1) :
    (items.map fun x => stacks (bag.limit x.1) x.2).sum ≤
      (items.map fun x => allocate x.1).sum := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    simp only [List.forall_mem_cons] at pos enough
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add ((stacks_le_iff pos.1 _ _).mpr enough.1) (ih pos.2 enough.2)

omit [DecidableEq K] in
private theorem check_rows (keys : List K) (s : Stock K) :
    (∃ n, bag.check (rows keys s) = .ok n) ↔ bag.FitsRows (rows keys s) := by
  have mem (x : K × Nat) (hx : x ∈ rows keys s) : x.2 = s x.1 ∧ 0 < x.2 := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl, of_decide_eq_true (List.mem_filter.mp hk).2⟩
  unfold check
  cases h : (rows keys s).find? (fun x => bag.limit x.1 == 0) with
  | some x =>
    have hz := List.find?_some h
    have zero : bag.limit x.1 = 0 := eq_of_beq hz
    have hx := List.mem_of_find?_eq_some h
    simp only [reduceCtorEq, exists_const, false_iff]
    rintro ⟨f, _, hf⟩
    have le := hf x hx
    rw [zero, Nat.mul_zero] at le
    exact Nat.not_lt_of_ge le (mem x hx).2
  | none =>
    have pos (x : K × Nat) (hx : x ∈ rows keys s) : 0 < bag.limit x.1 :=
      Nat.pos_of_ne_zero (fun hz => List.find?_eq_none.mp h x hx (beq_iff_eq.mpr hz))
    dsimp only
    split
    · rename_i fits
      refine ⟨fun _ => ⟨fun k => stacks (bag.limit k) (s k), ?_, ?_⟩, fun _ => ⟨_,rfl⟩⟩
      · simpa [rows, List.map_map, Function.comp_def] using fits
      · intro x hx
        apply (stacks_le_iff (pos x hx) _ _).mp
        rw [(mem x hx).1]
        exact Nat.le_refl _
    · rename_i full
      simp only [reduceCtorEq, exists_const, false_iff]
      rintro ⟨f, hslots, hf⟩
      exact full (Nat.le_trans (bag.lower_bound _ f pos hf) hslots)

theorem occupancy_iff (items : List (K × Nat)) :
    (∃ n, bag.occupancy items = .ok n) ↔ bag.FitsRows (pack items) :=
  bag.check_rows _ _

theorem settle_fits {items out : List (K × Nat)} {e : Exchange K}
    (ok : bag.settle items e = .ok out) :
    (out.map Prod.fst).Nodup ∧ bag.FitsRows out := by
  unfold settle at ok
  split at ok
  · contradiction
  · dsimp only at ok
    split at ok
    · contradiction
    · rename_i checked
      cases Except.ok.inj ok
      refine ⟨?_, (bag.check_rows _ _).mp ⟨_, checked⟩⟩
      simp only [rows, List.map_map, Function.comp_def, List.map_id_fun']
      exact List.Nodup.sublist List.filter_sublist (eraseDups_nodup _)

end StackBag
end Gamelib
