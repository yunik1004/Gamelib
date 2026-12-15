import Gamelib.Simulation.Exchange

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

variable (bag : StackBag K)

private def check (items : List (K × Nat)) : Except (Fault K) Nat :=
  match items.find? (fun x => bag.limit x.1 == 0) with
  | some x => .error (.excluded x.1)
  | none =>
    let needed := (items.map fun x => stacks (bag.limit x.1) x.2).sum
    if needed ≤ bag.slots then .ok needed else .error (.full needed bag.slots)

/-- Minimum occupancy after merging, or the first excluded kind or slot deficit. -/
def occupancy (items : List (K × Nat)) := bag.check (pack items)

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
