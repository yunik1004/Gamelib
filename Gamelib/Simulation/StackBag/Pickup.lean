import Gamelib.Simulation.StackBag

/-! Accept as much of a single-kind pickup as a valid stack inventory can hold. -/

namespace Gamelib.StackBag
variable {K : Type} [DecidableEq K] (bag : StackBag K) (items : List (K × Nat)) (k : K)

private def otherSlots :=
  (((pack items).filter (fun x => x.1 != k)).map
    (fun x => stacks (bag.limit x.1) x.2)).sum

/-- Additional units of one kind that fit after merging partial stacks.
An excluded pickup has zero room. An invalid opening inventory reports
the same fault as `occupancy`, even for an empty offer. -/
def roomFor : Except (Fault K) Nat := do
  let used ← bag.occupancy items
  let held := Exchange.amount items k
  return (bag.slots - used + stacks (bag.limit k) held) * bag.limit k - held

private theorem partition :
    stacks (bag.limit k) (Exchange.amount items k) + bag.otherSlots items k =
      ((pack items).map fun x => stacks (bag.limit x.1) x.2).sum := by
  unfold otherSlots
  rw [← pack_count items]
  have nd := pack_nodup items
  generalize pack items = rows at *
  induction rows with
  | nil => simp [Exchange.amount,stacks]
  | cons row tail ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    specialize ih nd.2
    by_cases eq : row.1 = k
    · have all : ∀ x ∈ tail, x.1 ≠ k := by
        intro x mem h
        exact nd.1 (List.mem_map.mpr ⟨x,mem,h.trans eq.symm⟩)
      have no : tail.filter (fun x => x.1 == k) = [] := by
        simpa [List.filter_eq_nil_iff] using all
      have yes : tail.filter (fun x => x.1 != k) = tail := by
        simpa [List.filter_eq_self] using all
      simp [eq,Exchange.amount,no,yes]
    · simp [eq,Exchange.amount] at ih ⊢
      omega

theorem roomFor_error_iff (fault : Fault K) :
    bag.roomFor items k = .error fault ↔ bag.occupancy items = .error fault := by
  cases h : bag.occupancy items <;> simp [roomFor,h,Bind.bind,Except.bind,pure,Except.pure]

/-- In a valid bag, prepending a row succeeds exactly up to the reported room. -/
theorem occupancy_cons_iff {room : Nat} (ok : bag.roomFor items k = .ok room) (n : Nat) :
    (∃ used, bag.occupancy ((k,n) :: items) = .ok used) ↔ n ≤ room := by
  cases opening : bag.occupancy items with
  | error fault => rw [(bag.roomFor_error_iff items k fault).mpr opening] at ok; contradiction
  | ok used =>
    simp only [roomFor,opening,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
    subst room
    obtain ⟨pos,eq,fits⟩ := (bag.occupancy_ok_iff items used).mp opening
    have part := bag.partition items k
    rw [eq] at part
    have bound : bag.otherSlots items k ≤ bag.slots := by omega
    rw [show bag.slots - used + stacks (bag.limit k) (Exchange.amount items k) =
      bag.slots - bag.otherSlots items k by omega]
    have valid : ∀ row ∈ (pack items).filter (fun x => x.1 != k), 0 < bag.limit row.1 :=
      fun row h => pos row (List.mem_filter.mp h).1
    have present (nz : 0 < Exchange.amount items k) : 0 < bag.limit k := by
      apply Classical.byContradiction
      intro bad
      have zero := Exchange.amount_absent (k := k) (entries := pack items) (by
        intro x hx he
        exact bad (he ▸ pos x hx))
      rw [pack_count] at zero
      omega
    simp only [occupancy_ok_iff,pack_cons]
    split
    · rename_i positive
      simp only [List.forall_mem_cons,List.map_cons,List.sum_cons]
      change (∃ u, (0 < bag.limit k ∧ _) ∧
        stacks (bag.limit k) (n + Exchange.amount items k) + bag.otherSlots items k = u ∧
        u ≤ bag.slots) ↔ _
      constructor
      · rintro ⟨u,⟨allow,_⟩,eq,le⟩
        have enough := (stacks_le_iff allow (n + Exchange.amount items k)
          (bag.slots - bag.otherSlots items k)).mp (by omega)
        omega
      · intro fitsNew
        have allow : 0 < bag.limit k := by
          apply Classical.byContradiction
          intro h
          have zero : bag.limit k = 0 := by omega
          rw [zero,Nat.mul_zero] at fitsNew
          exact h (present (by omega))
        refine ⟨_,⟨allow,valid⟩,rfl,?_⟩
        have current := (stacks_le_iff allow (Exchange.amount items k)
          (bag.slots - bag.otherSlots items k)).mp (by omega)
        have enough := (stacks_le_iff allow (n + Exchange.amount items k)
          (bag.slots - bag.otherSlots items k)).mpr (by omega)
        omega
    · exact iff_of_true ⟨_,valid,rfl,bound⟩ (by omega)

/-- A valid bag has a unique largest pickup, including when only zero fits. -/
theorem roomFor_spec (room : Nat) :
    bag.roomFor items k = .ok room ↔
      (∃ used, bag.occupancy items = .ok used) ∧
      ∀ n, (∃ used, bag.occupancy ((k,n) :: items) = .ok used) ↔ n ≤ room := by
  cases h : bag.roomFor items k with
  | error fault =>
    rw [(bag.roomFor_error_iff items k fault).mp h]
    simp
  | ok r =>
    have opened : ∃ used, bag.occupancy items = .ok used := by
      cases init : bag.occupancy items with
      | ok n => exact ⟨n,rfl⟩
      | error f => rw [(bag.roomFor_error_iff items k f).mpr init] at h; contradiction
    rw [and_iff_right opened,Except.ok.injEq]
    simp only [bag.occupancy_cons_iff items k h]
    exact ⟨fun eq => by simp [eq], fun le =>
      Nat.le_antisymm ((le r).mp (Nat.le_refl _)) ((le room).mpr (Nat.le_refl _))⟩

/-- Units transferred to the bag and units remaining at the source. -/
structure Pickup where
  accepted : Nat
  leftover : Nat
  deriving Repr, DecidableEq

/-- Take the largest part of an offer that fits. A full bag returns the
whole offer as leftover unless the kind has space in a partial stack. -/
def pickup (offered : Nat) : Except (Fault K) Pickup := do
  let room ← bag.roomFor items k
  return ⟨min room offered, offered - room⟩

theorem pickup_error_iff (offered : Nat) (fault : Fault K) :
    bag.pickup items k offered = .error fault ↔ bag.occupancy items = .error fault := by
  rw [← bag.roomFor_error_iff items k fault]
  cases h : bag.roomFor items k <;> simp [pickup,h,Bind.bind,Except.bind,pure,Except.pure]

/-- The result conserves the offer, fits the inventory and maximizes the
accepted count among all quantities available at the source. -/
theorem pickup_spec {offered : Nat} {p : Pickup} (ok : bag.pickup items k offered = .ok p) :
    p.accepted + p.leftover = offered ∧
    (∃ used, bag.occupancy ((k,p.accepted) :: items) = .ok used) ∧
    ∀ n ≤ offered, (∃ used, bag.occupancy ((k,n) :: items) = .ok used) → n ≤ p.accepted := by
  cases h : bag.roomFor items k with
  | error f => simp [pickup,h,Bind.bind,Except.bind] at ok
  | ok room =>
    simp only [pickup,h,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
    subst p
    simp only [bag.occupancy_cons_iff items k h]
    exact ⟨by omega, Nat.min_le_left _ _, fun _ available fits => Nat.le_min.mpr ⟨fits,available⟩⟩

private theorem packed_rows (xs : List (K × Nat)) :
    pack xs = (((xs.map Prod.fst).eraseDups.filter fun j => 0 < Exchange.amount xs j).map
      fun j => (j, Exchange.amount xs j)) := rfl

/-- Packed rows always carry at least one unit. -/
theorem pack_positive (xs : List (K × Nat)) : ∀ row ∈ pack xs, 0 < row.2 := by
  rw [packed_rows]
  intro row mem
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
  exact of_decide_eq_true (List.mem_filter.mp h).2

private theorem packed_ids (xs : List (K × Nat)) :
    (pack xs).map Prod.fst = (xs.map Prod.fst).eraseDups.filter
      fun j => 0 < Exchange.amount xs j := by
  simp only [packed_rows,List.map_map,Function.comp_def,List.map_id_fun',id_eq]

private theorem packed_unique (xs : List (K × Nat)) :
    ((pack xs).map Prod.fst).eraseDups = (pack xs).map Prod.fst := by
  have nd := pack_nodup xs
  generalize (pack xs).map Prod.fst = keys at *
  induction keys with
  | nil => rfl
  | cons j ks ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    rw [List.eraseDups_cons,List.filter_eq_self.mpr _,ih rest]
    intro b mem
    have ne : b ≠ j := by rintro rfl; contradiction
    simp [ne]

private theorem positive_count (xs : List (K × Nat)) (clean : ∀ row ∈ xs, 0 < row.2)
    (j : K) (mem : j ∈ xs.map Prod.fst) : 0 < Exchange.amount xs j := by
  induction xs with
  | nil => simp at mem
  | cons row rest ih =>
    simp only [List.map_cons,List.mem_cons] at mem
    by_cases eq : row.1 = j
    · have pos := clean row (by simp)
      simp [Exchange.amount,eq]
      omega
    · have h := ih (fun r m => clean r (by simp [m])) (mem.resolve_left (Ne.symm eq))
      simpa [Exchange.amount,eq] using h

/-- Packing before appending preserves first-occurrence order if every opening
row is positive. A zero row could otherwise reserve a position for the pickup. -/
theorem pack_append_positive (xs : List (K × Nat)) (k : K) (n : Nat)
    (clean : ∀ row ∈ xs, 0 < row.2) :
    pack (pack xs ++ [(k,n)]) = pack (xs ++ [(k,n)]) := by
  have ids : (pack xs).map Prod.fst = (xs.map Prod.fst).eraseDups := by
    rw [packed_ids,List.filter_eq_self.mpr _]
    intro j mem
    exact decide_eq_true (positive_count xs clean j (List.mem_eraseDups.mp mem))
  have counts : Exchange.amount (pack xs ++ [(k,n)]) = Exchange.amount (xs ++ [(k,n)]) := by
    funext j
    have h := congrFun (pack_count xs) j
    simp [Exchange.amount] at h ⊢
    rw [h]
  rw [packed_rows,packed_rows (xs ++ _),counts]
  simp only [List.map_append,List.eraseDups_append,packed_unique,List.removeAll]
  by_cases mem : k ∈ xs.map Prod.fst
  · have yes := List.mem_eraseDups.mpr mem
    simp [ids,mem,yes]
  · have no := mt List.mem_eraseDups.mp mem
    simp [ids,mem,no]

theorem pack_idempotent (xs : List (K × Nat)) : pack (pack xs) = pack xs := by
  rw [packed_rows (pack xs),packed_unique,packed_ids,pack_count]
  simp [List.filter_filter,packed_rows]

/-- Appending an empty pickup to a packed inventory leaves every row in place. -/
theorem pack_append_zero (xs : List (K × Nat)) (k : K) :
    pack (pack xs ++ [(k,0)]) = pack xs := by
  have append (ys : List (K × Nat)) : pack (ys ++ [(k,0)]) = pack ys := by
    induction ys with
    | nil => simp [packed_rows,Exchange.amount]
    | cons row ys ih =>
      obtain ⟨a,b⟩ := row
      simp only [List.cons_append,pack_cons,ih]
      by_cases eq : k = a <;> simp [Exchange.amount,eq] <;> rfl
  rw [append,pack_idempotent]

/-- Equal stock totals give the same successful occupancy, even if the
input order and the split across rows differ. Error order can differ. -/
theorem occupancy_ok_congr {xs ys : List (K × Nat)}
    (counts : Exchange.amount xs = Exchange.amount ys) (used : Nat) :
    bag.occupancy xs = .ok used ↔ bag.occupancy ys = .ok used := by
  have perm := pack_perm_of_amount_eq counts
  rw [occupancy_ok_iff,occupancy_ok_iff,(perm.map (fun row => stacks (bag.limit row.1) row.2)).sum_nat]
  simp only [perm.mem_iff]

/-- Apply the largest pickup that fits and return the packed inventory and
the transfer report. Keep first-occurrence order, including any zero rows
in the opening input that become positive. A new kind goes last.
An invalid opening inventory returns its fault without an updated bag. -/
def applyPickup (offered : Nat) : Except (Fault K) (List (K × Nat) × Pickup) := do
  let p ← bag.pickup items k offered
  return (pack (items ++ [(k,p.accepted)]),p)

section Indexed
variable [Hashable K]

/-- Count free space for a pickup using indexed occupancy. Invalid opening rows
produce the same fault as `roomFor`, even when the picked kind is excluded. -/
def roomForIndexed : Except (Fault K) Nat := do
  let used ← bag.occupancyIndexed items
  let held := Exchange.amount items k
  return (bag.slots - used + stacks (bag.limit k) held) * bag.limit k - held

@[simp] theorem roomForIndexed_eq : bag.roomForIndexed items k = bag.roomFor items k := by
  rw [roomForIndexed,occupancyIndexed_eq,roomFor]

/-- Split the offer into accepted and leftover units using indexed occupancy. -/
def pickupIndexed (offered : Nat) : Except (Fault K) Pickup := do
  let room ← bag.roomForIndexed items k
  return ⟨min room offered, offered - room⟩

@[simp] theorem pickupIndexed_eq (offered : Nat) :
    bag.pickupIndexed items k offered = bag.pickup items k offered := by
  rw [pickupIndexed,roomForIndexed_eq,pickup]

/-- Pack the updated inventory by key. A zero row in the input reserves its
kind's position if the pickup gives it a positive count. -/
def applyPickupIndexed (offered : Nat) : Except (Fault K) (List (K × Nat) × Pickup) := do
  let p ← bag.pickupIndexed items k offered
  return (packIndexed (items ++ [(k,p.accepted)]),p)

@[simp] theorem applyPickupIndexed_eq (offered : Nat) :
    bag.applyPickupIndexed items k offered = bag.applyPickup items k offered := by
  simp only [applyPickupIndexed,pickupIndexed_eq,packIndexed_eq,applyPickup]

end Indexed

theorem applyPickup_error_iff (offered : Nat) (fault : Fault K) :
    bag.applyPickup items k offered = .error fault ↔ bag.occupancy items = .error fault := by
  rw [← bag.pickup_error_iff items k offered fault]
  cases h : bag.pickup items k offered <;> simp [applyPickup,h,Bind.bind,Except.bind,pure,Except.pure]

variable {offered : Nat} {out : List (K × Nat)} {p : Pickup}

theorem applyPickup_spec :
    bag.applyPickup items k offered = .ok (out,p) ↔
      bag.pickup items k offered = .ok p ∧ out = pack (items ++ [(k,p.accepted)]) := by
  cases h : bag.pickup items k offered <;>
    simp [applyPickup,h,Bind.bind,Except.bind,pure,Except.pure] <;> grind

variable (ok : bag.applyPickup items k offered = .ok (out,p))
include ok

/-- Only the picked kind gains units. -/
theorem applyPickup_counts (j : K) :
    Exchange.amount out j = Exchange.amount items j + if j = k then p.accepted else 0 := by
  obtain ⟨_,rfl⟩ := (bag.applyPickup_spec items k).mp ok
  rw [pack_count]
  by_cases eq : j = k
  · simp [Exchange.amount,eq]
  · simp [Exchange.amount,eq,Ne.symm eq]

/-- The returned rows have distinct kinds and pass the bag's capacity check. -/
theorem applyPickup_fits :
    (out.map Prod.fst).Nodup ∧ ∃ used, bag.occupancy out = .ok used := by
  obtain ⟨picked,packed⟩ := (bag.applyPickup_spec items k).mp ok
  obtain ⟨used,valid⟩ := (bag.pickup_spec items k picked).2.1
  have same : Exchange.amount out = Exchange.amount ((k,p.accepted) :: items) := by
    funext j
    rw [bag.applyPickup_counts items k ok j]
    by_cases eq : j = k
    · simp [Exchange.amount,eq,Nat.add_comm]
    · simp [Exchange.amount,eq,Ne.symm eq]
  exact ⟨packed.symm ▸ pack_nodup _,used,(bag.occupancy_ok_congr same used).mpr valid⟩

end Gamelib.StackBag
