import Gamelib.Simulation.SlotBag

namespace Gamelib.SlotBag
variable {S K : Type} [DecidableEq S] [DecidableEq K] (bag : SlotBag S K)

private def units (c : Cell K) (k : K) :=
  match c with
  | none => 0
  | some (j,n) => if j = k then n else 0

private def debit (need : Stock K) (c : Cell K) : Stock K :=
  fun k => need k - units c k

private def choices (i : S) (keys : List K) (need : Stock K) : List (Cell K) :=
  ((keys.filter fun k => 0 < need k && 0 < bag.limit i k).map fun k =>
    some (k, min (need k) (bag.limit i k))) ++ [none]

-- Each slot can contribute at most its largest stack limit in a group.
private def peak (i : S) (group : List K) :=
  group.foldr (fun k n => max (bag.limit i k) n) 0

private def groups (ids : List S) (keys : List K) (need : Stock K) :=
  let active := keys.filter fun k => 0 < need k
  active :: ((ids.map fun i => active.filter fun k => bag.limit i k == 0).eraseDups.filter
    fun group => !group.isEmpty && group.length < active.length)

private def sharedRoom (ids : List S) (keys : List K) (need : Stock K) :=
  (bag.groups ids keys need).all fun group =>
    (group.map need).sum ≤ (ids.map fun i => bag.peak i group).sum

private def possible (ids : List S) (keys : List K) (need : Stock K) : Bool :=
  (keys.filter fun k => 0 < need k).length ≤ ids.length &&
    keys.all fun k => need k ≤ (ids.map fun i => bag.limit i k).sum

-- Delay the group check until the first choice fails.
private def tryFirst {α β : Type} (xs : List α) (room : Unit → Bool)
    (f : α → Option β) : Option β :=
  match xs with
  | [] => none
  | x :: rest =>
    match f x with
    | some t => some t
    | none => if room () then rest.findSome? f else none

private theorem tryFirst_hit {α β : Type} {xs : List α} {room : Unit → Bool}
    {f : α → Option β} {t : β} (hit : tryFirst xs room f = some t) :
    xs.findSome? f = some t := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    cases h : f x <;> cases ok : room () <;> simp_all [tryFirst,List.findSome?]

private theorem tryFirst_eq {α β : Type} {room : Unit → Bool} (ok : room () = true)
    (xs : List α) (f : α → Option β) : tryFirst xs room f = xs.findSome? f := by
  cases xs with
  | nil => rfl
  | cons x rest => cases h : f x <;> simp [tryFirst,List.findSome?,h,ok]

private def fill (keys : List K) : List S → Stock K → Option (State S K)
  | [], need => if keys.all (fun k => need k == 0) then some (fun _ => none) else none
  | i :: ids, need =>
    if bag.possible (i :: ids) keys need then
      tryFirst (bag.choices i keys need) (fun _ => bag.sharedRoom (i :: ids) keys need) fun c =>
        (fill keys ids (debit need c)).map fun t j => if j = i then c else t j
    else none

private def keysFor (s : State S K) (e : Exchange K) :=
  ((bag.items s ++ e.outputs).map Prod.fst).eraseDups

/-- Charge costs first, then repack all remaining items and outputs. Search
slots in declaration order and try kinds in opening order before new kinds. -/
def craft (s : State S K) (e : Exchange K) : Option (State S K) := do
  let need ← e.settle (Exchange.amount (bag.items s))
  bag.fill (bag.keysFor s e) bag.slots.eraseDups need

omit [DecidableEq S] in
private theorem amount_cons (i : S) (ids : List S) (t : State S K) (k : K) :
    Exchange.amount ((i :: ids).filterMap t) k =
      units (t i) k + Exchange.amount (ids.filterMap t) k := by
  cases h : t i with
  | none => simp [h, units]
  | some p =>
    obtain ⟨j,n⟩ := p
    by_cases eq : j = k <;> simp [h, units, Exchange.amount, eq]

omit [DecidableEq S] [DecidableEq K] in
private theorem same_rows {t u : State S K} {ids : List S} (h : ∀ i ∈ ids, t i = u i) :
    ids.filterMap t = ids.filterMap u := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.forall_mem_cons] at h
    simp [List.filterMap_cons, h.1, ih h.2]

private theorem fill_sound (keys : List K) (ids : List S) (need : Stock K) (t : State S K)
    (nd : ids.Nodup) (support : ∀ k, k ∉ keys → need k = 0)
    (h : bag.fill keys ids need = some t) :
    (∀ i ∈ ids, bag.accepts i (t i)) ∧ Exchange.amount (ids.filterMap t) = need := by
  induction ids generalizing need t with
  | nil =>
    simp only [fill] at h
    split at h
    · rename_i zero
      refine ⟨by simp, ?_⟩
      funext k
      change 0 = need k
      by_cases hk : k ∈ keys
      · exact (eq_of_beq (List.all_eq_true.mp zero k hk)).symm
      · exact (support k hk).symm
    · contradiction
  | cons i ids ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [fill] at h
    split at h <;> try contradiction
    obtain ⟨pre,c,post,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp (tryFirst_hit h)
    have mem : c ∈ bag.choices i keys need := by simp [eq]
    have spec : bag.accepts i c ∧ ∀ k, units c k ≤ need k := by
      simp only [choices,List.mem_append,List.mem_map,List.mem_singleton] at mem
      rcases mem with ⟨j,hj,rfl⟩ | rfl
      · simp at hj
        refine ⟨by simp [accepts]; omega, fun k => ?_⟩
        by_cases e : j = k <;> simp [units,e] <;> omega
      · simp [accepts,units]
    obtain ⟨u,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨valid,counts⟩ := ih (debit need c) u tail
      (fun k hk => by simp [debit,support k hk]) found
    have ne (j) (hj : j ∈ ids) : j ≠ i := by grind
    constructor
    · simp only [List.forall_mem_cons, ite_true]
      exact ⟨spec.1, fun j hj => by simp [ne j hj,valid j hj]⟩
    · funext k
      rw [amount_cons,same_rows (u := u) (fun j hj => ite_eq_right (ne j hj)),counts]
      simp only [ite_true,debit]
      exact Nat.add_sub_of_le (spec.2 k)

omit [DecidableEq S] in
private theorem capacity (ids : List S) (t : State S K) (k : K)
    (valid : ∀ i ∈ ids, bag.accepts i (t i)) :
    Exchange.amount (ids.filterMap t) k ≤ (ids.map fun i => bag.limit i k).sum := by
  induction ids with
  | nil => exact Nat.le_refl _
  | cons i ids ih =>
    simp only [List.forall_mem_cons] at valid
    rw [amount_cons,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (ih valid.2)
    have ok := valid.1
    cases h : t i with
    | none => simp [units]
    | some p =>
      obtain ⟨j,n⟩ := p
      simp [h,accepts] at ok
      by_cases eq : j = k <;> simp [units,eq] <;> grind

omit [DecidableEq S] [DecidableEq K] in
private theorem sum_zero (xs : List K) : (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs <;> simp_all

omit [DecidableEq S] in
private theorem cell_bound (i : S) (c : Cell K) (ok : bag.accepts i c)
    (group : List K) (nd : group.Nodup) :
    (group.map (units c)).sum ≤ bag.peak i group := by
  induction group with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    specialize ih tail
    simp only [List.map_cons,List.sum_cons,peak,List.foldr_cons] at ih ⊢
    cases c with
    | none => simpa [units] using Nat.le_trans ih (Nat.le_max_right (bag.limit i k) _)
    | some p =>
      obtain ⟨j,n⟩ := p
      by_cases eq : j = k
      · subst j
        have zero : (ks.map (units (some (k,n)))).sum = 0 := by
          have h : ks.map (units (some (k,n))) = ks.map (fun _ => 0) :=
            List.map_congr_left fun a ha => by simp [units,show k ≠ a by grind]
          rw [h,sum_zero]
        simp [accepts] at ok
        rw [zero]
        simp [units]
        omega
      · simpa [units,eq] using Nat.le_trans ih (Nat.le_max_right (bag.limit i k) _)

omit [DecidableEq K] in
private theorem sum_add (xs : List K) (f g : K → Nat) :
    (xs.map fun k => f k + g k).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons,List.sum_cons,ih]; omega

omit [DecidableEq S] in
private theorem group_bound (ids : List S) (t : State S K) (group : List K) (nd : group.Nodup)
    (valid : ∀ i ∈ ids, bag.accepts i (t i)) :
    (group.map (Exchange.amount (ids.filterMap t))).sum ≤
      (ids.map fun i => bag.peak i group).sum := by
  induction ids with
  | nil =>
    change (group.map (fun _ => 0)).sum ≤ 0
    rw [sum_zero]; exact Nat.le_refl _
  | cons i ids ih =>
    simp only [List.forall_mem_cons] at valid
    rw [funext (amount_cons i ids t),sum_add,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (bag.cell_bound i _ valid.1 group nd) (ih valid.2)

omit [DecidableEq K] in
private theorem sum_bound (xs : List K) (f g : K → Nat) (le : ∀ k ∈ xs, f k ≤ g k) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [List.forall_mem_cons] at le
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add le.1 (ih le.2)

omit [DecidableEq S] in
private theorem shared_bound (keys : List K) (nd : keys.Nodup) (ids : List S) (need : Stock K)
    (t : State S K) (valid : ∀ i ∈ ids, bag.accepts i (t i))
    (covers : ∀ k ∈ keys, need k ≤ Exchange.amount (ids.filterMap t) k) :
    bag.sharedRoom ids keys need := by
  apply List.all_eq_true.mpr
  intro group hg
  have sub : group.Sublist keys := by
    rcases List.mem_cons.mp hg with rfl | mem
    · exact List.filter_sublist
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp (List.mem_filter.mp mem).1)
      exact List.filter_sublist.trans List.filter_sublist
  exact decide_eq_true (Nat.le_trans (sum_bound _ _ _ fun k hk => covers k (sub.subset hk))
    (bag.group_bound ids t group (nd.sublist sub) valid))

omit [DecidableEq S] in
private theorem room (keys : List K) (nd : keys.Nodup) (ids : List S) (need : Stock K)
    (t : State S K) (valid : ∀ i ∈ ids, bag.accepts i (t i))
    (covers : ∀ k ∈ keys, need k ≤ Exchange.amount (ids.filterMap t) k) :
    bag.possible ids keys need := by
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨?_,fun k hk => Nat.le_trans (covers k hk) (bag.capacity ids t k valid)⟩
  have sub : (keys.filter fun k => decide (0 < need k)) ⊆ (ids.filterMap t).map Prod.fst := by
    intro k hk
    obtain ⟨mem,pos⟩ := List.mem_filter.mp hk
    apply Classical.byContradiction
    intro absent
    simp only [List.mem_map,not_exists,not_and] at absent
    have le := covers k mem
    rw [Exchange.amount_absent absent] at le
    exact Nat.not_lt_of_ge le (of_decide_eq_true pos)
  have le := (List.Nodup.sublist List.filter_sublist nd).length_le_of_subset sub
  rw [List.length_map] at le
  exact Nat.le_trans le (List.length_filterMap_le _ _)

private theorem fill_complete (keys : List K) (nd : keys.Nodup) (ids : List S)
    (need : Stock K) (t : State S K) (valid : ∀ i ∈ ids, bag.accepts i (t i))
    (covers : ∀ k ∈ keys, need k ≤ Exchange.amount (ids.filterMap t) k) :
    bag.fill keys ids need ≠ none := by
  induction ids generalizing need with
  | nil =>
    have zero : keys.all (fun k => need k == 0) := List.all_eq_true.mpr fun k hk =>
      beq_iff_eq.mpr (Nat.eq_zero_of_le_zero (covers k hk))
    simp [fill,zero]
  | cons i ids ih =>
    rw [fill, ite_eq_left (bag.room keys nd _ need t valid covers),
      tryFirst_eq (room := fun _ => bag.sharedRoom (i :: ids) keys need)
        (bag.shared_bound keys nd _ need t valid covers)]
    simp only [List.forall_mem_cons] at valid
    intro no
    have fails (c : Cell K) (mem : c ∈ bag.choices i keys need)
        (enough : ∀ k ∈ keys, debit need c k ≤ Exchange.amount (ids.filterMap t) k) : False := by
      have bad := List.findSome?_eq_none_iff.mp no c mem
      exact ih _ valid.2 enough (Option.map_eq_none_iff.mp bad)
    simp only [amount_cons] at covers
    have empty : none ∈ bag.choices i keys need := by simp [choices]
    cases h : t i with
    | none =>
      apply fails none empty
      simpa [h,units,debit] using covers
    | some p =>
      obtain ⟨j,n⟩ := p
      have ok := valid.1
      simp [h,accepts] at ok
      by_cases active : j ∈ keys ∧ 0 < need j
      · apply fails (some (j,min (need j) (bag.limit i j)))
        · apply List.mem_append_left
          exact List.mem_map.mpr ⟨j,by simp [active.1,active.2, show 0 < bag.limit i j by omega],rfl⟩
        · intro k hk
          specialize covers k hk
          by_cases eq : j = k
          · subst k
            simp [h,units,debit] at covers ⊢
            omega
          · simpa [h,units,debit,eq] using covers
      · apply fails none empty
        intro k hk
        specialize covers k hk
        by_cases eq : j = k
        · subst k
          have : need j = 0 := Nat.eq_zero_of_not_pos (fun pos => active ⟨hk,pos⟩)
          simp [debit,this]
        · simpa [h,units,debit,eq] using covers

/-- The returned layout obeys every slot limit and exactly matches settlement. -/
theorem craft_sound {s t : State S K} {e : Exchange K} (h : bag.craft s e = some t) :
    bag.valid t ∧ e.settle (Exchange.amount (bag.items s)) = some (Exchange.amount (bag.items t)) := by
  unfold craft at h
  obtain ⟨need,paid,found⟩ := Option.bind_eq_some_iff.mp h
  have support (k : K) (hk : k ∉ bag.keysFor s e) : need k = 0 := by
    simp only [keysFor,List.mem_eraseDups,List.mem_map,List.mem_append,not_exists,not_and] at hk
    have bal := e.balance _ _ paid k
    rw [Exchange.amount_absent (fun x hx => hk x (.inl hx)),
        Exchange.amount_absent (fun x hx => hk x (.inr hx))] at bal
    omega
  obtain ⟨valid,counts⟩ := bag.fill_sound _ _ _ _ (eraseDups_nodup _) support found
  exact ⟨List.all_eq_true.mpr fun i hi => valid i (List.mem_eraseDups.mpr hi),
    paid.trans (congrArg some counts.symm)⟩

/-- Searching only maximal stacks still finds a layout whenever any layout works. -/
theorem craft_iff (s : State S K) (e : Exchange K) :
    (∃ t, bag.craft s e = some t) ↔
    ∃ u, bag.valid u ∧ e.settle (Exchange.amount (bag.items s)) =
      some (Exchange.amount (bag.items u)) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,bag.craft_sound h⟩
  · rintro ⟨u,valid,paid⟩
    unfold craft
    rw [paid]
    have found := bag.fill_complete (bag.keysFor s e) (eraseDups_nodup _) bag.slots.eraseDups
      (Exchange.amount (bag.items u)) u
      (fun i hi => List.all_eq_true.mp valid i (List.mem_eraseDups.mp hi))
      (fun _ _ => Nat.le_refl _)
    exact Option.ne_none_iff_exists'.mp found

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
    apply same_rows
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
    apply same_rows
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

inductive CraftFault (S K : Type) where
  | invalidLocked (slot : S)
  | missing (units : List (K × Nat))
  | noLayout
  deriving Repr, DecidableEq

/-- First invalid occupied slot in declaration order. -/
def invalidSlot? (s : State S K) := bag.slots.find? fun i => !bag.accepts i (s i)

omit [DecidableEq S] [DecidableEq K] in
theorem invalidSlot_none (s : State S K) : bag.invalidSlot? s = none ↔ bag.valid s := by
  simp [invalidSlot?,valid,List.find?_eq_none,List.all_eq_true]

/-- Return the exact result of crafting, or explain the failure without
running the layout search a second time. -/
def preview (allow : S → Bool) (s : State S K) (e : Exchange K) :
    Except (CraftFault S K) (State S K) :=
  match bag.craftWithin allow s e with
  | some t => .ok t
  | none =>
    match (bag.restrict fun i => !allow i).invalidSlot? s with
    | some i => .error (.invalidLocked i)
    | none =>
      let missing := e.shortfalls (Exchange.amount ((bag.restrict allow).items s))
      if missing.isEmpty then .error .noLayout else .error (.missing missing)

theorem preview_eq (allow : S → Bool) (s : State S K) (e : Exchange K) :
    (bag.preview allow s e).toOption = bag.craftWithin allow s e := by
  unfold preview
  cases bag.craftWithin allow s e with
  | some _ => rfl
  | none =>
    cases (bag.restrict fun i => !allow i).invalidSlot? s with
    | some _ => rfl
    | none => dsimp only; split <;> rfl

theorem preview_locked_iff (allow : S → Bool) (s : State S K) (e : Exchange K) (i : S) :
    bag.preview allow s e = .error (.invalidLocked i) ↔
      (bag.restrict fun j => !allow j).invalidSlot? s = some i := by
  let frozen := bag.restrict fun j => !allow j
  by_cases ok : frozen.valid s
  · have clear := (frozen.invalidSlot_none s).mpr ok
    unfold preview
    rw [clear]
    split <;> simp <;> split <;> simp
  · have fail : bag.craftWithin allow s e = none := by
      unfold frozen at ok
      simp [craftWithin,ok]
    unfold preview
    rw [fail]
    cases h : frozen.invalidSlot? s with
    | none => exact False.elim (ok ((frozen.invalidSlot_none s).mp h))
    | some j => simp

theorem preview_missing_iff (allow : S → Bool) (s : State S K) (e : Exchange K)
    (xs : List (K × Nat)) :
    bag.preview allow s e = .error (.missing xs) ↔
      (bag.restrict fun i => !allow i).valid s ∧
      e.shortfalls (Exchange.amount ((bag.restrict allow).items s)) = xs ∧ xs ≠ [] := by
  rw [← invalidSlot_none]
  unfold preview
  cases h : bag.craftWithin allow s e with
  | some t =>
    have paid := (bag.craftWithin_sound h).2.2
    have zero := (e.shortfalls_nil_iff _).mpr ⟨_,paid⟩
    simp [zero]
  | none =>
    cases bad : (bag.restrict fun i => !allow i).invalidSlot? s with
    | some i => simp
    | none =>
      cases e.shortfalls (Exchange.amount ((bag.restrict allow).items s)) <;> simp <;> grind

theorem preview_noLayout_iff (allow : S → Bool) (s : State S K) (e : Exchange K) :
    bag.preview allow s e = .error .noLayout ↔
      (bag.restrict fun i => !allow i).valid s ∧
      (∃ out, e.settle (Exchange.amount ((bag.restrict allow).items s)) = some out) ∧
      ¬∃ t, bag.Permitted allow s e t := by
  rw [← invalidSlot_none,← e.shortfalls_nil_iff,← bag.craftWithin_iff]
  unfold preview
  cases bag.craftWithin allow s e with
  | some t => simp
  | none =>
    cases (bag.restrict fun i => !allow i).invalidSlot? s with
    | some i => simp
    | none =>
      cases e.shortfalls (Exchange.amount ((bag.restrict allow).items s)) <;> simp

end Gamelib.SlotBag
