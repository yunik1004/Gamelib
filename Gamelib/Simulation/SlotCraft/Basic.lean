import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Foundation.Lists
import Gamelib.Simulation.SlotBag

/-! Find a legal inventory layout after paying for a recipe. -/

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
    sumBy need group ≤ sumBy (fun i => bag.peak i group) ids

private def possible (ids : List S) (keys : List K) (need : Stock K) : Bool :=
  (keys.filter fun k => 0 < need k).length ≤ ids.length &&
    keys.all fun k => need k ≤ sumBy (fun i => bag.limit i k) ids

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
/-- Equal cell contents on the selected slots give the same ordered stack list. -/
theorem filterMap_cells_congr {t u : State S K} {ids : List S} (h : ∀ i ∈ ids, t i = u i) :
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
      rw [amount_cons,filterMap_cells_congr (u := u) (fun j hj => ite_eq_right (ne j hj)),counts]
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

end Gamelib.SlotBag
