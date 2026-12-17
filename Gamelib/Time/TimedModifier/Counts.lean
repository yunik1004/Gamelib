import Gamelib.Time.TimedModifier.Audit

/-! Relate admitted counts and blocked requests to the original demand. -/

namespace Gamelib.TimedEffect

variable {K A : Type} [DecidableEq K]

variable (rule : K → Rule)

private theorem count_later (plan : Plan K A) (k : K) {s t : Nat}
    (started : ∀ b ∈ plan, b.slot.start ≤ s) (le : s ≤ t) :
    count plan k t ≤ count plan k s := by
  induction plan with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have bound := ih (fun x m => started x (List.mem_cons_of_mem _ m))
    have := started b (by simp)
    have step (u : Nat) : count (b :: bs) k u =
        (if b.slot.active u && b.task.key == k then 1 else 0) + count bs k u := by
      simp [count,active,Capacity.activeAt,List.filter_cons]
      split <;> split <;> simp [List.filter_cons] <;> grind
    rw [step,step]
    apply Nat.add_le_add _ bound
    simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
    split <;> split <;> grind

private theorem count_step (plan : Plan K A) (e : TimedEffect K A)
    (started : ∀ b ∈ plan, b.slot.start ≤ e.slot.start)
    (k : K) (n : Nat) (h : rule k = .limit n) (t : Nat) (bound : count plan k t ≤ n) :
    count (admit rule plan e) k t ≤ n := by
  by_cases same : e.key = k
  · simp only [admit,same,h]
    split
    · rename_i free
      change count plan k e.slot.start < n at free
      unfold count
      rw [active_append_request]
      split
      · rename_i on
        have le := count_later plan k started (t := t) (by simp [Window.active] at on; exact on.1)
        simp [same]
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt le free)
      · simpa [count] using bound
    · exact bound
  · have add (xs : Plan K A) :
        count (xs ++ [⟨(),e,e.slot⟩]) k t = count xs k t := by
      unfold count
      rw [active_append_request]
      split <;> simp [same]
    cases r : rule e.key with
    | stack => simpa only [admit,r,add] using bound
    | limit m => simp only [admit,r]; split <;> simpa only [add] using bound
    | replace =>
      simp only [admit,r,add]
      simp only [count,active_clipAt?] at bound ⊢
      exact Nat.le_trans ((List.filter_sublist ..).filter _).length_le bound

private theorem starts (plan : Plan K A) (e : TimedEffect K A)
    (started : ∀ b ∈ plan, b.slot.start ≤ e.slot.start) :
    ∀ b ∈ admit rule plan e, b.slot.start ≤ e.slot.start := by
  intro b m
  unfold admit at m
  split at m
  · simp at m
    rcases m with old | rfl
    · exact started b old
    · exact Nat.le_refl _
  · simp only [List.mem_append,List.mem_singleton,List.mem_filterMap] at m
    rcases m with ⟨a,ma,eq⟩ | rfl
    · have := started a ma
      unfold clipAt? at eq
      split at eq
      · cases eq; exact this
      · split at eq <;> cases eq
        exact this
    · exact Nat.le_refl _
  · split at m
    · simp at m
      rcases m with old | rfl
      · exact started b old
      · exact Nat.le_refl _
    · exact started b m

theorem count_limit (requests : List (TimedEffect K A)) (k : K) (n : Nat)
    (h : rule k = .limit n) (t : Nat) : count (compile rule requests) k t ≤ n := by
  suffices aux : ∀ (xs : List (TimedEffect K A)) (plan : Plan K A),
      xs.Pairwise (fun x y => x.slot.start ≤ y.slot.start) →
      (∀ b ∈ plan, ∀ x ∈ xs, b.slot.start ≤ x.slot.start) →
      count plan k t ≤ n → count (xs.foldl (admit rule) plan) k t ≤ n by
    apply aux
    · simpa using List.pairwise_mergeSort (le := fun a b : TimedEffect K A =>
        decide (a.slot.start ≤ b.slot.start)) (by simp; intros; omega) (by simp; intros; omega) requests
    · simp
    · exact Nat.zero_le _
  intro xs
  induction xs with
  | nil => exact fun _ _ _ bound => bound
  | cons e xs ih =>
    intro plan sorted prior bound
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have early := fun b m => prior b m e (by simp)
    exact ih _ rest (fun b m x mx => Nat.le_trans (starts rule plan e early b m) (first x mx))
      (count_step rule plan e early k n h t bound)

/-- At each tick, admission can only remove active requests from the sorted input. -/
private theorem active_fold_sublist (xs : List (TimedEffect K A))
    (plan : Plan K A) (t : Nat) :
    (active (xs.foldl (admit rule) plan) t).Sublist
      (active plan t ++ xs.filter (fun e => e.slot.active t)) := by
  induction xs generalizing plan with
  | nil => simp
  | cons e es ih =>
    have step : (active (admit rule plan e) t).Sublist
        (active plan t ++ (if e.slot.active t then [e] else [])) := by
      cases r : rule e.key with
      | replace =>
        rw [active_replace rule plan e r]
        exact (List.filter_sublist).append_right _
      | stack => simp [admit,r,active_append_request]
      | limit n =>
        simp only [admit,r]
        split
        · simp [active_append_request]
        · exact List.sublist_append_left _ _
    apply (ih (admit rule plan e)).trans
    cases h : e.slot.active t <;>
      simpa [h] using step.append_right (es.filter (fun x => x.slot.active t))

/-- Replacement and rejection can reduce the active count, but never increase demand. -/
theorem count_le_demand (requests : List (TimedEffect K A)) (k : K) (t : Nat) :
    count (compile rule requests) k t ≤ demand requests k t := by
  let cmp := fun a b : TimedEffect K A => decide (a.slot.start ≤ b.slot.start)
  have sub := active_fold_sublist rule (requests.mergeSort cmp) [] t
  have le := (sub.filter (fun x => x.key == k)).length_le
  unfold demand
  rw [← (List.mergeSort_perm requests cmp).countP_eq,List.countP_eq_length_filter]
  simpa only [count,compile,cmp,show active ([] : Plan K A) t = [] from rfl,List.nil_append,List.filter_filter]
    using le

private theorem count_admit_of_space (plan : Plan K A) (e : TimedEffect K A) (k : K)
    (policy : rule k ≠ .replace)
    (free : ∀ n, rule k = .limit n → e.key = k → count plan k e.slot.start < n) (t : Nat) :
    count (admit rule plan e) k t =
      count plan k t + if e.key == k && e.slot.active t then 1 else 0 := by
  have add (bs : Plan K A) :
      count (bs ++ [⟨(),e,e.slot⟩]) k t =
        count bs k t + if e.key == k && e.slot.active t then 1 else 0 := by
    unfold count
    rw [active_append_request]
    cases e.slot.active t <;> by_cases eq : e.key = k <;> simp [eq]
  cases h : rule e.key with
  | stack => simp only [admit,h,add]
  | limit m =>
    by_cases same : e.key = k
    · have room := free m (by rwa [← same]) same
      rw [← same] at room
      unfold count at room
      simp only [admit,h,room,ite_true,add]
    · simp only [admit,h]
      split <;> simp [add,same]
  | replace =>
    have ne : e.key ≠ k := by intro eq; apply policy; rwa [← eq]
    unfold count
    rw [active_replace rule plan e h t,List.filter_append,List.filter_filter]
    have same : (fun x : TimedEffect K A =>
        x.key == k && decide (t < e.slot.start ∨ x.key ≠ e.key)) = (fun x => x.key == k) := by
      funext x
      by_cases eq : x.key = k <;> simp [eq,Ne.symm ne]
    rw [same]
    cases e.slot.active t <;> simp [ne]

private theorem count_admitted (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A))
    (ok : (decision rule plan e).admitted) (k : K) (n : Nat) (lim : rule k = .limit n) (t : Nat) :
    count (admit rule plan e) k t =
      count plan k t + if e.key == k && e.slot.active t then 1 else 0 := by
  apply count_admit_of_space rule plan e k (by simp [lim]) _ t
  intro m hm same
  rw [← same]
  exact (decision_admitted_iff rule plan e).mp ok m (by rwa [same])

/-- A group that stacks or has enough slots retains every requested overlap.
Other groups may reject requests. -/
theorem count_eq_demand (requests : List (TimedEffect K A)) (k : K)
    (policy : rule k ≠ .replace)
    (fits : ∀ n, rule k = .limit n → ∀ u, demand requests k u ≤ n) (t : Nat) :
    count (compile rule requests) k t = demand requests k t := by
  have aux (xs : List (TimedEffect K A)) (plan : Plan K A)
      (bound : ∀ n, rule k = .limit n → ∀ u, count plan k u + demand xs k u ≤ n) :
      count (xs.foldl (admit rule) plan) k t = count plan k t + demand xs k t := by
    induction xs generalizing plan with
    | nil => simp [demand]
    | cons e es ih =>
      have free : ∀ n, rule k = .limit n → e.key = k → count plan k e.slot.start < n := by
        intro n lim same
        have cap := bound n lim e.slot.start
        simp [demand,same,Window.active,e.slot.ordered] at cap
        omega
      have transfer (u : Nat) : count (admit rule plan e) k u + demand es k u =
          count plan k u + demand (e :: es) k u := by
        rw [count_admit_of_space rule plan e k policy free]
        simp only [demand,List.countP_cons]
        omega
      rw [List.foldl_cons,ih _ (by intro n h u; rw [transfer]; exact bound n h u),transfer]
  let cmp := fun a b : TimedEffect K A => decide (a.slot.start ≤ b.slot.start)
  have eq (u : Nat) : demand (requests.mergeSort cmp) k u = demand requests k u := by
    unfold demand
    rw [(List.mergeSort_perm requests cmp).countP_eq]
  have empty (u : Nat) : count ([] : Plan K A) k u = 0 := by simp [count,active,Capacity.activeAt]
  unfold compile
  rw [aux (requests.mergeSort cmp) [] (by simpa only [empty,Nat.zero_add,eq] using fits),empty,Nat.zero_add,eq]

theorem count_stack (requests : List (TimedEffect K A)) (k : K) (h : rule k = .stack) (t : Nat) :
    count (compile rule requests) k t = demand requests k t :=
  count_eq_demand rule requests k (by simp [h]) (by simp [h]) t

private theorem log_fits (xs : List (TimedEffect K (Nat × A))) (plan : Plan K (Nat × A)) :
    (∀ k n, rule k = .limit n → ∀ t, count plan k t + demand xs k t ≤ n) ↔
      (decisionsFrom rule plan xs).all (fun x => x.2.admitted) ∧
      ∀ k n, rule k = .limit n → ∀ t, count (xs.foldl (admit rule) plan) k t ≤ n := by
  induction xs generalizing plan with
  | nil => simp [decisionsFrom,demand]
  | cons e es ih =>
    simp only [decisionsFrom,List.all_cons,Bool.and_eq_true,List.foldl_cons,and_assoc,← ih]
    have transfer (ok : (decision rule plan e).admitted) (k : K) (n : Nat)
        (lim : rule k = .limit n) (t : Nat) :
        count plan k t + demand (e :: es) k t =
          count (admit rule plan e) k t + demand es k t := by
      rw [count_admitted rule plan e ok k n lim]
      simp only [demand,List.countP_cons]
      omega
    constructor
    · intro fits
      have ok : (decision rule plan e).admitted := by
        apply (decision_admitted_iff rule plan e).mpr
        intro n lim
        have bound := fits e.key n lim e.slot.start
        simp [demand,Window.active,e.slot.ordered] at bound
        omega
      exact ⟨ok,fun k n lim t => (transfer ok k n lim t) ▸ fits k n lim t⟩
    · rintro ⟨ok,bound⟩ k n lim t
      rw [transfer ok k n lim t]
      exact bound k n lim t

/-- All limited groups must have enough slots for their original requests.
Stacking and replacement policies impose no capacity requirement. -/
theorem noBlocks_iff_demand (requests : List (TimedEffect K A)) :
    (audit rule requests).noBlocks ↔
      ∀ k n, rule k = .limit n → ∀ t, demand requests k t ≤ n := by
  let xs := numbered requests
  let cmp := fun a b : TimedEffect K (Nat × A) => decide (a.slot.start ≤ b.slot.start)
  have same (k : K) (t : Nat) : demand (xs.mergeSort cmp) k t = demand requests k t := by
    rw [← demand_numbered requests k t]
    unfold demand
    rw [(List.mergeSort_perm xs cmp).countP_eq]
  have final : ∀ k n, rule k = .limit n → ∀ t,
      count ((xs.mergeSort cmp).foldl (admit rule) []) k t ≤ n :=
    fun k n lim => count_limit rule xs k n lim
  have eq := log_fits rule (xs.mergeSort cmp) []
  rw [and_iff_left final] at eq
  change (decisionsFrom rule [] (xs.mergeSort cmp)).all (fun x => x.2.admitted) ↔ _
  rw [← eq]
  simp only [same]
  simp [count,active,Capacity.activeAt]

end Gamelib.TimedEffect
