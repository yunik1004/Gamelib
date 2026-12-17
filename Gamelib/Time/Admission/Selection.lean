import Gamelib.Time.Admission.Fits
import Gamelib.Time.Admission.Index

/-! Maximize the number of complete requests that fit in a shared slot pool.
Prove the deadline guarantee and handle zero and excess capacity directly. -/

namespace Gamelib.Window

open Admission.Internal

variable {A : Type} (slot : A → Window) (limit : Nat)

private def finished (xs : List A) (t : Nat) :=
  xs.countP fun x => decide ((slot x).stop ≤ t)

private def descending (xs : List A) :=
  xs.Pairwise fun x y => (slot y).stop ≤ (slot x).stop

private theorem insert_order (a : A) {xs : List A} (h : descending slot xs) :
    descending slot (insertByStop slot a xs) := by
  unfold descending at *
  induction xs with
  | nil => simp [insertByStop]
  | cons x xs ih =>
    obtain ⟨top,rest⟩ := List.pairwise_cons.mp h
    rw [insertByStop]
    split
    · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨top,rest⟩⟩
      intro y m
      rcases List.mem_cons.mp m with rfl | mem
      · assumption
      · have := top y mem
        omega
    · refine List.pairwise_cons.mpr ⟨?_,ih rest⟩
      intro y m
      rcases List.mem_cons.mp ((insertByStop_perm slot a xs).subset m) with rfl | mem
      · omega
      · exact top y mem

private theorem live_eq {xs : List A} (ord : descending slot xs) (t : Nat)
    (started : ∀ x ∈ xs, (slot x).start ≤ t) :
    live slot xs t = xs.countP (fun x => (slot x).active t) := by
  unfold descending at ord
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨top,rest⟩ := List.pairwise_cons.mp ord
    have lo := started x (by simp)
    by_cases h : t < (slot x).stop
    · rw [List.countP_cons_of_pos (by simp [active,h,lo]),
        ← ih rest (fun y m => started y (List.mem_cons_of_mem _ m))]
      simp [live,h]
    · have none : xs.countP (fun y => (slot y).active t) = 0 := by
        apply List.countP_eq_zero.mpr
        intro y m
        have := top y m
        simp [active]
        omega
      rw [List.countP_cons_of_neg (by simp [active,h]),none]
      simp [live,h]

private theorem partition (xs : List A) (t : Nat)
    (started : ∀ x ∈ xs, (slot x).start ≤ t) :
    xs.length = finished slot xs t + xs.countP (fun x => (slot x).active t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have lo := started x (by simp)
    have eq := ih (fun y m => started y (List.mem_cons_of_mem _ m))
    unfold finished at *
    simp only [active] at eq
    simp only [List.length_cons,List.countP_cons,active,decide_eq_true_eq,Bool.and_eq_true]
    split <;> split <;> omega

private structure Best (input out : List A) : Prop where
  chosen : ∃ xs, xs.Sublist input ∧ out.Perm xs
  order : descending slot out
  fits : Fits slot limit out
  ahead : ∀ ys, ys.Sublist input → Fits slot limit ys →
    ∀ t, finished slot ys t ≤ finished slot out t

private theorem best_step (a : A) {input out : List A}
    (prior : ∀ x ∈ input, (slot x).start ≤ (slot a).start)
    (h : Best slot limit input out) : Best slot limit (a :: input) (step slot limit a out) := by
  obtain ⟨selected,ord,fit,best⟩ := h
  obtain ⟨xs,sub,perm⟩ := selected
  let ys := insertByStop slot a out
  let start := (slot a).start
  have p : ys.Perm (a :: out) := insertByStop_perm slot a out
  have order : descending slot ys := insert_order slot a ord
  have early (x : A) (m : x ∈ a :: input) : (slot x).start ≤ start := by
    rcases List.mem_cons.mp m with rfl | mem
    · exact Nat.le_refl _
    · exact prior x mem
  have chosen := p.trans (perm.cons a)
  have started := fun x m => early x ((sub.cons_cons a).subset (chosen.subset m))
  have activeBound (t : Nat) :
      ys.countP (fun x => (slot x).active t) ≤ limit + (if t < start then 0 else 1) := by
    rw [p.countP_eq,List.countP_cons]
    have := fit t
    by_cases lt : t < start
    · have off : (slot a).active t = false := by simp [active]; unfold start at lt; omega
      simp [off,lt,this]
    · rw [ite_eq_right lt]
      split <;> omega
  have dominates (zs : List A) (inc : zs.Sublist (a :: input)) (ok : Fits slot limit zs)
      (t : Nat) : finished slot zs t ≤ finished slot ys t := by
    have eq : finished slot ys t = finished slot out t +
        (if (slot a).stop ≤ t then 1 else 0) := by
      unfold finished
      rw [p.countP_eq]
      simp only [List.countP_cons,decide_eq_true_eq]
    rw [eq]
    rcases List.sublist_cons_iff.mp inc with inc | ⟨rest,rfl,incRest⟩
    · exact Nat.le_trans (best _ inc ok t) (Nat.le_add_right ..)
    have tail := ok.sublist ((List.Sublist.refl rest).cons a)
    have le := best rest incRest tail t
    unfold finished at *
    simp only [List.countP_cons,decide_eq_true_eq]
    omega
  have countAt := live_eq slot order start started
  change Best slot limit _ (if limit < live slot ys start then ys.tail else ys)
  rw [countAt]
  split
  · rename_i full
    obtain ⟨b,bs,eq⟩ : ∃ b bs, ys = b :: bs := by
      cases hy : ys with
      | nil => simp [hy] at full
      | cons b bs => exact ⟨b,bs,rfl⟩
    rw [eq] at order full chosen started activeBound dominates ⊢
    obtain ⟨last,tail⟩ := List.pairwise_cons.mp order
    have top : start < (slot b).stop := by
      apply Classical.byContradiction
      intro h
      have none : (b :: bs).countP (fun x => (slot x).active start) = 0 := by
        apply List.countP_eq_zero.mpr
        intro x m
        have late : (slot x).stop ≤ (slot b).stop := by
          rcases List.mem_cons.mp m with rfl | mem
          · exact Nat.le_refl _
          · exact last x mem
        simp [active]
        omega
      omega
    have on : (slot b).active start := by simp [active,top,started b (by simp)]
    have size := activeBound start
    simp only [List.countP_cons,on,ite_true,Nat.lt_irrefl,ite_false] at full size
    have cap : bs.countP (fun x => (slot x).active start) = limit := by omega
    have inc : bs.Sublist (b :: bs) := (List.Sublist.refl _).cons _
    obtain ⟨keep,pk,sk⟩ := List.exists_perm_sublist inc chosen
    refine ⟨⟨keep,sk.trans (sub.cons_cons a),pk.symm⟩,tail,?_,?_⟩
    · intro t
      change bs.countP _ ≤ limit
      by_cases lt : t < start
      · exact Nat.le_trans inc.countP_le (by simpa [lt] using activeBound t)
      rw [← cap]
      apply List.countP_mono_left
      intro x m hit
      have := started x (inc.subset m)
      simp [active] at hit ⊢
      omega
    · intro zs incl ok t
      change finished slot zs t ≤ finished slot bs t
      by_cases ended : (slot b).stop ≤ t
      · have done : finished slot bs t = bs.length := by
          apply List.countP_eq_length.mpr
          exact fun x m => decide_eq_true (Nat.le_trans (last x m) ended)
        have le := dominates zs incl ok start
        have same : finished slot (b :: bs) start = finished slot bs start :=
          List.countP_cons_of_neg (by simp [Nat.not_le.mpr top])
        rw [same] at le
        have left := partition slot zs start (fun x m => early x (incl.subset m))
        have right := partition slot bs start (fun x m => started x (inc.subset m))
        have := ok start
        exact Nat.le_trans List.countP_le_length (by omega)
      · have le := dominates zs incl ok t
        unfold finished at *
        simpa [List.countP_cons,ended] using le
  · rename_i room
    refine ⟨⟨a :: xs,sub.cons_cons _,chosen⟩,order,?_,dominates⟩
    intro t
    by_cases lt : t < start
    · simpa [lt] using activeBound t
    apply Nat.le_trans _ (Nat.le_of_not_gt room)
    apply List.countP_mono_left
    intro x m hit
    have := started x m
    simp [active] at hit ⊢
    omega

private theorem choose_best (xs : List A) : Best slot limit xs (choose slot limit xs) := by
  let cmp := fun a b => decide ((slot a).start ≤ (slot b).start)
  let ys := (xs.mergeSort cmp).reverse
  have perm : ys.Perm xs := (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  have sorted : ys.Pairwise (fun a b => (slot b).start ≤ (slot a).start) :=
    List.pairwise_reverse.mpr ((List.pairwise_mergeSort (le := cmp)
      (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) xs).imp (by simp [cmp]))
  have scan (us : List A) (ord : us.Pairwise (fun a b => (slot b).start ≤ (slot a).start)) :
      Best slot limit us (us.foldr (step slot limit) []) := by
    induction us with
    | nil =>
      refine ⟨⟨[],by simp,by simp⟩,by simp [descending],by simp [Fits],?_⟩
      intro zs sub
      simp at sub
      simp [sub]
    | cons a us ih =>
      obtain ⟨h,tail⟩ := List.pairwise_cons.mp ord
      exact best_step slot limit a h (ih tail)
  obtain ⟨⟨ws,sub,eq⟩,order,fits,ahead⟩ := scan ys sorted
  obtain ⟨out,p,inc⟩ := List.exists_perm_sublist sub perm
  refine ⟨⟨out,inc,eq.trans p.symm⟩,order,fits,?_⟩
  intro zs incl ok t
  obtain ⟨as',pa,sa⟩ := List.exists_perm_sublist incl perm.symm
  have valid := ok.perm pa.symm
  unfold finished
  rw [← pa.countP_eq]
  exact ahead as' sa valid t

/-- Maximize the number of complete windows in a shared pool. Keep input order.
At equal starts, consider earlier inputs first. On overflow discard the latest
finish, breaking ties against the most recently considered request. -/
def select (xs : List A) :=
  let picked := choose (fun x : A × Nat => slot x.1) limit xs.zipIdx
  (picked.mergeSort fun a b => a.2 ≤ b.2).map Prod.fst

private theorem select_best (xs : List A) :
    (select slot limit xs).Sublist xs ∧ Fits slot limit (select slot limit xs) ∧
    ∀ ys, ys.Sublist xs → Fits slot limit ys → ∀ t,
      finished slot ys t ≤ finished slot (select slot limit xs) t := by
  let bySlot := fun x : A × Nat => slot x.1
  let cmp := fun a b : A × Nat => decide (a.2 ≤ b.2)
  let picked := choose bySlot limit xs.zipIdx
  obtain ⟨⟨ws,sub,perm⟩,_,fits,ahead⟩ := choose_best bySlot limit xs.zipIdx
  have rearranged : (picked.mergeSort cmp).Perm ws := (List.mergeSort_perm _ _).trans perm
  have sorted : ws.Pairwise (fun a b => a.2 ≤ b.2) := by
    apply List.Pairwise.sublist sub
    rw [← List.pairwise_map (f := Prod.snd),List.zipIdx_map_snd]
    exact (List.pairwise_lt_range' ..).imp (fun lt => Nat.le_of_lt lt)
  have same : picked.mergeSort cmp = ws := by
    apply List.Perm.eq_of_pairwise _ _ sorted rearranged
    · rintro ⟨a,i⟩ ⟨b,j⟩ m n h g
      have eq : i = j := Nat.le_antisymm h g
      subst j
      have ha := List.mem_zipIdx (sub.subset (rearranged.subset m))
      have hb := List.mem_zipIdx (sub.subset n)
      exact Prod.ext (ha.2.2.trans hb.2.2.symm) rfl
    · exact (List.pairwise_mergeSort (le := cmp) (by simp [cmp]; intros; omega)
        (by simp [cmp]; intros; omega) picked).imp (by simp [cmp])
  have out : select slot limit xs = ws.map Prod.fst := congrArg (List.map Prod.fst) same
  rw [out]
  refine ⟨by simpa using sub.map Prod.fst,?_,?_⟩
  · exact (fits_map_iff _ _ _ _).mpr (fits.perm perm)
  · intro ys inc ok t
    rw [← List.zipIdx_map_fst 0 xs] at inc
    obtain ⟨zs,sz,rfl⟩ := List.sublist_map_iff.mp inc
    have valid : Fits bySlot limit zs := (fits_map_iff _ _ _ _).mp ok
    unfold finished
    rw [List.countP_map,List.countP_map,← perm.countP_eq]
    exact ahead _ sz valid t

/-- No feasible sublist completes more requests by any given deadline. -/
theorem select_finished (xs ys : List A) (inc : ys.Sublist xs) (fits : Fits slot limit ys)
    (t : Nat) :
    ys.countP (fun x => (slot x).stop ≤ t) ≤
      (select slot limit xs).countP (fun x => (slot x).stop ≤ t) :=
  (select_best slot limit xs).2.2 ys inc fits t

theorem select_optimal (xs : List A) :
    (select slot limit xs).Sublist xs ∧ Fits slot limit (select slot limit xs) ∧
      ∀ ys, ys.Sublist xs → Fits slot limit ys → ys.length ≤ (select slot limit xs).length := by
  obtain ⟨sub,ok,ahead⟩ := select_best slot limit xs
  refine ⟨sub,ok,fun ys inc fits => ?_⟩
  let t := (ys.map fun y => (slot y).stop).sum
  have allDone : finished slot ys t = ys.length := by
    apply List.countP_eq_length.mpr
    intro y mem
    apply decide_eq_true
    obtain ⟨l,r,eq⟩ := List.append_of_mem mem
    unfold t
    rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  rw [← allDone]
  exact Nat.le_trans (ahead ys inc fits t) List.countP_le_length

/-- Selection keeps every request exactly when all requests fit together. -/
theorem select_eq_self_iff (xs : List A) : select slot limit xs = xs ↔ Fits slot limit xs := by
  obtain ⟨sub,ok,best⟩ := select_optimal slot limit xs
  exact ⟨fun eq => eq ▸ ok,fun fits => sub.eq_of_length_le (best xs (.refl _) fits)⟩

/-- Every window is active at its start, so a pool with no slots accepts nothing. -/
@[simp] theorem select_zero (xs : List A) : select slot 0 xs = [] := by
  have ok := (select_optimal slot 0 xs).2.1
  cases eq : select slot 0 xs with
  | nil => rfl
  | cons a rest =>
    rw [eq] at ok
    have := ok (slot a).start
    simp [active, (slot a).ordered] at this

/-- One slot per request suffices even when all the windows overlap. -/
theorem select_of_length_le (xs : List A) (h : xs.length ≤ limit) : select slot limit xs = xs :=
  (select_eq_self_iff slot limit xs).mpr fun _ => Nat.le_trans List.countP_le_length h

-- Skip sorting and repeated scans of the live prefix when capacity decides the result.
private def selectFast (xs : List A) : List A :=
  if limit = 0 then [] else
    match xs[limit]? with
    | none => xs
    | some _ => select slot limit xs

@[csimp] private theorem select_fast : @select = @selectFast := by
  funext A slot limit xs
  unfold selectFast
  split
  · subst limit
    exact select_zero slot xs
  · split
    · apply select_of_length_le
      simpa using ‹xs[limit]? = none›
    · rfl

@[simp] theorem select_select (xs : List A) :
    select slot limit (select slot limit xs) = select slot limit xs :=
  (select_eq_self_iff slot limit _).mpr (select_optimal slot limit xs).2.1

end Gamelib.Window
