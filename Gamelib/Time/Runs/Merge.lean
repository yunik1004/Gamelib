import Gamelib.Time.Order
import Gamelib.Time.Schedule.Window

/-! Merge coverage and find the start of each run. -/

namespace Gamelib.Window

private def collect (cur : Window) : List Window → List Window
  | [] => [cur]
  | w :: ws =>
    if w.start ≤ cur.stop then
      collect ⟨cur.start,max cur.stop w.stop,by have := cur.ordered; omega⟩ ws
    else cur :: collect w ws

private theorem collect_spec (cur : Window) (ws : List Window)
    (order : (cur :: ws).Pairwise fun a b => a.start ≤ b.start) :
    (∀ v ∈ collect cur ws, cur.start ≤ v.start) ∧
    (collect cur ws).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ v ∈ collect cur ws, v.active t) ↔ ∃ v ∈ cur :: ws, v.active t := by
  induction ws generalizing cur with
  | nil => simp [collect]
  | cons w ws ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    have le := before w (by simp)
    rw [collect]
    split
    · let merged : Window := ⟨cur.start,max cur.stop w.stop,by have := cur.ordered; omega⟩
      obtain ⟨first,gaps,same⟩ := ih merged (List.pairwise_cons.mpr
        ⟨fun v m => before v (by simp [m]),(List.pairwise_cons.mp tail).2⟩)
      refine ⟨first,gaps,fun t => ?_⟩
      rw [same]
      simp [merged,active]
      grind
    · obtain ⟨first,gaps,same⟩ := ih w tail
      refine ⟨?_,List.pairwise_cons.mpr ⟨fun v m => by have := first v m; omega,gaps⟩,?_⟩
      · intro v m
        rcases List.mem_cons.mp m with rfl | m
        · exact Nat.le_refl _
        exact Nat.le_trans le (first v m)
      · intro t
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left] at same ⊢
        rw [same]

/-- Maximal runs of covered ticks. Adjacent windows form one run. -/
def runs (ws : List Window) : List Window :=
  match ws.mergeSort fun a b => a.start ≤ b.start with
  | [] => []
  | w :: rest => collect w rest

private def collectRev (acc : List Window) (cur : Window) : List Window → List Window
  | [] => (cur :: acc).reverse
  | w :: ws =>
    if w.start ≤ cur.stop then
      collectRev acc ⟨cur.start,max cur.stop w.stop,by have := cur.ordered; omega⟩ ws
    else collectRev (cur :: acc) w ws

private theorem collectRev_eq (acc : List Window) (cur : Window) (ws : List Window) :
    collectRev acc cur ws = acc.reverse ++ collect cur ws := by
  induction ws generalizing acc cur with
  | nil => simp [collectRev,collect]
  | cons w ws ih =>
    rw [collectRev,collect]
    split <;> simp [ih]

private def runsFast (ws : List Window) : List Window :=
  match TimeOrder.sort Window.start ws with
  | [] => []
  | w :: rest => collectRev [] w rest

@[csimp] private theorem runs_fast : runs = runsFast := by
  funext ws
  unfold runs runsFast TimeOrder.sort
  split <;> simp [collectRev_eq]

theorem runs_spec (ws : List Window) :
    (runs ws).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ v ∈ runs ws, v.active t) ↔ ∃ v ∈ ws, v.active t := by
  have order := List.pairwise_mergeSort (le := fun a b : Window => a.start ≤ b.start)
    (by simp; intros; omega) (by simp; intros; omega) ws
  simp only [decide_eq_true_eq] at order
  have mem (t : Nat) : (∃ v ∈ ws, v.active t) ↔
      ∃ v ∈ ws.mergeSort (fun a b => a.start ≤ b.start), v.active t := by simp
  unfold runs
  cases h : ws.mergeSort (fun a b => a.start ≤ b.start) with
  | nil =>
    refine ⟨by simp,fun t => ?_⟩
    simpa only [h] using (mem t).symm
  | cons w rest =>
    rw [h] at order
    obtain ⟨_,gaps,same⟩ := collect_spec w rest order
    refine ⟨gaps,fun t => (same t).trans ?_⟩
    simpa only [h] using (mem t).symm

/-- Two members of a list of separated runs coincide or have a gap between them. -/
theorem separated_cases {ws : List Window} {a b : Window}
    (sep : ws.Pairwise (fun u v => u.stop < v.start)) (ma : a ∈ ws) (mb : b ∈ ws) :
    a = b ∨ a.stop < b.start ∨ b.stop < a.start :=
  List.Pairwise.forall_of_forall_of_flip
    (R := fun u v => u = v ∨ u.stop < v.start ∨ v.stop < u.start)
    (fun _ _ => Or.inl rfl) (sep.imp fun h => Or.inr (Or.inl h))
    (sep.imp fun h => Or.inr (Or.inr h)) ma mb

/-- Ticks when coverage switches from off to on, including a start at zero. -/
def onsets (ws : List Window) := (runs ws).map start

theorem onsets_sorted (ws : List Window) : (onsets ws).Pairwise (· < ·) := by
  rw [onsets,List.pairwise_map]
  exact (runs_spec ws).1.imp fun {a _} h => Nat.lt_trans a.ordered h

theorem mem_onsets (ws : List Window) (t : Nat) :
    t ∈ onsets ws ↔ (∃ w ∈ ws, w.active t) ∧
      (t = 0 ∨ ¬∃ w ∈ ws, w.active (t-1)) := by
  obtain ⟨gaps,same⟩ := runs_spec ws
  rw [← same,← same (t-1),onsets,List.mem_map]
  constructor
  · rintro ⟨w,m,rfl⟩
    refine ⟨⟨w,m,by simp [active,w.ordered]⟩,?_⟩
    by_cases zero : w.start = 0
    · exact Or.inl zero
    right
    rintro ⟨v,n,on⟩
    simp [active] at on
    have sep := separated_cases gaps m n
    have ho := w.ordered
    grind
  · rintro ⟨⟨w,m,on⟩,off⟩
    refine ⟨w,m,?_⟩
    simp [active] at on
    rcases off with zero | off
    · omega
    apply Classical.byContradiction
    intro ne
    exact off ⟨w,m,by simp [active]; omega⟩


/-- Start ticks in the trailing window ending at t, including t itself. -/
def recentOnsets (ws : List Window) (width t : Nat) :=
  (onsets ws).filter fun s => s ≤ t && t < s + width

private def difference : List Window → List Window → Option Nat
  | [], [] => none
  | a :: _, [] => some a.start
  | [], b :: _ => some b.start
  | a :: xs, b :: ys =>
    if a.start ≠ b.start then some (min a.start b.start)
    else if a.stop ≠ b.stop then some (min a.stop b.stop)
    else difference xs ys

private theorem difference_none (xs ys : List Window) :
    difference xs ys = none ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [difference]
  | cons a xs ih =>
    cases ys with
    | nil => simp [difference]
    | cons b ys =>
      cases a
      cases b
      simp [difference]
      grind

private theorem tail_off {a : Window} {xs : List Window}
    (sep : (a :: xs).Pairwise (fun u v => u.stop < v.start)) (t : Nat) (le : t ≤ a.stop) :
    ¬∃ w ∈ xs, w.active t := by
  rintro ⟨w,m,on⟩
  have := (List.pairwise_cons.mp sep).1 w m
  simp [active] at on
  omega

private theorem head_coverage {a : Window} {xs : List Window}
    (sep : (a :: xs).Pairwise (fun u v => u.stop < v.start)) (t : Nat) (le : t ≤ a.stop) :
    (∃ w ∈ a :: xs, w.active t) ↔ a.start ≤ t ∧ t < a.stop := by
  have off := tail_off sep t le
  simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,off,or_false]
  simp [active]

private theorem difference_some {xs ys : List Window} {t : Nat}
    (left : xs.Pairwise (fun u v => u.stop < v.start))
    (right : ys.Pairwise (fun u v => u.stop < v.start))
    (hit : difference xs ys = some t) :
    (¬ ((∃ w ∈ xs, w.active t) ↔ ∃ w ∈ ys, w.active t)) ∧
      ∀ u < t, (∃ w ∈ xs, w.active u) ↔ ∃ w ∈ ys, w.active u := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [difference] at hit
    | cons b ys =>
      simp only [difference,Option.some.injEq] at hit
      have := b.ordered
      constructor
      · rw [head_coverage right t (by omega)]
        simp [← hit,b.ordered]
      · intro u lt
        rw [head_coverage right u (by omega)]
        simp [show ¬b.start ≤ u by omega]
  | cons a xs ih =>
    have ha := a.ordered
    cases ys with
    | nil =>
      simp only [difference,Option.some.injEq] at hit
      constructor
      · rw [head_coverage left t (by omega)]
        simp [← hit,a.ordered]
      · intro u lt
        rw [head_coverage left u (by omega)]
        simp [show ¬a.start ≤ u by omega]
    | cons b ys =>
      have hb := b.ordered
      rw [difference] at hit
      by_cases same : a = b
      · subst b
        simp only [ne_eq,not_true_eq_false,ite_false] at hit
        obtain ⟨diff,prior⟩ := ih (List.pairwise_cons.mp left).2
          (List.pairwise_cons.mp right).2 hit
        constructor
        · have inactive : ¬a.active t := by
            intro on
            have le : t ≤ a.stop := by simp [active] at on; omega
            exact diff (iff_of_false (tail_off left t le) (tail_off right t le))
          simpa only [List.mem_cons,or_and_right,exists_or,exists_eq_left,inactive,Bool.false_eq_true,false_or]
            using diff
        · intro u lt
          simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,prior u lt]
      have ne : a.start ≠ b.start ∨ a.stop ≠ b.stop := by
        cases a
        cases b
        grind
      have first : t = if a.start ≠ b.start then min a.start b.start else min a.stop b.stop := by
        by_cases h : a.start ≠ b.start
        · simp [h] at hit ⊢; omega
        · simp [h,ne.resolve_left h] at hit ⊢; omega
      have le : t ≤ a.stop ∧ t ≤ b.stop := by split at first <;> omega
      constructor
      · rw [head_coverage left t le.1,head_coverage right t le.2]
        split at first <;> omega
      · intro u lt
        rw [head_coverage left u (by omega),head_coverage right u (by omega)]
        split at first <;> omega

/-- Two ordered lists of runs with a gap between neighbors are equal if they
cover the same ticks. Adjacent windows must first be merged. -/
theorem eq_of_separated {xs ys : List Window}
    (left : xs.Pairwise (fun u v => u.stop < v.start))
    (right : ys.Pairwise (fun u v => u.stop < v.start))
    (same : ∀ t, (∃ w ∈ xs, w.active t) ↔ ∃ w ∈ ys, w.active t) : xs = ys := by
  apply (difference_none xs ys).mp
  cases h : difference xs ys with
  | none => rfl
  | some t => exact False.elim ((difference_some left right h).1 (same t))

theorem runs_eq_iff (xs ys : List Window) :
    runs xs = runs ys ↔ ∀ t, (∃ w ∈ xs, w.active t) ↔ ∃ w ∈ ys, w.active t := by
  obtain ⟨left,l⟩ := runs_spec xs
  obtain ⟨right,r⟩ := runs_spec ys
  constructor
  · intro eq t
    rw [← l t,← r t,eq]
  · intro same
    exact eq_of_separated left right fun t => (l t).trans ((same t).trans (r t).symm)

theorem runs_eq_self_iff (ws : List Window) :
    runs ws = ws ↔ ws.Pairwise (fun u v => u.stop < v.start) := by
  obtain ⟨sep,same⟩ := runs_spec ws
  exact ⟨fun eq => eq ▸ sep,fun h => eq_of_separated sep h same⟩

@[simp] theorem runs_runs (ws : List Window) : runs (runs ws) = runs ws :=
  (runs_eq_self_iff _).mpr (runs_spec ws).1

theorem runs_perm {xs ys : List Window} (h : xs.Perm ys) : runs xs = runs ys := by
  apply (runs_eq_iff xs ys).mpr
  intro t
  simp only [h.mem_iff]

/-- First tick covered by exactly one input. A handoff at a shared boundary
does not count as a change in coverage. -/
def firstDifference? (xs ys : List Window) : Option Nat := difference (runs xs) (runs ys)

theorem firstDifference?_eq_none (xs ys : List Window) :
    firstDifference? xs ys = none ↔
      ∀ t, (∃ w ∈ xs, w.active t) ↔ ∃ w ∈ ys, w.active t :=
  (difference_none _ _).trans (runs_eq_iff xs ys)

theorem firstDifference?_spec {xs ys : List Window} {t : Nat}
    (found : firstDifference? xs ys = some t) :
    (¬ ((∃ w ∈ xs, w.active t) ↔ ∃ w ∈ ys, w.active t)) ∧
      ∀ u < t, (∃ w ∈ xs, w.active u) ↔ ∃ w ∈ ys, w.active u := by
  obtain ⟨left,l⟩ := runs_spec xs
  obtain ⟨right,r⟩ := runs_spec ys
  simpa only [l,r] using difference_some left right found

/-- Dropping windows disjoint from a query preserves coverage inside it. -/
theorem active_filter_overlap (w : Window) (xs : List Window) {t : Nat} (hit : w.active t) :
    (∃ v ∈ xs.filter w.overlap, v.active t) ↔ ∃ v ∈ xs, v.active t := by
  constructor
  · rintro ⟨v,m,on⟩
    exact ⟨v,(List.mem_filter.mp m).1,on⟩
  · rintro ⟨v,m,on⟩
    exact ⟨v,List.mem_filter.mpr ⟨m,(w.shared v).mpr ⟨t,hit,on⟩⟩,on⟩

end Gamelib.Window
