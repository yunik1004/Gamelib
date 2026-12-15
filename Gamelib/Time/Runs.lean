import Gamelib.Time.Capacity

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
    have sep : w = v ∨ w.stop < v.start ∨ v.stop < w.start :=
      List.Pairwise.forall_of_forall_of_flip (R := fun a b => a = b ∨ a.stop < b.start ∨ b.stop < a.start)
        (fun _ _ => Or.inl rfl) (gaps.imp fun h => Or.inr (Or.inl h))
        (gaps.imp fun h => Or.inr (Or.inr h)) m n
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

private def charges (ws : List Window) (width : Nat) : List (Booking Unit Nat) :=
  if h : 0 < width then
    (onsets ws).map fun s => ⟨(),s,⟨s,s+width,by omega⟩⟩
  else []

private theorem charges_active (ws : List Window) (width t : Nat) :
    Capacity.activeAt () (charges ws width) t = recentOnsets ws width t := by
  unfold charges
  split
  · simp [Capacity.activeAt,List.filter_map,Function.comp_def,active,recentOnsets]
  · have : width = 0 := by omega
    simp [Capacity.activeAt,recentOnsets,this,List.filter_eq_nil_iff]

/-- Report each over-limit interval with the starts responsible for it.
A zero-width window counts no starts. -/
def onsetOverloads (ws : List Window) (width limit : Nat) : List (Window × List Nat) :=
  (Capacity.mk limit (fun _ => 1)).overloadWindows () (charges ws width)

theorem onsetOverloads_iff (ws : List Window) (width limit t : Nat) (starts : List Nat) :
    (∃ w, (w,starts) ∈ onsetOverloads ws width limit ∧ w.active t) ↔
      limit < (recentOnsets ws width t).length ∧ starts = recentOnsets ws width t := by
  rw [onsetOverloads,Capacity.overloadWindows_iff,Capacity.loadAt,charges_active]
  simp [Capacity.load,List.map_const',List.sum_replicate_nat]

end Gamelib.Window
