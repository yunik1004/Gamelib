import Gamelib.Core.Grouping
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

private theorem activeKey {I K : Type} [DecidableEq I] (owner : I) (k : K) (ws : List Window) (t : Nat)
    (sep : ws.Pairwise (fun a b => a.stop < b.start)) :
    Capacity.activeAt owner (ws.map fun w => (⟨owner,k,w⟩ : Booking I K)) t =
      if ws.any (·.active t) then [k] else [] := by
  induction ws with
  | nil => simp [Capacity.activeAt]
  | cons w ws ih =>
    obtain ⟨later,rest⟩ := List.pairwise_cons.mp sep
    unfold Capacity.activeAt at ih ⊢
    simp only [List.map_cons,List.filter_cons,beq_self_eq_true,Bool.true_and,List.any_cons]
    by_cases on : w.active t
    · have miss : ¬ws.any (·.active t) := by
        rintro hit
        obtain ⟨v,m,h⟩ := List.any_eq_true.mp hit
        have := later v m
        simp [active] at on h
        omega
      simp [on,ih rest,miss]
    · simp [on,ih rest]

section
variable {I K A : Type} [Ord K] [BEq K] [Hashable K]
  (owner : I) (rows : List A) (key : A → K) (spans : A → List Window)

/-- Merge coverage per key before counting concurrent tasks. Keys follow their
first appearance in the input, even when that row has no active windows. -/
def bookingsBy : List (Booking I K) :=
  let groups := groupByKey key rows
  (distinctFirst (rows.map key)).flatMap fun k =>
    (runs ((groups.getD k []).flatMap spans)).map fun w => ⟨owner,k,w⟩

variable [DecidableEq I] [Std.TransOrd K] [Std.LawfulEqOrd K] [LawfulBEq K]

theorem activeAt_bookingsBy (t : Nat) :
    Capacity.activeAt owner (bookingsBy owner rows key spans) t =
      (rows.map key).eraseDups.filter fun k =>
        rows.any fun x => key x == k && (spans x).any (·.active t) := by
  simp only [bookingsBy,distinctFirst_eq,groupByKey_lookup]
  induction (rows.map key).eraseDups with
  | nil => simp [Capacity.activeAt]
  | cons k ks ih =>
    let ws := (rows.filter fun x => key x == k).flatMap spans
    have same : (runs ws).any (·.active t) =
        rows.any fun x => key x == k && (spans x).any (·.active t) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,(runs_spec ws).2,ws,List.mem_flatMap,List.mem_filter,
        Bool.and_eq_true]
      grind
    have one := activeKey owner k (runs ws) t (runs_spec ws).1
    rw [same] at one
    unfold Capacity.activeAt at ih one ⊢
    rw [List.flatMap_cons,List.filter_append,List.map_append,one,ih,List.filter_cons]
    split <;> simp

theorem mem_activeAt_bookingsBy (t : Nat) (k : K) :
    k ∈ Capacity.activeAt owner (bookingsBy owner rows key spans) t ↔
      ∃ x ∈ rows, key x = k ∧ ∃ w ∈ spans x, w.active t := by
  rw [activeAt_bookingsBy]
  simp only [List.mem_filter,List.mem_eraseDups,List.mem_map,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq]
  exact ⟨And.right,fun h => ⟨by obtain ⟨x,m,e,_⟩ := h; exact ⟨x,m,e⟩,h⟩⟩

theorem activeAt_bookingsBy_nodup (t : Nat) :
    (Capacity.activeAt owner (bookingsBy owner rows key spans) t).Nodup := by
  rw [activeAt_bookingsBy]
  exact (eraseDups_nodup_of_lawful (rows.map key)).filter _

end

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

/-- Sum the lengths of disjoint runs. Use runs first if windows can overlap. -/
def totalTicks (ws : List Window) := (ws.map fun s => s.stop - s.start).sum

theorem totalTicks_eq (ws : List Window) (gaps : ws.Pairwise (fun a b => a.stop < b.start))
    (w : Window) (p : Nat → Bool)
    (same : ∀ t, (∃ s ∈ ws, s.active t) ↔ w.active t ∧ p t) :
    totalTicks ws = ((List.range' w.start (w.stop-w.start)).filter p).length := by
  let ticks := fun s : Window => List.range' s.start (s.stop-s.start)
  have mem (s : Window) (t : Nat) : t ∈ ticks s ↔ s.active t := by
    simp [ticks,List.mem_range',active]
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · intro h; exact ⟨t-s.start,by omega,by omega⟩
  have distinct : (ws.flatMap ticks).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => List.nodup_range',gaps.imp ?_⟩
    intro a b h x mx y my
    have hx := (mem a x).mp mx
    have hy := (mem b y).mp my
    simp [active] at hx hy
    omega
  have eq (t : Nat) : t ∈ ws.flatMap ticks ↔ t ∈ (ticks w).filter p := by
    simp only [List.mem_flatMap,mem,List.mem_filter,same]
  have len : totalTicks ws = (ws.flatMap ticks).length := by
    simp [totalTicks,List.length_flatMap,ticks]
  rw [len]
  exact Nat.le_antisymm (distinct.length_le_of_subset fun {t} => (eq t).mp)
    (List.Nodup.length_le_of_subset (List.Pairwise.filter p (List.nodup_range' 1)) fun {t} => (eq t).mpr)

/-- A zero-duration requirement always passes. Merge touching windows before checking. -/
def continuous (ws : List Window) (need : Nat) :=
  need == 0 || ws.any (fun w => need ≤ w.stop-w.start)

private theorem coveringRun (ws : List Window) (gaps : ws.Pairwise (fun a b => a.stop < b.start))
    (need start : Nat) (zero : need ≠ 0)
    (h : ∀ t, start ≤ t → t < start+need → ∃ s ∈ ws, s.active t) :
    ∃ s ∈ ws, s.start ≤ start ∧ need ≤ s.stop-s.start := by
  obtain ⟨s,m,on⟩ := h start (Nat.le_refl _) (by omega)
  simp [active] at on
  refine ⟨s,m,on.1,?_⟩
  by_cases long : start+need ≤ s.stop
  · omega
  obtain ⟨v,n,hv⟩ := h s.stop (by omega) (by omega)
  simp [active] at hv
  have sep : ∀ a ∈ ws, ∀ b ∈ ws, a = b ∨ a.stop < b.start ∨ b.stop < a.start := by
    intro a ma b mb
    exact List.Pairwise.forall_of_forall_of_flip
      (R := fun x y : Window => x = y ∨ x.stop < y.start ∨ y.stop < x.start)
      (fun _ _ => .inl rfl) (gaps.imp fun h => .inr (.inl h))
      (gaps.imp fun h => .inr (.inr h)) ma mb
  rcases sep s m v n with rfl | e | e <;> omega

theorem continuous_iff (ws : List Window) (gaps : ws.Pairwise (fun a b => a.stop < b.start))
    (need : Nat) :
    continuous ws need ↔ ∃ start, ∀ t, start ≤ t → t < start+need → ∃ s ∈ ws, s.active t := by
  simp only [continuous,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨s,m,h⟩)
    · exact ⟨0,fun t lo hi => by omega⟩
    · exact ⟨s.start,fun t lo hi => ⟨s,m,by simp [active]; omega⟩⟩
  · rintro ⟨start,h⟩
    by_cases zero : need = 0
    · exact .inl zero
    obtain ⟨s,m,_,len⟩ := coveringRun ws gaps need start zero h
    exact .inr ⟨s,m,len⟩

/-- Earliest start of uninterrupted coverage. A zero-length request starts at zero.
Overlapping and touching input windows may contribute to the same run. -/
def firstContinuous? (ws : List Window) (need : Nat) : Option Nat :=
  if need = 0 then some 0
  else (((runs ws).filter fun s => need ≤ s.stop-s.start).map start).min?

theorem firstContinuous?_spec (ws : List Window) (need : Nat) :
    let covers := fun a => ∀ t, a ≤ t → t < a+need → ∃ s ∈ ws, s.active t
    match firstContinuous? ws need with
    | none => ∀ a, ¬covers a
    | some a => covers a ∧ ∀ b, covers b → a ≤ b := by
  simp only [firstContinuous?]
  by_cases nz : need = 0
  · rw [ite_eq_left nz]
    exact ⟨fun t lo hi => by omega,fun b _ => Nat.zero_le _⟩
  rw [ite_eq_right nz]
  let starts := ((runs ws).filter fun s => need ≤ s.stop-s.start).map start
  have witness (a : Nat) (h : ∀ t, a ≤ t → t < a+need → ∃ s ∈ ws, s.active t) :
      ∃ b ∈ starts, b ≤ a := by
    obtain ⟨s,m,le,len⟩ := coveringRun _ (runs_spec ws).1 need a nz
      (fun t lo hi => ((runs_spec ws).2 t).mpr (h t lo hi))
    exact ⟨_,List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨m,decide_eq_true len⟩,rfl⟩,le⟩
  cases eq : starts.min? with
  | none =>
    intro a h
    obtain ⟨b,m,_⟩ := witness a h
    simp [List.min?_eq_none_iff.mp eq] at m
  | some a =>
    obtain ⟨m,least⟩ := List.min?_eq_some_iff.mp eq
    constructor
    · intro t lo hi
      obtain ⟨s,hs,e⟩ := List.mem_map.mp m
      obtain ⟨mem,len⟩ := List.mem_filter.mp hs
      exact ((runs_spec ws).2 t).mp ⟨s,mem,by simp [active]; simp at len; omega⟩
    · intro b h
      obtain ⟨c,mc,le⟩ := witness b h
      exact Nat.le_trans (least c mc) le

private def gapPiece (lo hi : Nat) : List Window :=
  if h : lo < hi then [⟨lo,hi,h⟩] else []

private theorem gapPiece_iff (lo hi t : Nat) :
    (∃ s ∈ gapPiece lo hi, s.active t) ↔ lo ≤ t ∧ t < hi := by
  unfold gapPiece
  split <;> simp [active] <;> omega

private def scanGaps (lo hi : Nat) : List Window → List Window
  | [] => gapPiece lo hi
  | s :: rest => gapPiece lo (min hi s.start) ++ scanGaps (max lo s.stop) hi rest

private theorem scanGaps_spec (lo hi : Nat) (ws : List Window)
    (order : ws.Pairwise (fun a b => a.stop < b.start)) :
    (scanGaps lo hi ws).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ s ∈ scanGaps lo hi ws, s.active t) ↔
      lo ≤ t ∧ t < hi ∧ ¬∃ s ∈ ws, s.active t := by
  induction ws generalizing lo with
  | nil =>
    rw [scanGaps]
    exact ⟨by unfold gapPiece; split <;> simp,by simp [gapPiece_iff]⟩
  | cons s rest ih =>
    obtain ⟨later,ordered⟩ := List.pairwise_cons.mp order
    obtain ⟨sep,same⟩ := ih (max lo s.stop) ordered
    have ord := s.ordered
    rw [scanGaps,List.pairwise_append]
    constructor
    · refine ⟨by unfold gapPiece; split <;> simp,sep,?_⟩
      intro a ma b mb
      have bound := ((same b.start).mp ⟨b,mb,by simp [active,b.ordered]⟩).1
      unfold gapPiece at ma
      split at ma
      · obtain rfl := List.mem_singleton.mp ma
        simp; omega
      · simp at ma
    · intro t
      simp only [List.mem_append,List.mem_cons,or_and_right,exists_or,exists_eq_left,
        gapPiece_iff,same]
      by_cases before : t < s.start
      · have miss : ¬∃ u ∈ rest, u.active t := by
          rintro ⟨u,m,h⟩
          have := later u m
          simp [active] at h
          omega
        simp only [miss]; simp [active]; omega
      · by_cases hit : ∃ u ∈ rest, u.active t <;> simp only [hit] <;> simp [active] <;> omega

/-- Maximal gaps in coverage inside the half-open query. -/
def gaps (w : Window) (ws : List Window) := scanGaps w.start w.stop (runs ws)

theorem gaps_spec (w : Window) (ws : List Window) :
    (w.gaps ws).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ s ∈ w.gaps ws, s.active t) ↔ w.active t ∧ ¬∃ s ∈ ws, s.active t := by
  obtain ⟨sep,same⟩ := scanGaps_spec w.start w.stop _ (runs_spec ws).1
  refine ⟨sep,fun t => ?_⟩
  rw [gaps,same,(runs_spec ws).2]
  simp [active,and_assoc]

private def preferRun (a b : Window) : Window :=
  if b.stop-b.start > a.stop-a.start ∨
      (b.stop-b.start = a.stop-a.start ∧ b.start < a.start) then b else a

private theorem preferRun_spec (a : Window) (ws : List Window) :
    let best := ws.foldl preferRun a
    best ∈ a :: ws ∧ ∀ v ∈ a :: ws,
      v.stop-v.start ≤ best.stop-best.start ∧
      (v.stop-v.start = best.stop-best.start → best.start ≤ v.start) := by
  induction ws generalizing a with
  | nil => simp; omega
  | cons b ws ih =>
    obtain ⟨m,bound⟩ := ih (preferRun a b)
    have h := bound _ (List.mem_cons_self ..)
    simp only [List.foldl_cons,List.mem_cons]
    constructor
    · rcases List.mem_cons.mp m with eq | tail
      · rw [eq]; unfold preferRun; split <;> simp
      · exact .inr (.inr tail)
    · intro v hv
      have pair : ∀ x ∈ [a,b], x.stop-x.start ≤ (preferRun a b).stop-(preferRun a b).start ∧
          (x.stop-x.start = (preferRun a b).stop-(preferRun a b).start →
            (preferRun a b).start ≤ x.start) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro x (rfl | rfl) <;> unfold preferRun <;> split <;> omega
      rcases hv with ha | hb | tail
      · have := pair v (by simp [ha]); omega
      · have := pair v (by simp [hb]); omega
      · exact bound _ (List.mem_cons_of_mem _ tail)

/-- Longest uninterrupted interval covered by the input, earliest on ties. -/
def longestRun? (ws : List Window) : Option Window :=
  match runs ws with
  | [] => none
  | w :: rest => some (rest.foldl preferRun w)

theorem longestRun?_spec (ws : List Window) :
    let covered := fun w : Window => ∀ t, w.active t → ∃ s ∈ ws, s.active t
    match longestRun? ws with
    | none => ∀ t, ¬∃ s ∈ ws, s.active t
    | some w => covered w ∧ ∀ v : Window, covered v →
        v.stop-v.start ≤ w.stop-w.start ∧
        (v.stop-v.start = w.stop-w.start → w.start ≤ v.start) := by
  obtain ⟨gaps,same⟩ := runs_spec ws
  simp only [longestRun?]
  cases eq : runs ws with
  | nil => simp [← same,eq]
  | cons w rest =>
    obtain ⟨mem,bound⟩ := preferRun_spec w rest
    rw [eq] at gaps
    simp only [eq] at same
    constructor
    · exact fun t on => (same t).mp ⟨_,mem,on⟩
    · intro v hv
      have ord := v.ordered
      obtain ⟨s,m,le,len⟩ := coveringRun _ gaps (v.stop-v.start) v.start (by omega)
        (fun t lo hi => (same t).mpr (hv t (by simp [active]; omega)))
      have := bound s m
      omega

section
variable (sample : Nat → Bool) (classify : Window → Option Bool)

private def samplePieces (w : Window) : List Window :=
  match classify w with
  | some hit => if hit then [w] else []
  | none =>
    if h : w.start+1 < w.stop then
      let m := (w.start+w.stop)/2
      samplePieces ⟨w.start,m,by omega⟩ ++ samplePieces ⟨m,w.stop,by omega⟩
    else if sample w.start then [w] else []
termination_by w.stop - w.start
decreasing_by all_goals omega

variable (sound : ∀ w b, classify w = some b → ∀ t, w.active t → sample t = b)
include sound in
private theorem samplePieces_iff (w : Window) (t : Nat) :
    (∃ v ∈ samplePieces sample classify w, v.active t) ↔ w.active t ∧ sample t := by
  rw [samplePieces]
  cases h : classify w with
  | some b =>
    have same := sound w b h t
    cases b <;> simp <;> grind
  | none =>
    simp only
    split
    · simp only [List.mem_append,or_and_right,exists_or]
      rw [samplePieces_iff,samplePieces_iff]
      simp only [active,Bool.and_eq_true,decide_eq_true_eq]
      grind
    · have eq (on : w.active t) : t = w.start := by simp [active] at on; omega
      split <;> simp <;> grind
termination_by w.stop - w.start
decreasing_by all_goals omega

/-- Find maximal runs of passing ticks. A classifier can decide an entire
window or return none to split it. Unresolved single ticks use the sample. -/
def sampleRuns (w : Window) := runs (samplePieces sample classify w)

include sound in
theorem sampleRuns_spec (w : Window) :
    (sampleRuns sample classify w).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ v ∈ sampleRuns sample classify w, v.active t) ↔ w.active t ∧ sample t :=
  ⟨(runs_spec _).1,fun t => ((runs_spec _).2 t).trans (samplePieces_iff sample classify sound w t)⟩

end

private def prependOverlap (a b : Window) (tail : List Window) :=
  if h : max a.start b.start < min a.stop b.stop then
    ⟨max a.start b.start,min a.stop b.stop,h⟩ :: tail
  else tail

private theorem prependOverlap_iff (a b : Window) (tail : List Window) (t : Nat) :
    (∃ v ∈ prependOverlap a b tail, v.active t) ↔
      (a.active t ∧ b.active t) ∨ ∃ v ∈ tail, v.active t := by
  unfold prependOverlap
  split <;> simp [active] <;> grind

private def sweep : List Window → List Window → List Window
  | [], _ | _, [] => []
  | a::as, b::bs =>
    if a.stop ≤ b.stop then prependOverlap a b (sweep as (b::bs))
    else prependOverlap a b (sweep (a::as) bs)
termination_by xs ys => xs.length + ys.length

private theorem later {a : Window} {xs : List Window}
    (sep : (a::xs).Pairwise (fun u v => u.stop < v.start)) {t : Nat}
    (hit : ∃ x ∈ xs, x.active t) : a.stop < t := by
  obtain ⟨x,m,on⟩ := hit
  have := (List.pairwise_cons.mp sep).1 x m
  simp [active] at on
  omega

private theorem sweep_iff (xs ys : List Window)
    (left : xs.Pairwise (fun u v => u.stop < v.start))
    (right : ys.Pairwise (fun u v => u.stop < v.start)) (t : Nat) :
    (∃ v ∈ sweep xs ys, v.active t) ↔
      (∃ v ∈ xs, v.active t) ∧ ∃ v ∈ ys, v.active t := by
  match xs,ys with
  | [], _ => simp [sweep]
  | _::_, [] => simp [sweep]
  | a::as,b::bs =>
    have l := later (t := t) left
    have r := later (t := t) right
    rw [sweep]
    split
    · rw [prependOverlap_iff,sweep_iff as (b::bs) (List.pairwise_cons.mp left).2 right]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
      have stop : a.active t → t < a.stop := by simp [active]
      grind
    · rw [prependOverlap_iff,sweep_iff (a::as) bs left (List.pairwise_cons.mp right).2]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
      have stop : b.active t → t < b.stop := by simp [active]
      grind
termination_by xs.length + ys.length

private theorem prepend_separated (a b : Window) (tail : List Window)
    (sep : tail.Pairwise (fun u v => u.stop < v.start))
    (after : ∀ v ∈ tail, min a.stop b.stop < v.start) :
    (prependOverlap a b tail).Pairwise (fun u v => u.stop < v.start) := by
  unfold prependOverlap
  split
  · exact List.pairwise_cons.mpr ⟨after,sep⟩
  · exact sep

private theorem sweep_separated (xs ys : List Window)
    (left : xs.Pairwise (fun u v => u.stop < v.start))
    (right : ys.Pairwise (fun u v => u.stop < v.start)) :
    (sweep xs ys).Pairwise (fun u v => u.stop < v.start) := by
  have start (v : Window) : v.active v.start := by simp [active,v.ordered]
  match xs,ys with
  | [], _ => simp [sweep]
  | _::_, [] => simp [sweep]
  | a::as,b::bs =>
    have l := (List.pairwise_cons.mp left).2
    have r := (List.pairwise_cons.mp right).2
    rw [sweep]
    split
    · apply prepend_separated _ _ _ (sweep_separated as (b::bs) l right)
      intro v m
      have := later left ((sweep_iff _ _ l right _).mp ⟨v,m,start v⟩).1
      omega
    · apply prepend_separated _ _ _ (sweep_separated (a::as) bs left r)
      intro v m
      have := later right ((sweep_iff _ _ left r _).mp ⟨v,m,start v⟩).2
      omega
termination_by xs.length + ys.length

/-- Maximal runs covered by both inputs. Normalize before advancing the
earlier ending interval, so duplicates and overlapping entries count once. -/
def commonRuns (xs ys : List Window) := sweep (runs xs) (runs ys)

theorem commonRuns_iff (xs ys : List Window) (t : Nat) :
    (∃ v ∈ commonRuns xs ys, v.active t) ↔
      (∃ v ∈ xs, v.active t) ∧ ∃ v ∈ ys, v.active t := by
  rw [commonRuns,sweep_iff _ _ (runs_spec xs).1 (runs_spec ys).1,
    (runs_spec xs).2,(runs_spec ys).2]

theorem commonRuns_separated (xs ys : List Window) :
    (commonRuns xs ys).Pairwise (fun a b => a.stop < b.start) :=
  sweep_separated _ _ (runs_spec xs).1 (runs_spec ys).1

@[simp] theorem commonRuns_nil (xs : List Window) : commonRuns xs [] = [] := by
  unfold commonRuns
  cases runs xs <;> simp [runs,sweep]

end Gamelib.Window
