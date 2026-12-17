import Gamelib.Core.Foundation.Sum
import Gamelib.Time.Runs.Merge

/-! Measure total coverage and find the first or longest uninterrupted run. -/

namespace Gamelib.Window

/-- Sum the lengths of disjoint runs. Use runs first if windows can overlap. -/
def totalTicks (ws : List Window) := sumBy (fun s => s.stop - s.start) ws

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
  rcases separated_cases gaps m n with rfl | e | e <;> omega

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

/-- Check total exposure and the longest uninterrupted run. Supply maximal
runs in chronological order with a gap between consecutive runs. -/
def meetsDuration (ws : List Window) (total uninterrupted : Nat) : Bool :=
  total ≤ totalTicks ws && continuous ws uninterrupted

theorem meetsDuration_iff (ws : List Window) (gaps : ws.Pairwise (fun a b => a.stop < b.start))
    (w : Window) (p : Nat → Bool)
    (same : ∀ t, (∃ s ∈ ws, s.active t) ↔ w.active t ∧ p t) (total uninterrupted : Nat) :
    meetsDuration ws total uninterrupted ↔
      total ≤ ((List.range' w.start (w.stop-w.start)).filter p).length ∧
      ∃ start, ∀ t, start ≤ t → t < start+uninterrupted → w.active t ∧ p t := by
  simp only [meetsDuration,Bool.and_eq_true,decide_eq_true_eq,totalTicks_eq ws gaps w p same,
    continuous_iff ws gaps,same]

end Gamelib.Window
