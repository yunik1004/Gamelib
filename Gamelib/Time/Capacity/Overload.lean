import Gamelib.Time.Capacity.Profile
import Gamelib.Core.History

/-! Find overloaded spans and report the active tasks at each boundary. -/

namespace Gamelib.Capacity

variable {T : Type} (c : Capacity T)
variable {I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

private def overProfile :=
  ((c.profile owner bookings).filter fun p => c.limit < p.2).map Prod.fst

private theorem mem_overProfile {t : Nat} :
    t ∈ c.overProfile owner bookings ↔
      t ∈ boundaries owner bookings ∧ c.limit < c.loadAt owner bookings t := by
  simp [overProfile,List.mem_map,Prod.exists,c.mem_profile]
  grind

/-- Keep empty reports reducible by `decide` without unfolding merge sort. -/
def overloads :=
  if (boundaries owner bookings).all (fun t => c.loadAt owner bookings t ≤ c.limit)
  then [] else c.overProfile owner bookings

private theorem overloads_eq : c.overloads owner bookings = c.overProfile owner bookings := by
  unfold overloads
  split
  · rename_i all
    simp only [List.all_eq_true,decide_eq_true_eq] at all
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t mem
    obtain ⟨cut,high⟩ := (c.mem_overProfile owner bookings).mp mem
    exact Nat.not_lt.mpr (all t cut) high
  · rfl

@[csimp] private theorem overloads_fast : @overloads = @overProfile := by
  funext T c I inst owner bookings
  exact overloads_eq c owner bookings

private theorem mem_overloads {t : Nat} :
    t ∈ c.overloads owner bookings ↔
      t ∈ boundaries owner bookings ∧ c.limit < c.loadAt owner bookings t := by
  rw [overloads_eq,mem_overProfile]

private def spans (limit : Nat) : List (Nat × Nat) → List Window
  | x :: y :: rest =>
    if h : x.1 < y.1 then
      if limit < x.2 then ⟨x.1,y.1,h⟩ :: spans limit (y :: rest)
      else spans limit (y :: rest)
    else spans limit (y :: rest)
  | _ => []

private theorem mem_spans (limit : Nat) (w : Window) (xs : List (Nat × Nat))
    (sorted : xs.Pairwise (fun x y => x.1 < y.1)) :
    w ∈ spans limit xs ↔
      (∃ v, (w.start,v) ∈ xs ∧ limit < v) ∧ (∃ v, (w.stop,v) ∈ xs) ∧
      ∀ p ∈ xs, w.start < p.1 → w.stop ≤ p.1 := by
  have lt := w.ordered
  induction xs with
  | nil => simp [spans]
  | cons x xs ih =>
    cases xs with
    | nil => cases x; simp [spans]; grind
    | cons y rest =>
      obtain ⟨before,tail⟩ := List.pairwise_cons.mp sorted
      have earlier := before y (by simp)
      have after := (List.pairwise_cons.mp tail).1
      have eq : w = (⟨x.1,y.1,earlier⟩ : Window) ↔ w.start = x.1 ∧ w.stop = y.1 := by
        cases w; simp
      have casesW : w ∈ spans limit (x::y::rest) ↔
          (w.start = x.1 ∧ w.stop = y.1 ∧ limit < x.2) ∨ w ∈ spans limit (y::rest) := by
        rw [spans,dite_eq_left earlier]
        split <;> (try simp only [List.mem_cons,eq]) <;> grind
      rw [casesW]
      specialize ih tail
      simp only [ih]
      constructor
      · rintro (⟨a,b,h⟩ | ⟨⟨v,m,h⟩,⟨u,n⟩,ok⟩)
        · refine ⟨⟨x.2,by simp [a],h⟩,⟨y.2,by simp [b]⟩,?_⟩
          intro p mem
          rcases List.mem_cons.mp mem with rfl|mem
          · omega
          rcases List.mem_cons.mp mem with rfl|mem
          · omega
          · have := after p mem; omega
        · refine ⟨⟨v,List.mem_cons_of_mem _ m,h⟩,⟨u,List.mem_cons_of_mem _ n⟩,?_⟩
          intro p mem
          rcases List.mem_cons.mp mem with rfl|mem
          · have := before _ m; simp at this; omega
          · exact ok p mem
      · rintro ⟨⟨v,m,h⟩,⟨u,n⟩,ok⟩
        have stop : (w.stop,u) ∈ y::rest := by
          rcases List.mem_cons.mp n with rfl|mem
          · rcases List.mem_cons.mp m with eq|mem
            · simp at eq; omega
            · have := before _ mem; simp at this; omega
          · exact mem
        rcases List.mem_cons.mp m with rfl|mem
        · left
          simp only at earlier
          have le := ok y (by simp) earlier
          rcases List.mem_cons.mp stop with rfl|mem
          · exact ⟨rfl,rfl,h⟩
          · have := after _ mem; simp at this; omega
        · exact Or.inr ⟨⟨v,mem,h⟩,⟨u,stop⟩,fun p hp => ok p (List.mem_cons_of_mem _ hp)⟩

/-- Overloaded intervals split at every booking boundary, in time order. -/
def overloadSpans := spans c.limit (c.profile owner bookings)

theorem mem_overloadSpans (w : Window) :
    w ∈ c.overloadSpans owner bookings ↔
      w.start ∈ c.overloads owner bookings ∧ w.stop ∈ boundaries owner bookings ∧
      ∀ n ∈ boundaries owner bookings, w.start < n → w.stop ≤ n := by
  rw [overloadSpans,mem_spans _ _ _ (c.profile_order owner bookings),mem_overloads]
  simp only [Prod.forall,c.mem_profile]
  constructor
  · rintro ⟨⟨_,⟨a,rfl⟩,hi⟩,⟨_,b,_⟩,ok⟩
    exact ⟨⟨a,hi⟩,b,fun n hn => ok n _ ⟨hn,rfl⟩⟩
  · rintro ⟨⟨a,hi⟩,b,ok⟩
    exact ⟨⟨_,⟨a,rfl⟩,hi⟩,⟨_,b,rfl⟩,fun n _ hn => ok n hn.1⟩

/-- Drop bookings outside the range of sample times for a group of windows.
Filtering preserves input order and repeated tasks. -/
private def relevant (ws : List Window) :=
  let starts := ws.map Window.start
  if h : starts = [] then [] else
    let lo := starts.min h
    let hi := starts.max h
    bookings.filter fun b => b.owner == owner && b.slot.start ≤ hi && lo < b.slot.stop

private theorem relevant_active {w : Window} {ws : List Window} (mem : w ∈ ws) :
    activeAt owner (relevant owner bookings ws) w.start = activeAt owner bookings w.start := by
  have inside : w.start ∈ ws.map Window.start := List.mem_map_of_mem mem
  have low := List.min_le_of_mem inside
  have high := List.le_max_of_mem inside
  unfold relevant
  rw [dite_eq_right (List.ne_nil_of_mem inside)]
  unfold activeAt
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro b _
  simp [Window.active]
  grind

private def attach (ws : List Window) : List (Window × List T) :=
  ws.map fun w => (w,activeAt owner bookings w.start)

/-- Split by time and keep only candidates for each half. The recursion
budget affects work only. Every leaf uses the same exact membership test. -/
private def gather (owner : I) (bookings : List (Booking I T)) (ws : List Window) : Nat → List (Window × List T)
  | 0 => attach owner bookings ws
  | fuel+1 =>
    let mid := ws.length / 2
    if mid < 4 then attach owner bookings ws else
      let candidates := relevant owner bookings ws
      gather owner candidates (ws.take mid) fuel ++ gather owner candidates (ws.drop mid) fuel

private theorem gather_eq (ws : List Window) (fuel : Nat) :
    gather owner bookings ws fuel = attach owner bookings ws := by
  induction fuel generalizing bookings ws with
  | zero => rfl
  | succ fuel ih =>
    rw [gather]
    split
    · rfl
    · simp only [ih]
      unfold attach
      rw [← List.map_append,List.take_append_drop]
      exact List.map_congr_left fun _ mem => by simp [relevant_active owner bookings mem]

def overloadWindows :=
  let ws := c.overloadSpans owner bookings
  gather owner bookings ws ws.length.log2

private theorem mem_window {w : Window} {ts : List T} :
    (w,ts) ∈ c.overloadWindows owner bookings ↔
      w ∈ c.overloadSpans owner bookings ∧ activeAt owner bookings w.start = ts := by
  simp [overloadWindows,gather_eq,attach]; grind

private theorem active_bounds {t : Nat} (h : activeAt owner bookings t ≠ []) :
    (∃ n ∈ boundaries owner bookings, n ≤ t) ∧
    (∃ n ∈ boundaries owner bookings, t < n) := by
  simp [activeAt,List.filter_eq_nil_iff,Window.active] at h
  obtain ⟨b,hb,e,lo,hi⟩ := h
  simp [boundaries]
  exact ⟨⟨_,⟨b,⟨hb,e⟩,Or.inl rfl⟩,lo⟩,⟨_,⟨b,⟨hb,e⟩,Or.inr rfl⟩,hi⟩⟩

theorem overloadWindows_iff (t : Nat) (tasks : List T) :
    (∃ w : Window, (w,tasks) ∈ c.overloadWindows owner bookings ∧ w.active t) ↔
      c.limit < c.loadAt owner bookings t ∧ tasks = activeAt owner bookings t := by
  constructor
  · rintro ⟨w,mem,active⟩
    obtain ⟨span,rfl⟩ := (c.mem_window owner bookings).mp mem
    obtain ⟨over,_,next⟩ := (c.mem_overloadSpans owner bookings w).mp span
    simp [Window.active] at active
    have same := activeAt_stable owner bookings (t := t) (u := w.start) (by
      intro n cut
      have := next n cut
      omega)
    rw [same,loadAt,same]
    exact ⟨((c.mem_overloads owner bookings).mp over).2,rfl⟩
  · rintro ⟨high,rfl⟩
    have nonempty : activeAt owner bookings t ≠ [] := by
      intro empty
      simp [loadAt,empty,load] at high
    obtain ⟨hit,stop,cut,gt⟩ := active_bounds owner bookings nonempty
    obtain ⟨start,mem,le,stable⟩ := boundaryRepresentative _ _ hit
    have same := activeAt_stable owner bookings stable
    have over : start ∈ c.overloads owner bookings :=
      (c.mem_overloads owner bookings).mpr ⟨mem,by simpa [loadAt,same] using high⟩
    let later := (boundaries owner bookings).filter (start < ·)
    have ne : later ≠ [] := List.ne_nil_of_mem (show stop ∈ later from
      List.mem_filter.mpr ⟨cut,decide_eq_true (by omega)⟩)
    obtain ⟨bound,lt⟩ := List.mem_filter.mp (List.min_mem ne)
    have endAfter : t < later.min ne := by
      have rel := stable _ bound
      have : start < later.min ne := of_decide_eq_true lt
      omega
    refine ⟨⟨start,later.min ne,by omega⟩,?_,by simp [Window.active,le,endAfter]⟩
    rw [mem_window,mem_overloadSpans]
    exact ⟨⟨over,bound,fun _ hn lt => List.min_le_of_mem
      (List.mem_filter.mpr ⟨hn,decide_eq_true lt⟩)⟩,same.symm⟩

/-- Test overload at a tick without materializing the active task lists. -/
theorem overloadSpans_iff (t : Nat) :
    (∃ w ∈ c.overloadSpans owner bookings, w.active t) ↔
      c.limit < c.loadAt owner bookings t := by
  constructor
  · rintro ⟨w,mem,on⟩
    exact ((c.overloadWindows_iff owner bookings t _).mp
      ⟨w,(c.mem_window owner bookings).mpr ⟨mem,rfl⟩,on⟩).1
  · intro high
    obtain ⟨w,mem,on⟩ := (c.overloadWindows_iff owner bookings t _).mpr ⟨high,rfl⟩
    exact ⟨w,((c.mem_window owner bookings).mp mem).1,on⟩

private theorem window_edges {w : Window} {ts : List T}
    (h : (w,ts) ∈ c.overloadWindows owner bookings) :
    w.start ∈ boundaries owner bookings ∧ w.stop ∈ boundaries owner bookings ∧
    ∀ n ∈ boundaries owner bookings, w.start < n → w.stop ≤ n := by
  have span := ((c.mem_window owner bookings).mp h).1
  obtain ⟨over,rest⟩ := (c.mem_overloadSpans owner bookings w).mp span
  exact ⟨((c.mem_overloads owner bookings).mp over).1,rest⟩

/-- Distinct reported windows cannot charge the same tick. -/
theorem overloadWindows_unique {a b : Window} {xs ys : List T} {t : Nat}
    (ha : (a,xs) ∈ c.overloadWindows owner bookings) (ta : a.active t)
    (hb : (b,ys) ∈ c.overloadWindows owner bookings) (tb : b.active t) :
    a = b ∧ xs = ys := by
  have xa := ((c.overloadWindows_iff owner bookings t xs).mp ⟨a,ha,ta⟩).2
  have xb := ((c.overloadWindows_iff owner bookings t ys).mp ⟨b,hb,tb⟩).2
  refine ⟨?_,xa.trans xb.symm⟩
  obtain ⟨a0,a1,an⟩ := c.window_edges owner bookings ha
  obtain ⟨b0,b1,bn⟩ := c.window_edges owner bookings hb
  simp [Window.active] at ta tb
  have starts : a.start = b.start := by
    have := an _ b0
    have := bn _ a0
    omega
  have stops := Nat.le_antisymm (an _ b1 (by omega)) (bn _ a1 (by omega))
  cases a; cases b; simp_all

theorem overloads_iff : c.overloads owner bookings = [] ↔
    ∀ t, c.load (activeAt owner bookings t) ≤ c.limit := by
  constructor
  · intro empty t
    apply Nat.le_of_not_gt
    intro high
    obtain ⟨w,mem,_⟩ := (c.overloadWindows_iff owner bookings t _).mpr ⟨high,rfl⟩
    have over := ((c.mem_overloadSpans owner bookings w).mp
      ((c.mem_window owner bookings).mp mem).1).1
    simp [empty] at over
  · intro all
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t mem
    exact Nat.not_lt.mpr (all t) ((c.mem_overloads owner bookings).mp mem).2

end Gamelib.Capacity
