import Gamelib.Time.Schedule
import Gamelib.Time.BookingIndex
import Gamelib.Core.History
import Gamelib.Logic.Ranking

namespace Gamelib

/-- A shared resource has a fixed limit and nonnegative demand per task. -/
structure Capacity (T : Type) where
  limit : Nat
  cost : T → Nat := fun _ => 1

namespace Capacity
variable {T : Type} (c : Capacity T)

def load (tasks : List T) := (tasks.map c.cost).sum

/-- Admit tasks in priority order. An oversized task leaves capacity for later tasks. -/
private def takeWithin (available : Nat) : List T → List T
  | [] => []
  | t::ts => if c.cost t ≤ available then t::takeWithin (available-c.cost t) ts
    else takeWithin available ts

private theorem takeWithin_bound (available : Nat) (tasks : List T) :
    c.load (c.takeWithin available tasks) ≤ available := by
  induction tasks generalizing available with
  | nil => simp [takeWithin,load]
  | cons t ts ih =>
    rw [takeWithin]
    split
    · have h := ih (available-c.cost t)
      simp only [load,List.map_cons,List.sum_cons] at h ⊢
      omega
    · exact ih available

def select (tasks : List T) (keys : List (T → T → Ordering) := []) :=
  c.takeWithin c.limit (tasks.mergeSort (preferBy keys))

theorem select_bound (tasks : List T) (keys : List (T → T → Ordering)) :
    c.load (c.select tasks keys) ≤ c.limit := c.takeWithin_bound _ _

private theorem takeWithin_sublist (available : Nat) (tasks : List T) :
    (c.takeWithin available tasks).Sublist tasks := by
  induction tasks generalizing available with
  | nil => exact .slnil
  | cons t ts ih =>
    rw [takeWithin]
    split
    · exact (ih _).cons_cons t
    · exact (ih _).cons t

theorem select_sublist (tasks : List T) (keys : List (T → T → Ordering)) :
    (c.select tasks keys).Sublist (tasks.mergeSort (preferBy keys)) := c.takeWithin_sublist _ _

variable {I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

def activeAt (t : Nat) :=
  (bookings.filter fun b => b.owner == owner && b.slot.active t).map Booking.task

def boundaries :=
  (bookings.filter (·.owner == owner) |>.flatMap fun b => [b.slot.start,b.slot.stop]).eraseDups

/-- Prepare a lookup once when sampling multiple times on the same calendar. -/
def index : BookingIndex T := ⟨activeAt owner bookings⟩

theorem lookup_index : (index owner bookings).lookup = activeAt owner bookings := rfl

@[csimp] private theorem index_fast : @index = @BookingIndex.build := by
  funext T I inst owner bookings
  unfold index
  congr
  funext t
  exact (BookingIndex.lookup_build owner bookings t).symm

@[csimp] private theorem boundaries_fast : @boundaries = @BookingIndex.boundaries := by
  funext T I inst owner bookings
  exact (BookingIndex.boundaries_eq owner bookings).symm

def loadAt (t : Nat) := c.load (activeAt owner bookings t)

private abbrev Delta := Nat × Int

private def events :=
  (bookings.filter (·.owner == owner)).flatMap fun b =>
    let weight : Int := c.cost b.task
    [(b.slot.start, weight), (b.slot.stop, -weight)]

private def balance (t : Nat) : List Delta → Int
  | [] => 0
  | e :: es => (if e.1 ≤ t then e.2 else 0) + balance t es

private theorem balance_perm {xs ys : List Delta} (h : xs.Perm ys) (t : Nat) :
    balance t xs = balance t ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [balance,ih]
  | swap => simp only [balance]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem balance_eq (t : Nat) :
    balance t (c.events owner bookings) = c.loadAt owner bookings t := by
  induction bookings with
  | nil => rfl
  | cons b bs ih =>
    unfold loadAt load activeAt events at *
    have := b.slot.ordered
    by_cases same : b.owner = owner
    · simp only [List.filter_cons,beq_iff_eq,same,ite_true,List.flatMap_cons,List.cons_append,
        List.nil_append,balance,ih,Bool.and_eq_true,Window.active,decide_eq_true_eq,true_and]
      by_cases start : b.slot.start ≤ t <;> by_cases stop : b.slot.stop ≤ t <;>
        simp [start,stop,show t < b.slot.stop ↔ ¬ b.slot.stop ≤ t by omega] <;> omega
    · simp [beq_eq_false_iff_ne.mpr same,ih]

private def lastAt (t : Nat) : List Delta → Bool
  | [] => true
  | e :: _ => t < e.1

private def times : List Delta → List Nat
  | [] => []
  | e :: es => if lastAt e.1 es then e.1 :: times es else times es

private def sweep (current : Int) : List Delta → List (Nat × Nat)
  | [] => []
  | e :: es =>
    let next := current + e.2
    if lastAt e.1 es then (e.1,next.toNat) :: sweep next es else sweep next es

private theorem later {e : Delta} {es : List Delta}
    (sorted : (e :: es).Pairwise (fun x y => x.1 ≤ y.1)) (last : lastAt e.1 es) :
    ∀ d ∈ es, e.1 < d.1 := by
  cases es with
  | nil => simp
  | cons f fs =>
    simp [lastAt] at last
    have h := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1
    intro d mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact last
    · exact Nat.lt_of_lt_of_le last (h d m)

private theorem time_mem {es : List Delta} (sorted : es.Pairwise (fun x y => x.1 ≤ y.1))
    (t : Nat) : t ∈ times es ↔ ∃ e ∈ es, e.1 = t := by
  induction es with
  | nil => simp [times]
  | cons e es ih =>
    obtain ⟨le,s⟩ := List.pairwise_cons.mp sorted
    rw [times]
    split
    · simp [ih s,eq_comm]
    · rename_i h
      rw [ih s]
      cases es with
      | nil => simp [lastAt] at h
      | cons f fs =>
        have := le f (by simp)
        simp [lastAt] at h
        have eq : e.1 = f.1 := by omega
        simp [eq]

private theorem time_order {es : List Delta} (sorted : es.Pairwise (fun x y => x.1 ≤ y.1)) :
    (times es).Pairwise (· < ·) := by
  induction es with
  | nil => simp [times]
  | cons e es ih =>
    have s := (List.pairwise_cons.mp sorted).2
    rw [times]
    split
    · rename_i h
      refine List.pairwise_cons.mpr ⟨?_,ih s⟩
      intro t mem
      obtain ⟨d,m,rfl⟩ := (time_mem s t).mp mem
      exact later sorted h d m
    · exact ih s

private theorem sweep_eq {es : List Delta} (sorted : es.Pairwise (fun x y => x.1 ≤ y.1))
    (current : Int) :
    sweep current es = (times es).map fun t => (t,(current + balance t es).toNat) := by
  induction es generalizing current with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨le,s⟩ := List.pairwise_cons.mp sorted
    have tail : sweep (current + e.2) es =
        (times es).map fun t => (t,(current + balance t (e::es)).toNat) := by
      rw [ih s]
      apply List.map_congr_left
      intro t mem
      obtain ⟨d,m,rfl⟩ := (time_mem s t).mp mem
      simp [balance,le d m,Int.add_assoc]
    rw [sweep,times]
    split
    · rename_i h
      have zero : balance e.1 es = 0 := by
        have lt := later sorted h
        clear sorted le s ih tail h
        induction es with
        | nil => rfl
        | cons d ds ih =>
          simp [balance,Nat.not_le.mpr (lt d (by simp)),ih (fun a ha => lt a (by simp [ha]))]
      rw [List.map_cons,tail]
      simp [balance,zero]
    · exact tail

private def sortedEvents :=
  (c.events owner bookings).mergeSort fun x y => x.1 ≤ y.1

private theorem sorted_events :
    (c.sortedEvents owner bookings).Pairwise (fun x y => x.1 ≤ y.1) := by
  unfold sortedEvents
  exact (List.pairwise_mergeSort (le := fun x y : Delta => x.1 ≤ y.1)
    (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)

/-- One sample per distinct boundary, after processing all changes at that tick. -/
def profile := sweep 0 (c.sortedEvents owner bookings)

private theorem profile_eq :
    c.profile owner bookings = (times (c.sortedEvents owner bookings)).map
      fun t => (t,c.loadAt owner bookings t) := by
  rw [profile,sweep_eq (c.sorted_events owner bookings)]
  apply List.map_congr_left
  intro t _
  have perm : (c.sortedEvents owner bookings).Perm (c.events owner bookings) :=
    List.mergeSort_perm _ _
  simp [balance_perm perm,c.balance_eq]

private theorem mem_times (t : Nat) :
    t ∈ times (c.sortedEvents owner bookings) ↔ t ∈ boundaries owner bookings := by
  rw [time_mem (c.sorted_events owner bookings)]
  simp [sortedEvents,events,boundaries]
  constructor
  · grind
  · rintro ⟨b,h,eq|eq⟩
    · exact ⟨_,b,h,Or.inl ⟨eq,rfl⟩⟩
    · exact ⟨_,b,h,Or.inr ⟨eq,rfl⟩⟩

theorem mem_profile (t value : Nat) :
    (t,value) ∈ c.profile owner bookings ↔
      t ∈ boundaries owner bookings ∧ c.loadAt owner bookings t = value := by
  simp [c.profile_eq,c.mem_times]
  grind

theorem profile_order :
    (c.profile owner bookings).Pairwise (fun a b => a.1 < b.1) := by
  rw [c.profile_eq,List.pairwise_map]
  exact time_order (c.sorted_events owner bookings)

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

theorem activeAt_stable {t u : Nat}
    (stable : ∀ n ∈ boundaries owner bookings, n ≤ t ↔ n ≤ u) :
    activeAt owner bookings t = activeAt owner bookings u := by
  unfold activeAt
  congr 1
  apply List.filter_congr
  intro b hb
  by_cases e : b.owner = owner
  · have lo := stable b.slot.start (by
      simp [boundaries]
      exact ⟨b,⟨hb,e⟩,Or.inl rfl⟩)
    have hi := stable b.slot.stop (by
      simp [boundaries]
      exact ⟨b,⟨hb,e⟩,Or.inr rfl⟩)
    simp [Window.active,e,lo,show t < b.slot.stop ↔ u < b.slot.stop by omega]
  · simp [beq_eq_false_iff_ne.mpr e]

section SpanFold
variable {S : Type} (step : S → List T → Nat → S)

private def runSpans (idx : BookingIndex T) (stop start : Nat) (s : S) : List Nat → S
  | [] => step s (idx.lookup start) (stop-start)
  | n :: ns =>
    runSpans idx stop n (step s (idx.lookup start) (n-start)) ns

/-- Update state once per interval with an unchanged active list. -/
def foldSpans (start duration : Nat) (s : S) :=
  let cuts := (boundaries owner bookings).filter fun n => start < n && n < start + duration
  runSpans step (index owner bookings) (start+duration) start s (cuts.mergeSort (· ≤ ·))

variable (zero : ∀ s xs, step s xs 0 = s)
  (succ : ∀ s xs d, step s xs (d+1) = step (step s xs d) xs 1)
include zero succ

private theorem constant_span (start duration : Nat) (s : S)
    (stable : ∀ n ∈ boundaries owner bookings, start < n → start + duration ≤ n) :
    step s (activeAt owner bookings start) duration =
      (List.range' start duration).foldl (fun x t => step x (activeAt owner bookings t) 1) s := by
  induction duration with
  | zero => simp [zero]
  | succ d ih =>
    have same : activeAt owner bookings (start+d) = activeAt owner bookings start := by
      apply activeAt_stable
      intro n m
      have := stable n m
      omega
    rw [List.range'_concat,List.foldl_append,Nat.one_mul,List.foldl_cons,List.foldl_nil,
      same,succ,ih (fun n m h => by have := stable n m h; omega)]

theorem foldSpans_eq (start duration : Nat) (s : S) :
    foldSpans owner bookings step start duration s =
      (List.range' start duration).foldl (fun x t => step x (activeAt owner bookings t) 1) s := by
  suffices aux : ∀ (ns : List Nat) (a d : Nat) (x : S), ns.Pairwise (· ≤ ·) →
      (∀ n ∈ ns, a ≤ n ∧ n ≤ a+d) →
      (∀ n ∈ boundaries owner bookings, a < n → n < a+d → n ∈ ns) →
      runSpans step (index owner bookings) (a+d) a x ns =
        (List.range' a d).foldl (fun y t => step y (activeAt owner bookings t) 1) x by
    apply aux
    · exact (List.pairwise_mergeSort (le := fun x y : Nat => x ≤ y)
        (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)
    · intro n m
      simp at m
      omega
    · intro n m lo hi
      simp [m,lo,hi]
  intro ns
  induction ns with
  | nil =>
    intro a d x _ _ covers
    rw [runSpans,Nat.add_sub_cancel_left]
    apply constant_span owner bookings step zero succ
    intro n m lo
    have := covers n m lo
    simp at this
    omega
  | cons n ns ih =>
    intro a d x sorted inside covers
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨lo,hi⟩ := inside n (by simp)
    have line : ∀ k ∈ boundaries owner bookings, a < k → a + (n-a) ≤ k := by
      intro k m lt
      by_cases hk : k < a+d
      · rcases List.mem_cons.mp (covers k m lt hk) with rfl | mem
        · omega
        · have := first k mem
          omega
      · omega
    have rest := ih n (a+d-n) (step x (activeAt owner bookings a) (n-a)) tail
      (fun k m => by have := inside k (List.mem_cons_of_mem _ m); have := first k m; omega)
      (fun k m l h => (List.mem_cons.mp (covers k m (by omega) (by omega))).resolve_left (by omega))
    rw [show n+(a+d-n) = a+d by omega] at rest
    have parts : List.range' a d = List.range' a (n-a) ++ List.range' n (a+d-n) := by
      have eq := List.range'_append (s := a) (step := 1) (m := n-a) (n := a+d-n)
      rw [Nat.one_mul,show a+(n-a) = n by omega,show n-a+(a+d-n) = d by omega] at eq
      exact eq.symm
    rw [runSpans,lookup_index,rest,parts,List.foldl_append,← constant_span owner bookings step zero succ a _ x line]

theorem foldSpans_add (start a b : Nat) (s : S) :
    foldSpans owner bookings step start (a+b) s =
      foldSpans owner bookings step (start+a) b (foldSpans owner bookings step start a s) := by
  simp only [foldSpans_eq owner bookings step zero succ,← List.range'_append,Nat.one_mul,
    List.foldl_append]

omit zero succ in
theorem foldSpans_constant (start d : Nat) (s : S)
    (no : ∀ n ∈ boundaries owner bookings, start < n → start + d ≤ n) :
    foldSpans owner bookings step start d s = step s (activeAt owner bookings start) d := by
  have empty : ((boundaries owner bookings).filter fun n =>
      start < n && n < start + d) = [] := by
    simp only [List.filter_eq_nil_iff,Bool.and_eq_true,decide_eq_true_eq]
    intro n m
    have := no n m
    grind
  simp only [foldSpans,empty,List.mergeSort_nil,runSpans,lookup_index,Nat.add_sub_cancel_left]

end SpanFold

private def accumulate (score : Nat → Nat) (stop : Nat) (start : Nat) : List Nat → Nat
  | [] => (stop - start) * score start
  | n :: ns =>
    if stop ≤ n then (stop - start) * score start
    else (n - start) * score start + accumulate score stop n ns

private theorem constant_sum (score : Nat → Nat) (start stop : Nat) (le : start ≤ stop)
    (same : ∀ t, start ≤ t → t < stop → score t = score start) :
    ((List.range start).map score).sum + (stop - start) * score start =
      ((List.range stop).map score).sum := by
  induction stop with
  | zero => simp [show start = 0 by omega]
  | succ n ih =>
    by_cases h : start = n+1
    · simp [h]
    rw [List.range_succ,List.map_append,List.sum_append,
      show n+1-start = (n-start)+1 by omega,Nat.succ_mul,← Nat.add_assoc,
      ih (by omega) (fun t lo hi => same t lo (by omega))]
    simp [same n (by omega) (by omega)]

private theorem accumulate_eq (score : Nat → Nat) (stop start : Nat) (ns : List Nat)
    (le : start ≤ stop) (sorted : ns.Pairwise (· ≤ ·)) (first : ∀ n ∈ ns, start ≤ n)
    (stable : ∀ u t, start ≤ u → u ≤ t → t < stop →
      (∀ n ∈ ns, n ≤ t → n ≤ u) → score t = score u) :
    ((List.range start).map score).sum + accumulate score stop start ns =
      ((List.range stop).map score).sum := by
  induction ns generalizing start with
  | nil =>
    exact constant_sum score start stop le fun t lo hi => stable _ _ (Nat.le_refl _) lo hi (by simp)
  | cons n ns ih =>
    obtain ⟨after,tail⟩ := List.pairwise_cons.mp sorted
    have lo := first n (by simp)
    have eq : ∀ t, start ≤ t → t < stop → t < n → score t = score start := by
      intro t h ht hn
      apply stable _ _ (Nat.le_refl _) h ht
      intro k mem hk
      rcases List.mem_cons.mp mem with rfl | rest
      · omega
      · have := after k rest; omega
    rw [accumulate]
    split
    · exact constant_sum score start stop le fun t h ht => eq t h ht (by omega)
    · rw [← Nat.add_assoc,constant_sum score start n lo (fun t h ht => eq t h (by omega) ht)]
      apply ih n (by omega) tail after
      intro u t hu ht bound cuts
      apply stable u t (by omega) ht bound
      intro k mem hk
      rcases List.mem_cons.mp mem with rfl | rest
      · exact hu
      · exact cuts k rest hk

/-- Sum a tick score on [0,stop), sampling at zero and at the supplied changes. -/
def sumAtCuts (cuts : List Nat) (stop : Nat) (score : Nat → Nat) :=
  accumulate score stop 0 (cuts.mergeSort (· ≤ ·))

theorem sumAtCuts_mono (cuts : List Nat) (stop : Nat) {f g : Nat → Nat}
    (le : ∀ t, f t ≤ g t) : sumAtCuts cuts stop f ≤ sumAtCuts cuts stop g := by
  suffices ∀ ns start, accumulate f stop start ns ≤ accumulate g stop start ns from this _ _
  intro ns
  induction ns with
  | nil => exact fun start => Nat.mul_le_mul_left _ (le start)
  | cons n ns ih =>
    intro start
    rw [accumulate,accumulate]
    split
    · exact Nat.mul_le_mul_left _ (le start)
    · exact Nat.add_le_add (Nat.mul_le_mul_left _ (le start)) (ih n)

theorem sumAtCuts_eq (cuts : List Nat) (stop : Nat) (score : List T → Nat)
    (covers : boundaries owner bookings ⊆ cuts) :
    sumAtCuts cuts stop (fun t => score (activeAt owner bookings t)) =
      ((List.range stop).map fun t => score (activeAt owner bookings t)).sum := by
  have sorted : (cuts.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun x y : Nat => x ≤ y)
      (by simp; intros; omega) (by simp; intros; omega) cuts).imp (by simp)
  rw [sumAtCuts,← Nat.zero_add (accumulate ..)]
  apply accumulate_eq _ _ 0 _ (Nat.zero_le _) sorted (fun _ _ => Nat.zero_le _)
  intro u t _ le _ same
  exact congrArg score (activeAt_stable owner bookings fun n mem =>
    ⟨same n (List.mem_mergeSort.mpr (covers mem)),fun h => Nat.le_trans h le⟩)

/-- Integrate a signed rate over a duration, skipping boundaries outside the interval. -/
def integralRatOn (start duration : Nat) (rate : List T → Rat) :=
  foldSpans owner bookings (fun v xs d => v + (d : Rat) * rate xs) start duration 0

theorem integralRatOn_eq (start duration : Nat) (rate : List T → Rat) :
    integralRatOn owner bookings start duration rate =
      ((List.range' start duration).map fun t => rate (activeAt owner bookings t)).sum := by
  rw [integralRatOn,foldSpans_eq owner bookings _ (by simp [Rat.add_zero]) (by simp [Rat.add_mul,Rat.add_assoc])]
  generalize List.range' start duration = ts
  suffices ∀ v : Rat, ts.foldl (fun x t => x + rate (activeAt owner bookings t)) v =
      v + (ts.map fun t => rate (activeAt owner bookings t)).sum by
    simpa [Rat.zero_add] using this 0
  induction ts with
  | nil => simp [Rat.add_zero]
  | cons t ts ih => simp [ih,Rat.add_assoc]

/-- Sum signed rational rates on [0,stop) without rounding individual ticks. -/
def integralRat (stop : Nat) (rate : List T → Rat) :=
  integralRatOn owner bookings 0 stop rate

theorem integralRat_eq (stop : Nat) (rate : List T → Rat) :
    integralRat owner bookings stop rate =
      ((List.range stop).map fun t => rate (activeAt owner bookings t)).sum := by
  rw [integralRat,integralRatOn_eq,List.range_eq_range']

-- Pass the index across a call boundary so the compiler builds it once per query.
@[noinline] private def sumIndexed (idx : BookingIndex T) (cuts : List Nat)
    (stop : Nat) (score : List T → Nat) :=
  sumAtCuts cuts stop (fun t => score (idx.lookup t))

/-- Total demand over [0,stop), including the score of empty intervals. -/
def integralBy (stop : Nat) (score : List T → Nat) :=
  sumIndexed (index owner bookings) (boundaries owner bookings) stop score

theorem integralBy_eq (stop : Nat) (score : List T → Nat) :
    integralBy owner bookings stop score =
      ((List.range stop).map fun t => score (activeAt owner bookings t)).sum :=
  sumAtCuts_eq owner bookings _ stop score (fun _ h => h)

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

private def best (time value : Nat) : List (Nat × Nat) → Nat
  | [] => time
  | (t,v) :: rest =>
    if value < v || (value == v && t < time) then best t v rest
    else best time value rest

private theorem best_spec (score : Nat → Nat) (start : Nat) (times : List Nat)
    (t : Nat) (mem : t ∈ start :: times) :
    let u := best start (score start) (times.map fun t => (t,score t))
    score t ≤ score u ∧ (score t = score u → u ≤ t) := by
  induction times generalizing start t with
  | nil => simp at mem; simp [best,mem]
  | cons a rest ih =>
    simp only [List.mem_cons] at mem
    simp only [List.map_cons,best,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq]
    split
    · rcases mem with rfl | mem
      · have bound := ih a a (by simp)
        dsimp at bound
        omega
      · exact ih a t (List.mem_cons.mpr mem)
    · rcases mem with eq | rfl | mem
      · exact ih start t (by simp [eq])
      · have bound := ih start start (by simp)
        dsimp at bound
        omega
      · exact ih start t (by simp [mem])

@[noinline] private def peakIndexed (idx : BookingIndex T) (cuts : List Nat)
    (score : List T → Nat) :=
  let value := fun t => score (idx.lookup t)
  best 0 (value 0) (cuts.map fun t => (t,value t))

/-- First maximum of a score that depends only on the active tasks.
Check zero and every boundary, including stops where the score may rise. -/
def peakTimeBy (score : List T → Nat) :=
  peakIndexed (index owner bookings) (boundaries owner bookings) score

def peakBy (score : List T → Nat) :=
  score (activeAt owner bookings (peakTimeBy owner bookings score))

theorem peakBy_spec (score : List T → Nat) (t : Nat) :
    score (activeAt owner bookings t) ≤ peakBy owner bookings score ∧
    (score (activeAt owner bookings t) = peakBy owner bookings score →
      peakTimeBy owner bookings score ≤ t) := by
  obtain ⟨u,mem,le,stable⟩ := boundaryRepresentative (0 :: boundaries owner bookings) t
    ⟨0,by simp,Nat.zero_le _⟩
  rw [activeAt_stable owner bookings (fun n hn => stable n (List.mem_cons_of_mem _ hn))]
  have h := best_spec (fun v => score (activeAt owner bookings v)) 0 _ u mem
  exact ⟨h.1,fun same => Nat.le_trans (h.2 same) le⟩

section Audit
variable (ok : List T → Bool)

private def failure (xs : List T) : Nat :=
  if ok xs then 0 else 1

/-- Check the entire timeline, including idle ticks before and after bookings. -/
def firstFailure? : Option Nat :=
  let t := peakTimeBy owner bookings (failure ok)
  if ok (activeAt owner bookings t) then none else some t

theorem firstFailure_spec :
    match firstFailure? owner bookings ok with
    | none => ∀ t, ok (activeAt owner bookings t) = true
    | some t => ok (activeAt owner bookings t) = false ∧ ∀ u < t, ok (activeAt owner bookings u) = true := by
  let t := peakTimeBy owner bookings (failure ok)
  have peak (u : Nat) :
      (if ok (activeAt owner bookings u) then 0 else 1 : Nat) ≤
        (if ok (activeAt owner bookings t) then 0 else 1 : Nat) ∧
      ((if ok (activeAt owner bookings u) then 0 else 1 : Nat) =
        (if ok (activeAt owner bookings t) then 0 else 1 : Nat) → t ≤ u) :=
    peakBy_spec owner bookings (failure ok) u
  unfold firstFailure?
  change match (if ok (activeAt owner bookings t) then none else some t) with
    | none => ∀ u, ok (activeAt owner bookings u) = true
    | some u => ok (activeAt owner bookings u) = false ∧ ∀ v < u, ok (activeAt owner bookings v) = true
  cases h : ok (activeAt owner bookings t) with
  | true =>
    simp only [ite_true]
    intro u
    have := (peak u).1
    simpa [h] using this
  | false =>
    simp only [Bool.false_eq_true,ite_false,h,true_and]
    intro u lt
    have := (peak u).2
    cases hu : ok (activeAt owner bookings u)
    · exact False.elim (Nat.not_le.mpr lt (this (by simp [h,hu])))
    · rfl

end Audit

/-- Repeated references to the same task share one allocation. -/
def sharedLoad [DecidableEq T] (tasks : List T) := c.load tasks.eraseDups

theorem sharedLoad_le_load [DecidableEq T] (tasks : List T) :
    c.sharedLoad tasks ≤ c.load tasks :=
  sum_le_of_nodup_subset c.cost (eraseDups_nodup tasks) (fun _ h => List.mem_eraseDups.mp h)

/-- Report each over-budget interval with its distinct keys in booking order.
Only intervals that exceed the limit before deduplication need a second check. -/
def sharedOverloadWindows [DecidableEq T] :=
  ((c.overloadWindows owner bookings).map fun p => (p.1,p.2.eraseDups)).filter
    fun p => c.limit < c.load p.2

theorem sharedOverloadWindows_iff [DecidableEq T] (t : Nat) (keys : List T) :
    (∃ w : Window, (w,keys) ∈ c.sharedOverloadWindows owner bookings ∧ w.active t) ↔
      c.limit < c.sharedLoad (activeAt owner bookings t) ∧
      keys = (activeAt owner bookings t).eraseDups := by
  constructor
  · rintro ⟨w,mem,on⟩
    obtain ⟨mapped,high⟩ := List.mem_filter.mp mem
    obtain ⟨⟨v,tasks⟩,hit,eq⟩ := List.mem_map.mp mapped
    cases eq
    obtain ⟨_,rfl⟩ := (c.overloadWindows_iff owner bookings t tasks).mp ⟨v,hit,on⟩
    exact ⟨of_decide_eq_true high,rfl⟩
  · rintro ⟨high,rfl⟩
    obtain ⟨w,hit,on⟩ := (c.overloadWindows_iff owner bookings t _).mpr
      ⟨Nat.lt_of_lt_of_le high (c.sharedLoad_le_load _),rfl⟩
    exact ⟨w,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hit,rfl⟩,decide_eq_true high⟩,on⟩

theorem sharedPeak_le_iff [DecidableEq T] :
    peakBy owner bookings c.sharedLoad ≤ c.limit ↔
      ∀ t, c.sharedLoad (activeAt owner bookings t) ≤ c.limit :=
  ⟨fun ok t => Nat.le_trans (peakBy_spec owner bookings c.sharedLoad t).1 ok,
    fun ok => ok (peakTimeBy owner bookings c.sharedLoad)⟩

/-- Earliest tick with maximum demand. This is zero when all loads are zero. -/
def peakTime :=
  best 0 (c.loadAt owner bookings 0) (c.profile owner bookings)

def peak := c.loadAt owner bookings (c.peakTime owner bookings)

theorem peak_spec (t : Nat) :
    c.loadAt owner bookings t ≤ c.peak owner bookings ∧
    (c.loadAt owner bookings t = c.peak owner bookings → c.peakTime owner bookings ≤ t) := by
  obtain ⟨u,mem,le,stable⟩ := boundaryRepresentative (0 :: boundaries owner bookings) t
    ⟨0,by simp,Nat.zero_le _⟩
  have eq : c.loadAt owner bookings t = c.loadAt owner bookings u := by
    unfold loadAt
    rw [activeAt_stable owner bookings (fun n hn => stable n (List.mem_cons_of_mem _ hn))]
  rw [eq]
  simp only [List.mem_cons] at mem
  have present : u ∈ 0 :: times (c.sortedEvents owner bookings) := by
    simp [c.mem_times,mem]
  have h := best_spec (c.loadAt owner bookings) 0 _ u present
  unfold peak peakTime
  rw [profile_eq]
  exact ⟨h.1,fun same => Nat.le_trans (h.2 same) le⟩

/-- Peak weighted demand inside a half-open window, including tasks already
active at its start. Sample the start and the changes inside the window. -/
def peakDuring (w : Window) : Nat :=
  let inside := (c.profile owner bookings).filter fun row => w.active row.1
  (c.loadAt owner bookings w.start :: inside.map Prod.snd).max (by simp)

theorem peakDuring_le_iff (w : Window) (bound : Nat) :
    c.peakDuring owner bookings w ≤ bound ↔
      ∀ t, w.active t → c.loadAt owner bookings t ≤ bound := by
  unfold peakDuring
  rw [List.max_le_iff]
  constructor
  · intro ok t active
    have start := (show w.start ≤ t ∧ t < w.stop by simpa [Window.active] using active)
    obtain ⟨u,mem,le,stable⟩ := boundaryRepresentative (w.start :: boundaries owner bookings) t
      ⟨w.start,by simp,start.1⟩
    have eq := activeAt_stable owner bookings (t := t) (u := u)
      (fun n h => stable n (List.mem_cons_of_mem _ h))
    have first := (stable w.start (by simp)).mp start.1
    unfold loadAt
    rw [eq]
    apply ok
    rcases List.mem_cons.mp mem with rfl | cut
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      refine List.mem_map.mpr ⟨(u,c.loadAt owner bookings u),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
      · exact (c.mem_profile owner bookings _ _).mpr ⟨cut,rfl⟩
      · simp [Window.active,first,Nat.lt_of_le_of_lt le start.2]
  · intro ok n mem
    rcases List.mem_cons.mp mem with rfl | changed
    · exact ok _ (by simp [Window.active,w.ordered])
    obtain ⟨⟨t,k⟩,hit,rfl⟩ := List.mem_map.mp changed
    obtain ⟨row,active⟩ := List.mem_filter.mp hit
    exact ((c.mem_profile owner bookings t k).mp row).2 ▸ ok t active

theorem peak_le_iff : c.peak owner bookings ≤ c.limit ↔ c.overloads owner bookings = [] := by
  rw [overloads_iff]
  exact ⟨fun ok t => Nat.le_trans (c.peak_spec owner bookings t).1 ok,
    fun ok => ok (c.peakTime owner bookings)⟩

end Capacity

variable {I K : Type}

private def remaining (cut : Nat) (b : Booking I K) : Option (Booking I K) :=
  if h : cut < b.slot.stop then
    some ⟨b.owner,b.task,⟨b.slot.start-cut,b.slot.stop-cut,by have := b.slot.ordered; omega⟩⟩
  else none

/-- Resume bookings at tick zero of a new clock. Keep the part at and after
`cut`, including future bookings. -/
def Booking.suffixAt (cut : Nat) (bs : List (Booking I K)) :=
  bs.filterMap (remaining cut)

namespace Capacity
variable [DecidableEq I] (owner : I) (bs : List (Booking I K))

theorem activeAt_suffixAt (cut t : Nat) :
    activeAt owner (Booking.suffixAt cut bs) t = activeAt owner bs (cut+t) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [Booking.suffixAt,activeAt,Window.active] at ih ⊢
    rw [List.filterMap_cons,remaining]
    by_cases h : cut < b.slot.stop
    · rw [dite_eq_left h]
      simp [List.filter_cons,show b.slot.start-cut ≤ t ↔ b.slot.start ≤ cut+t by omega,
        show t < b.slot.stop-cut ↔ cut+t < b.slot.stop by omega] <;> split <;> simp [ih]
    · rw [dite_eq_right h]
      simp [show ¬ cut+t < b.slot.stop by omega,ih]

variable (pool : Capacity K)

/-- Earliest tick of maximum demand at or after the cut, on the original clock. -/
def peakTimeAfter (cut : Nat) :=
  cut + pool.peakTime owner (Booking.suffixAt cut bs)

/-- Maximum demand from the cut onward, including bookings already active. -/
def peakAfter (cut : Nat) :=
  pool.peak owner (Booking.suffixAt cut bs)

theorem peakAfter_at (cut : Nat) :
    cut ≤ pool.peakTimeAfter owner bs cut ∧
    pool.loadAt owner bs (pool.peakTimeAfter owner bs cut) = pool.peakAfter owner bs cut := by
  refine ⟨Nat.le_add_right ..,?_⟩
  rw [peakAfter,peak,loadAt,loadAt,activeAt_suffixAt]
  rfl

theorem peakAfter_spec (cut t : Nat) (le : cut ≤ t) :
    pool.loadAt owner bs t ≤ pool.peakAfter owner bs cut ∧
    (pool.loadAt owner bs t = pool.peakAfter owner bs cut → pool.peakTimeAfter owner bs cut ≤ t) := by
  have h := pool.peak_spec owner (Booking.suffixAt cut bs) (t-cut)
  rw [loadAt,activeAt_suffixAt,show cut + (t-cut) = t by omega] at h
  exact ⟨h.1,fun eq => Nat.le_trans (Nat.add_le_add_left (h.2 eq) cut) (by omega)⟩

end Capacity
end Gamelib
