import Gamelib.Core.Threshold.Basic
import Gamelib.Time.PlaybackRate
import Gamelib.Time.Coverage

namespace Gamelib

/-- A shared set of wall-time intervals in which selected playback clocks stop. -/
structure PausePlan where
  windows : List Window
  sorted : windows.Pairwise fun a b => a.start ≤ b.start

namespace PausePlan

def prepare (ws : List Window) : PausePlan where
  windows := ws.mergeSort fun a b => a.start ≤ b.start
  sorted := by
    have order := List.pairwise_mergeSort (le := fun a b : Window => a.start ≤ b.start)
      (by simp; intros; omega) (by simp; intros; omega) ws
    simpa only [decide_eq_true_eq] using order

variable (p : PausePlan)

/-- A pause at t suppresses the step from t to t+1. -/
def paused (t : Nat) := p.windows.any (·.active t)

theorem paused_prepare (ws : List Window) (t : Nat) :
    (prepare ws).paused t ↔ ∃ w ∈ ws, w.active t := by
  simp [paused, prepare]

private def count (t start : Nat) : List Window → Nat
  | [] => t - start
  | w :: ws =>
    if t ≤ w.start then t - start
    else (w.start - start) + count t (max start w.stop) ws

private def seek (n start : Nat) : List Window → Nat
  | [] => start + n
  | w :: ws =>
    if n ≤ w.start - start then start + n
    else seek (n - (w.start - start)) (max start w.stop) ws

private theorem count_before (t start : Nat) (ws : List Window) (h : t ≤ start) :
    count t start ws = 0 := by
  induction ws generalizing start with
  | nil => simp [count, Nat.sub_eq_zero_of_le h]
  | cons w ws ih =>
    rw [count]
    split
    · omega
    · rw [ih _ (by omega)]
      omega

private def scan (t start total : Nat) : List Window → Nat
  | [] => total + (t - start)
  | w :: ws =>
    if t ≤ start then total
    else if t ≤ w.start then total + (t - start)
    else scan t (max start w.stop) (total + (w.start - start)) ws

private def scanned (t start : Nat) := scan t start 0

@[csimp] private theorem count_fast : count = scanned := by
  funext t start ws
  unfold scanned
  suffices ∀ acc, acc + count t start ws = scan t start acc ws by
    simpa using this 0
  induction ws generalizing start with
  | nil => intro acc; rfl
  | cons w ws ih =>
    intro acc
    rw [scan]
    split
    · rw [count_before _ _ _ (by assumption), Nat.add_zero]
    rw [count]
    split
    · rfl
    · rw [← ih, Nat.add_assoc]

private theorem seek_spec (n start t : Nat) (ws : List Window) :
    seek n start ws ≤ t ↔ start ≤ t ∧ n ≤ count t start ws := by
  induction ws generalizing n start with
  | nil => simp only [seek, count]; omega
  | cons w ws ih =>
    have := w.ordered
    rw [seek, count]
    split
    · split <;> omega
    · rw [ih]
      by_cases early : t ≤ max start w.stop
      · rw [count_before _ _ _ early]
        split <;> omega
      · split <;> omega

private theorem count_step (t start : Nat) (ws : List Window)
    (sorted : ws.Pairwise fun a b => a.start ≤ b.start) :
    count (t+1) start ws = count t start ws +
      (if start ≤ t ∧ !ws.any (·.active t) then 1 else 0) := by
  induction ws generalizing start with
  | nil => simp [count]; split <;> omega
  | cons w ws ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    have := w.ordered
    by_cases early : t < w.start
    · have off : (w :: ws).any (·.active t) = false := by
        rw [List.any_eq_false]
        intro v mem
        rcases List.mem_cons.mp mem with rfl | m
        · simp [Window.active]; omega
        · have := first v m
          simp [Window.active]; omega
      rw [off, count, count, ite_eq_left (by omega), ite_eq_left (by omega)]
      simp
      split <;> omega
    · have step := ih (max start w.stop) rest
      have now : count t start (w :: ws) =
          (w.start - start) + count t (max start w.stop) ws := by
        rw [count]
        split
        · rw [count_before _ _ _ (by omega)]
          omega
        · rfl
      rw [now, count, ite_eq_right (by omega), step]
      simp only [List.any_cons, Window.active, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      grind

/-- Playback ticks elapsed before wall tick t, counting overlapping pauses once. -/
def elapsed (t : Nat) := count t 0 p.windows

/-- First wall tick reaching playback tick n. -/
def due (n : Nat) := seek n 0 p.windows

theorem due_le_iff (n t : Nat) : p.due n ≤ t ↔ n ≤ p.elapsed t := by
  simp [due, elapsed, seek_spec]

@[simp] theorem elapsed_zero : p.elapsed 0 = 0 := count_before _ _ _ (by decide)

theorem elapsed_step (t : Nat) :
    p.elapsed (t+1) = if p.paused t then p.elapsed t else p.elapsed t + 1 := by
  unfold elapsed paused
  rw [count_step _ _ _ p.sorted]
  cases p.windows.any (·.active t) <;> simp

/-- Delay poses, markers and scheduled speed changes on the same playback clock. -/
def apply (c : PlaybackClock) : PlaybackClock where
  position t := c.position (p.elapsed t)
  due k := p.due (c.due k)
  nonneg _ := c.nonneg _
  reaches k t := (p.due_le_iff (c.due k) t).trans (c.reaches k _)

theorem elapsed_hold (a b : Nat) (ab : a ≤ b)
    (cover : ∀ t, a ≤ t → t < b → p.paused t) : p.elapsed b = p.elapsed a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases h : a = b+1
    · rw [h]
    rw [elapsed_step, ite_eq_left (cover b (by omega) (by omega))]
    exact ih (by omega) fun t lo hi => cover t lo (by omega)

theorem boundary_hold (c : PlaybackClock) (a b : Nat) (ab : a ≤ b)
    (cover : ∀ t, a ≤ t → t < b → p.paused t) :
    (p.apply c).boundary (b+1) = (p.apply c).boundary (a+1) := by
  simp only [PlaybackClock.boundary, PlaybackClock.sourceAt, apply, p.elapsed_hold a b ab cover]

/-- Events due at the start of a pause stay delivered. No new index falls
after that tick through the end of the pause, including the resume tick. -/
theorem clipIndices_hold (c : PlaybackClock) (grid : EventGrid) (size a b : Nat)
    (ab : a ≤ b) (cover : ∀ t, a ≤ t → t < b → p.paused t) :
    (grid.through (p.apply c).toEventGrid).clipIndices size (a+1) (b+1) = [] := by
  rw [EventGrid.clipIndices_through]
  simp [PlaybackClock.toEventGrid, p.boundary_hold c a b ab cover, EventGrid.clipIndices]

/-- No marker repeats while holding the pose reached at a, including at b. -/
theorem events_hold {E : Type} (c : PlaybackClock) (emit : Nat → Nat → Timeline Nat E)
    (inside : ∀ a b, ∀ e ∈ emit a b, a ≤ e.atTime ∧ e.atTime < b)
    (a b : Nat) (ab : a ≤ b) (cover : ∀ t, a ≤ t → t < b → p.paused t) :
    (p.apply c).events emit (a+1) (b+1) = [] := by
  rw [PlaybackClock.events, p.boundary_hold c a b ab cover]
  have empty (n : Nat) : emit n n = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e mem
    have := inside n n e mem
    omega
  rw [empty, List.map_nil]

private structure Entry where
  trigger : Nat
  wall : Nat
  live : Nat

private def origin : Entry := ⟨0,0,0⟩

private def advance (e : Entry) (w : Window) : Entry :=
  ⟨max e.wall w.start, max e.wall w.stop, e.live + (w.start - e.wall)⟩

private def rows (e : Entry) : List Window → List Entry
  | [] => []
  | w :: ws => advance e w :: rows (advance e w) ws

private def collect (e : Entry) (acc : Array Entry) : List Window → Array Entry
  | [] => acc
  | w :: ws =>
    let next := advance e w
    collect next (acc.push next) ws

private theorem collect_eq (e : Entry) (acc : Array Entry) (ws : List Window) :
    collect e acc ws = acc ++ (rows e ws).toArray := by
  induction ws generalizing e acc with
  | nil => simp [collect, rows]
  | cons w ws ih =>
    rw [collect, rows, ih]
    apply Array.toList_inj.mp
    simp

private theorem rows_sorted (key : Entry → Nat)
    (step : ∀ e w, e.trigger ≤ e.wall → key e ≤ key (advance e w))
    (e : Entry) (ok : e.trigger ≤ e.wall) (ws : List Window) :
    (e :: rows e ws).Pairwise (fun a b => key a ≤ key b) := by
  induction ws generalizing e with
  | nil => simp [rows]
  | cons w ws ih =>
    have := w.ordered
    have tail := ih (advance e w) (by simp only [advance]; omega)
    have first := step e w ok
    rw [rows, List.pairwise_cons]
    refine ⟨?_, tail⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact first
    exact Nat.le_trans first ((List.pairwise_cons.mp tail).1 x m)

private def prior (key : Entry → Nat) (n : Nat) (prev : Entry) : List Entry → Entry
  | [] => prev
  | x :: xs => if n ≤ key x then prev else prior key n x xs

private def lookup (key : Entry → Nat) (n : Nat) (xs : Array Entry) : Entry :=
  let i := Threshold.least (fun j => xs[j]?.all (n ≤ key ·)) xs.size
  if i = 0 then origin else xs[i-1]?.getD origin

private theorem prior_at (key : Entry → Nat) (n : Nat) (prev : Entry)
    (xs : List Entry) (i : Nat) (hit : xs[i]?.all (n ≤ key ·))
    (least : ∀ j, xs[j]?.all (n ≤ key ·) → i ≤ j) :
    (if i = 0 then prev else xs[i-1]?.getD origin) = prior key n prev xs := by
  induction xs generalizing i prev with
  | nil =>
    have := least 0 (by simp)
    simp [prior, show i = 0 by omega]
  | cons x xs ih =>
    cases i with
    | zero =>
      have h : n ≤ key x := by simpa using hit
      simp [prior,h]
    | succ i =>
      have h : ¬ n ≤ key x := by
        intro yes
        have := least 0 (by simp [yes])
        omega
      rw [prior, ite_eq_right h, ← ih x i hit
        (fun j ok => Nat.le_of_succ_le_succ (least (j+1) ok))]
      cases i <;> rfl

private theorem lookup_spec (key : Entry → Nat) (n : Nat) (xs : List Entry)
    (ord : xs.Pairwise (fun a b => key a ≤ key b)) :
    lookup key n xs.toArray = prior key n origin xs := by
  let test := fun (j : Nat) => xs[j]?.all (n ≤ key ·)
  have mono : ∀ {i j}, test i → i ≤ j → test j := by
    intro i j yes le
    by_cases inside : j < xs.length
    · by_cases eq : i = j
      · exact eq ▸ yes
      have earlier := List.pairwise_iff_getElem.mp ord i j (by omega) inside (by omega)
      simp [test,List.getElem?_eq_getElem inside,
        List.getElem?_eq_getElem (show i < xs.length by omega)] at yes ⊢
      exact Nat.le_trans yes earlier
    · simp [test,List.getElem?_eq_none (Nat.le_of_not_lt inside)]
  obtain ⟨hit,least⟩ := Threshold.least_spec test (fun j => test j) (fun _ => Iff.rfl)
    mono xs.length (by simp [test])
  simp only [lookup,List.getElem?_toArray,List.size_toArray]
  exact prior_at key n origin xs _ hit least

private theorem prior_elapsed (e : Entry) (ws : List Window) (t : Nat) :
    let x := prior Entry.trigger t e (rows e ws)
    x.live + (t - x.wall) = e.live + count t e.wall ws := by
  induction ws generalizing e with
  | nil => rfl
  | cons w ws ih =>
    simp only [rows, prior]
    split
    · rename_i h
      simp only [advance] at h
      by_cases early : t ≤ e.wall
      · rw [count_before _ _ _ early]
        omega
      rw [count, ite_eq_left (by omega)]
    · rename_i h
      simp only [advance] at h
      rw [ih, count, ite_eq_right (by omega)]
      simp only [advance, Nat.add_assoc]

private theorem prior_due (e : Entry) (ws : List Window) (n : Nat) :
    let x := prior Entry.live n e (rows e ws)
    x.wall + (n - x.live) = seek (n - e.live) e.wall ws := by
  induction ws generalizing e with
  | nil => rfl
  | cons w ws ih =>
    simp only [rows, prior]
    split
    · rename_i h
      simp only [advance] at h
      rw [seek, ite_eq_left (by omega)]
    · rename_i h
      simp only [advance] at h
      rw [ih, seek, ite_eq_right (by omega)]
      simp only [advance, Nat.sub_sub]

/-- Cached lookups for one plan. Both directions share a single array. -/
structure Index (plan : PausePlan) where
  private mk ::
  elapsed : Nat → Nat
  due : Nat → Nat
  elapsed_eq : elapsed = plan.elapsed
  due_eq : due = plan.due

/-- Build once for repeated lookups. Ties use the entry before the first equal key. -/
def index : Index p :=
  let entries := collect origin #[] p.windows
  { elapsed := fun t =>
      let x := lookup Entry.trigger t entries
      x.live + (t - x.wall)
    due := fun n =>
      let x := lookup Entry.live n entries
      x.wall + (n - x.live)
    elapsed_eq := by
      funext t
      have ord := rows_sorted Entry.trigger (by
        intro e w ok
        simp only [advance]
        omega) origin (by decide) p.windows
      simp only [entries, collect_eq, Array.empty_append]
      rw [lookup_spec _ _ _ (List.pairwise_cons.mp ord).2]
      simpa only [origin, Nat.zero_add, elapsed] using prior_elapsed origin p.windows t
    due_eq := by
      funext n
      have ord := rows_sorted Entry.live (by
        intro e w _
        simp only [advance]
        omega) origin (by decide) p.windows
      simp only [entries, collect_eq, Array.empty_append]
      rw [lookup_spec _ _ _ (List.pairwise_cons.mp ord).2]
      simpa only [origin, Nat.sub_zero, due] using prior_due origin p.windows n }

namespace Index
variable {plan : PausePlan} (idx : Index plan)

def paused (t : Nat) := idx.elapsed (t+1) == idx.elapsed t

@[simp] theorem paused_eq (t : Nat) : idx.paused t = plan.paused t := by
  rw [paused, idx.elapsed_eq, elapsed_step]
  cases plan.paused t <;> simp

/-- First wall tick at or after t whose step can advance playback. -/
def nextFree (t : Nat) := idx.due (idx.elapsed t + 1) - 1

theorem nextFree_eq (ws : List Window) (i : Index (prepare ws)) (t : Nat) :
    i.nextFree t = Window.coveredUntil ws t := by
  let p := prepare ws
  let u := Window.coveredUntil ws t
  obtain ⟨lo,cover,clear⟩ := Window.coveredUntil_spec ws t
  have same : p.elapsed u = p.elapsed t :=
    p.elapsed_hold t u lo fun x a b => (paused_prepare ..).mpr (cover x a b)
  have off : ¬p.paused u := by
    intro h
    obtain ⟨w,m,a⟩ := (paused_prepare ..).mp h
    exact clear w m a
  have step := p.elapsed_step u
  rw [ite_eq_right off,same] at step
  have le := (p.due_le_iff (p.elapsed t+1) (u+1)).mpr (Nat.le_of_eq step.symm)
  have lt : ¬p.due (p.elapsed t+1) ≤ u := by rw [p.due_le_iff,same]; omega
  rw [nextFree,i.elapsed_eq,i.due_eq]
  change p.due (p.elapsed t+1) - 1 = u
  omega

/-- Use the same index for pose sampling and marker emission. -/
def apply (c : PlaybackClock) : PlaybackClock where
  position t := c.position (idx.elapsed t)
  due k := idx.due (c.due k)
  nonneg _ := c.nonneg _
  reaches k t := by
    rw [idx.elapsed_eq, idx.due_eq, plan.due_le_iff, c.reaches]

@[simp] theorem apply_eq (c : PlaybackClock) : idx.apply c = plan.apply c := by
  unfold apply PausePlan.apply
  simp only [idx.elapsed_eq, idx.due_eq]

end Index

end PausePlan
end Gamelib
