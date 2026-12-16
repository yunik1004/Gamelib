import Gamelib.Time.Spacetime
namespace Gamelib

/-- Half-open windows allow adjacent appointments to share a boundary. -/
structure Window where
  start : Nat
  stop : Nat
  ordered : start < stop := by decide
  deriving Repr

def Window.active (w : Window) (t : Nat) : Bool := w.start ≤ t && t < w.stop
def Window.overlap (w v : Window) : Bool := w.start < v.stop && v.start < w.stop

theorem Window.shared (a b : Window) :
    a.overlap b ↔ ∃ t, a.active t ∧ b.active t := by
  have := a.ordered
  have hb := b.ordered
  simp [active,overlap]
  constructor
  · intro h; exact ⟨max a.start b.start, by omega⟩
  · rintro ⟨t,h⟩; omega

/-- Play the intro once, then repeat the half-open window in local ticks. -/
def Window.loopTick (w : Window) (t : Nat) : Nat :=
  if t < w.start then t else w.start + (t - w.start) % (w.stop - w.start)

theorem Window.loopTick_first (w : Window) {t : Nat} (h : t < w.stop) :
    w.loopTick t = t := by
  unfold loopTick
  split
  · rfl
  rw [Nat.mod_eq_of_lt (show t - w.start < w.stop - w.start by omega)]
  omega

theorem Window.loopTick_active (w : Window) {t : Nat} (h : w.start ≤ t) :
    w.active (w.loopTick t) = true := by
  have := w.ordered
  have hm := Nat.mod_lt (t - w.start) (show 0 < w.stop - w.start by omega)
  simp [active,loopTick,Nat.not_lt.mpr h]
  omega

theorem Window.loopTick_lt (w : Window) (t : Nat) : w.loopTick t < w.stop := by
  by_cases h : t < w.stop
  · rwa [w.loopTick_first h]
  have := w.ordered
  have ha := w.loopTick_active (t := t) (by omega)
  simp [active] at ha
  exact ha.2

/-- A wrapped position suffices to resume playback by any elapsed delta. -/
theorem Window.loopTick_add (w : Window) (t delta : Nat) :
    w.loopTick (w.loopTick t + delta) = w.loopTick (t + delta) := by
  by_cases h : t < w.start
  · have := w.ordered
    rw [w.loopTick_first (t := t) (by omega)]
  have he : t + delta - w.start = t - w.start + delta := by omega
  simp only [loopTick,ite_eq_right h,ite_eq_right (show ¬ t + delta < w.start by omega),he]
  rw [ite_eq_right (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mod_add_mod]

theorem Window.loopTick_period (w : Window) {t : Nat} (h : w.start ≤ t) :
    w.loopTick (t + (w.stop - w.start)) = w.loopTick t := by
  have he : t + (w.stop - w.start) - w.start = t - w.start + (w.stop - w.start) := by omega
  simp [loopTick,Nat.not_lt.mpr h,show ¬ t + (w.stop - w.start) < w.start by omega,he]

structure Cycle where
  first : Nat
  period : Nat
  positive : period > 0 := by decide

def Cycle.due (c : Cycle) (index : Nat) := c.first + index * c.period
def Cycle.count (c : Cycle) (time : Nat) :=
  if time < c.first then 0 else (time - c.first) / c.period + 1

theorem Cycle.later (c : Cycle) (n : Nat) : c.due n < c.due (n+1) := by
  have := c.positive
  simp [due,Nat.succ_mul]
  omega

structure Booking (Owner Task : Type) where
  owner : Owner
  task : Task
  slot : Window

def conflictsWith {I T : Type} [DecidableEq I] (a b : Booking I T) :=
  a.owner == b.owner && a.slot.overlap b.slot

/-- Inputs carry the minimum over the entire interval, including intermediate dips. -/
def continuousHold (threshold prior minimum elapsed : Nat) :=
  if minimum < threshold then 0 else prior + elapsed

def prioritize {E : Type} (priority : E → Nat) (events : Timeline Nat E) :=
  events.mergeSort fun a b => if a.atTime == b.atTime then priority a.event ≤ priority b.event
    else a.atTime < b.atTime


/-- Constrain event counts in every complete block of consecutive observations. -/
structure Quota where
  width : Nat
  allowed : Interval Nat
  positive : 0 < width := by decide

namespace Quota
variable {A : Type} (q : Quota) (hit : A → Bool) (xs : List A)

/-- Zero-based starts of violating blocks. A shorter trace has no complete block. -/
def violations : List Nat :=
  (List.range (xs.length + 1 - q.width)).filter fun i =>
    !decide (q.allowed.contains (((xs.drop i).take q.width).countP hit))

/-- Reset the counter after each complete block, starting at index zero. -/
def blocks : List Nat :=
  (q.violations hit xs).filter (fun i => i % q.width == 0)

theorem violation_iff (i : Nat) : i ∈ q.violations hit xs ↔
    i + q.width ≤ xs.length ∧
    ¬ q.allowed.contains (((xs.drop i).take q.width).countP hit) := by
  simp only [violations, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact and_congr (by omega) Iff.rfl
end Quota

/-- Keep the first event per key during a cooldown. Suppressed events do not reset the clock. -/
def Timeline.debounce {E K : Type} [DecidableEq K] (key : E → K) (gap : Nat)
    (xs : Timeline Nat E) : Timeline Nat E :=
  let sorted := xs.mergeSort fun a b => a.atTime ≤ b.atTime
  let step := fun (acc : List (K × Nat) × Timeline Nat E) (e : Timed Nat E) =>
    let k := key e.event
    if acc.1.any (fun (other,t) => other == k && e.atTime < t + gap) then acc
    else ((k,e.atTime) :: acc.1.filter (·.1 != k),e :: acc.2)
  (sorted.foldl step ([],[])).2.reverse

end Gamelib
