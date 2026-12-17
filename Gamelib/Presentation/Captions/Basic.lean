import Gamelib.Core.FirstDifference
import Gamelib.Time.Schedule.Booking

namespace Gamelib

/-- The booking index identifies one occurrence in the original audio schedule. -/
structure Caption (C : Type) where
  booking : Nat
  content : C
  slot : Window
  deriving Repr

namespace Caption

variable {C D F : Type}

/-- Change the content while keeping the booking index and display interval. -/
def map (f : C → D) (r : Caption C) : Caption D := ⟨r.booking,f r.content,r.slot⟩

@[simp] theorem booking_map (f : C → D) (r : Caption C) : (r.map f).booking = r.booking := rfl
@[simp] theorem slot_map (f : C → D) (r : Caption C) : (r.map f).slot = r.slot := rfl
@[simp] theorem content_map (f : C → D) (r : Caption C) : (r.map f).content = f r.content := rfl
@[simp] theorem map_id (r : Caption C) : r.map id = r := rfl
theorem map_map (f : C → D) (g : D → F) (r : Caption C) :
    (r.map f).map g = r.map (g ∘ f) := rfl

/-- Display windows for one booking in row order. Retain duplicate slots. -/
def slots (rows : List (Caption C)) (i : Nat) :=
  (rows.filter fun c => c.booking == i).map (·.slot)

theorem mem_slots (rows : List (Caption C)) (i : Nat) (w : Window) :
    w ∈ slots rows i ↔ ∃ c ∈ rows, c.booking = i ∧ c.slot = w := by
  simp [slots]
  grind

@[simp] theorem slots_map (f : C → D) (rows : List (Caption C)) (i : Nat) :
    slots (rows.map (map f)) i = slots rows i := by
  simp [slots,List.filter_map,Function.comp_def]

theorem active_slots_iff (rows : List (Caption C)) (i t : Nat) :
    (∃ w ∈ slots rows i, w.active t) ↔ ∃ c ∈ rows, c.booking = i ∧ c.slot.active t := by
  simp [slots]
  grind

/-- Booking identity and the half-open display interval, independent of content. -/
def timing (r : Caption C) := (r.booking,r.slot)

@[simp] theorem timing_map (f : C → D) (r : Caption C) : (r.map f).timing = r.timing := rfl

/-- Compare two tracks in row order, ignoring content. A missing or extra row
counts as a difference at its zero-based position. -/
def firstTimingDifference? (xs : List (Caption C)) (ys : List (Caption D)) :=
  firstDifferenceBy? timing timing xs ys

theorem firstTimingDifference?_eq_none (xs : List (Caption C)) (ys : List (Caption D)) :
    firstTimingDifference? xs ys = none ↔ xs.map timing = ys.map timing :=
  firstDifferenceBy?_eq_none ..

theorem firstTimingDifference?_spec {xs : List (Caption C)} {ys : List (Caption D)}
    {i : Nat} (hit : firstTimingDifference? xs ys = some i) :
    (∀ j < i, xs[j]?.map timing = ys[j]?.map timing) ∧ xs[i]?.map timing ≠ ys[i]?.map timing :=
  firstDifferenceBy?_spec _ _ hit

theorem slots_eq_of_timing_eq {xs : List (Caption C)} {ys : List (Caption D)}
    (same : xs.map timing = ys.map timing) (i : Nat) : slots xs i = slots ys i := by
  have eq := congrArg (fun ws => (ws.filter (fun p => p.1 == i)).map Prod.snd) same
  simpa [slots,timing,List.filter_map,Function.comp_def] using eq

variable (ticks : C → Nat)

/-- Return each short row and the number of extra ticks it needs. -/
def readingShortfalls (rows : List (Caption C)) : List (Caption C × Nat) :=
  rows.filterMap fun r =>
    let deficit := ticks r.content - (r.slot.stop - r.slot.start)
    if 0 < deficit then some (r,deficit) else none

theorem mem_readingShortfalls {rows : List (Caption C)} {r : Caption C} {n : Nat} :
    (r,n) ∈ readingShortfalls ticks rows ↔
      r ∈ rows ∧ 0 < n ∧ n = ticks r.content - (r.slot.stop - r.slot.start) := by
  simp only [readingShortfalls,List.mem_filterMap]
  constructor
  · rintro ⟨x,m,h⟩
    split at h <;> cases h
    exact ⟨m,by assumption,rfl⟩
  · rintro ⟨m,pos,rfl⟩
    exact ⟨r,m,ite_eq_left pos⟩

end Caption
end Gamelib
