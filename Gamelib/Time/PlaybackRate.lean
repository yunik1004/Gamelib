import Gamelib.Time.EventGrid
import Gamelib.Time.Spacetime.Basic

namespace Gamelib

/-- A fixed ratio of source ticks to playback ticks, measured from tick zero. -/
structure PlaybackRate where
  source : Nat
  playback : Nat
  sourcePos : 0 < source := by decide
  playbackPos : 0 < playback := by decide
  deriving DecidableEq, Repr

namespace PlaybackRate
variable (r : PlaybackRate) {E : Type}

/-- Reject zero in either part of a runtime ratio. -/
def ofTicks? (source playback : Nat) : Option PlaybackRate :=
  if hs : 0 < source then
    if hp : 0 < playback then some ⟨source, playback, hs, hp⟩ else none
  else none

/-- Latest source tick reached at playback tick t. -/
def sourceAt (t : Nat) := t * r.source / r.playback

/-- First playback tick that reaches source tick k. -/
def due (k : Nat) := (k * r.playback + r.source - 1) / r.source

theorem due_le_iff (k t : Nat) : r.due k ≤ t ↔ k ≤ r.sourceAt t := by
  unfold due sourceAt
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul r.sourcePos, Nat.succ_mul,
    Nat.le_div_iff_mul_le r.playbackPos]
  have := r.sourcePos
  omega

end PlaybackRate

/-- An exact source position and the first playback tick reaching each source tick. -/
structure PlaybackClock where
  position : Nat → Rat
  due : Nat → Nat
  nonneg : ∀ t, 0 ≤ position t
  reaches : ∀ k t, due k ≤ t ↔ (k : Rat) ≤ position t

namespace PlaybackRate

def speed (r : PlaybackRate) : Rat := r.source / (r.playback : Rat)

theorem speed_pos (r : PlaybackRate) : 0 < r.speed := by
  rw [speed, Rat.lt_div_iff (Rat.natCast_pos.mpr r.playbackPos), Rat.zero_mul]
  exact Rat.natCast_pos.mpr r.sourcePos

private theorem reaches (r : PlaybackRate) (k t : Nat) :
    r.due k ≤ t ↔ (k : Rat) ≤ (t : Rat) * r.speed := by
  have h := Rat.natCast_pos.mpr r.playbackPos
  have eq : (t : Rat) * r.speed = (t : Rat) * r.source / r.playback := by
    simp [speed, Rat.div_def, Rat.mul_assoc]
  rw [r.due_le_iff, sourceAt, Nat.le_div_iff_mul_le r.playbackPos, eq,
    ← Rat.not_lt, Rat.div_lt_iff h, Rat.not_lt, ← Rat.natCast_mul, ← Rat.natCast_mul,
    Rat.natCast_le_natCast]

def clock (r : PlaybackRate) : PlaybackClock where
  position t := (t : Rat) * r.speed
  due := r.due
  nonneg _ := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt r.speed_pos)
  reaches := r.reaches

end PlaybackRate

namespace PlaybackClock
variable (c : PlaybackClock) {E : Type}

def sourceAt (t : Nat) := (c.position t).floor.toNat

theorem due_le_iff (k t : Nat) : c.due k ≤ t ↔ k ≤ c.sourceAt t := by
  have h : 0 ≤ (c.position t).floor := by
    rw [Rat.le_floor_iff]
    simpa using c.nonneg t
  rw [c.reaches, sourceAt, Int.le_toNat h, Rat.le_floor_iff, Rat.intCast_natCast]

@[simp] theorem fixed_sourceAt (r : PlaybackRate) (t : Nat) :
    r.clock.sourceAt t = r.sourceAt t := by
  apply Nat.le_antisymm
  · rw [← r.due_le_iff]
    exact (r.clock.due_le_iff ..).mpr (Nat.le_refl _)
  · rw [← r.clock.due_le_iff]
    exact (r.due_le_iff ..).mpr (Nat.le_refl _)

private theorem delay_iff (x v : Rat) (hv : 0 < v) (n : Nat) :
    (x / v).ceil.toNat ≤ n ↔ x ≤ (n : Rat) * v := by
  rw [Int.toNat_le, Rat.ceil_le_iff, Rat.intCast_natCast, ← Rat.not_lt, Rat.lt_div_iff hv,
    Rat.not_lt]

/-- Keep playback through tick b and replace the speed from b to b+1 onward.
The new segment starts at the exact fractional position reached at b. -/
def change (b : Nat) (r : PlaybackRate) : PlaybackClock :=
  let anchor := c.position b
  let v := r.speed
  { position := fun t => if t ≤ b then c.position t else anchor + ((t-b : Nat) : Rat) * v
    due := fun k => if (k : Rat) ≤ anchor then c.due k
      else b + (((k : Rat) - anchor) / v).ceil.toNat
    nonneg := by
      intro t
      split
      · exact c.nonneg t
      · have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := t-b)) (Rat.le_of_lt r.speed_pos)
        have ha : 0 ≤ anchor := c.nonneg b
        change 0 ≤ anchor + ((t-b : Nat) : Rat) * r.speed
        grind
    reaches := by
      intro k t
      have old := c.reaches k t
      have atB : c.due k ≤ b ↔ (k : Rat) ≤ anchor := c.reaches k b
      have hv : 0 < v := r.speed_pos
      have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := t-b)) (Rat.le_of_lt hv)
      split
      · split
        · exact old
        · grind
      · split
        · have pos := delay_iff ((k : Rat) - anchor) v hv 0
          simp at pos
          grind
        · rename_i _ ht
          rw [show ∀ d : Nat, b + d ≤ t ↔ d ≤ t-b from by intro d; omega,
            delay_iff _ _ hv]
          grind }

@[simp] theorem change_before (b : Nat) (r : PlaybackRate) {t : Nat} (h : t ≤ b) :
    (c.change b r).position t = c.position t := by
  simp [change, h]

theorem change_after (b : Nat) (r : PlaybackRate) (n : Nat) :
    (c.change b r).position (b+n) = c.position b + (n : Rat) * r.speed := by
  cases n <;> simp [change, Rat.add_zero] <;> omega

theorem sourceAt_mono {a b : Nat} (h : a ≤ b) : c.sourceAt a ≤ c.sourceAt b :=
  (c.due_le_iff ..).mp (Nat.le_trans ((c.due_le_iff ..).mpr (Nat.le_refl _)) h)

theorem due_mono {a b : Nat} (h : a ≤ b) : c.due a ≤ c.due b :=
  (c.due_le_iff ..).mpr (Nat.le_trans h ((c.due_le_iff ..).mp (Nat.le_refl _)))

/-- First source tick still pending just before playback tick t. -/
def boundary : Nat → Nat
  | 0 => 0
  | t + 1 => c.sourceAt t + 1

theorem lt_boundary_iff (k t : Nat) : k < c.boundary t ↔ c.due k < t := by
  cases t <;> simp [boundary, Nat.lt_succ_iff, due_le_iff]

/-- Treat each source tick as an event on the playback clock. -/
def toEventGrid : EventGrid where
  due := c.due
  firstIndex := c.boundary
  firstIndex_le_iff t i := by rw [← Nat.not_lt, c.lt_boundary_iff, Nat.not_lt]

theorem boundary_mono {a b : Nat} (h : a ≤ b) : c.boundary a ≤ c.boundary b :=
  c.toEventGrid.firstIndex_mono h

theorem in_window_iff (k a b : Nat) :
    c.boundary a ≤ k ∧ k < c.boundary b ↔ a ≤ c.due k ∧ c.due k < b := by
  rw [← Nat.not_lt, c.lt_boundary_iff, c.lt_boundary_iff, Nat.not_lt]

variable (emit : Nat → Nat → Timeline Nat E)

/-- Retime every event in emitter order, including ties. To restrict playback to
`[start, stop)`, the emitter must return only events in the half-open source
window it receives. See `events_inside`. -/
def events (start stop : Nat) : Timeline Nat E :=
  (emit (c.boundary start) (c.boundary stop)).map fun e => ⟨c.due e.atTime, e.event⟩

theorem events_inside
    (inside : ∀ a b, ∀ e ∈ emit a b, a ≤ e.atTime ∧ e.atTime < b)
    (a b : Nat) (e : Timed Nat E) (h : e ∈ c.events emit a b) :
    a ≤ e.atTime ∧ e.atTime < b := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact (c.in_window_iff ..).mp (inside _ _ x hx)

theorem events_ordered
    (ordered : ∀ a b, (emit a b).Pairwise (fun x y => x.atTime ≤ y.atTime)) (a b : Nat) :
    (c.events emit a b).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
  rw [events, List.pairwise_map]
  exact (ordered ..).imp fun h => c.due_mono h

theorem events_append
    (split : ∀ a b c, a ≤ b → b ≤ c → emit a b ++ emit b c = emit a c)
    (a b z : Nat) (ab : a ≤ b) (bc : b ≤ z) :
    c.events emit a b ++ c.events emit b z = c.events emit a z := by
  unfold events
  rw [← List.map_append, split _ _ _ (c.boundary_mono ab) (c.boundary_mono bc)]

/-- Changing speed after a window cannot alter the events already delivered. -/
theorem events_before
    (inside : ∀ a b, ∀ e ∈ emit a b, a ≤ e.atTime ∧ e.atTime < b)
    (b : Nat) (r : PlaybackRate) (start stop : Nat) (hs : start ≤ stop) (he : stop ≤ b+1) :
    (c.change b r).events emit start stop = c.events emit start stop := by
  have same (t : Nat) (h : t ≤ b+1) : (c.change b r).boundary t = c.boundary t := by
    cases t with
    | zero => rfl
    | succ n => simp only [boundary, sourceAt, c.change_before b r (show n ≤ b by omega)]
  rw [events, events, same start (by omega), same stop he]
  apply List.map_congr_left
  intro e mem
  have lt := (c.lt_boundary_iff ..).mp (inside _ _ e mem).2
  have hit := (c.reaches e.atTime b).mp (by omega)
  simp only [change, ite_eq_left hit]

end PlaybackClock

namespace PlaybackRate
variable (r : PlaybackRate) {E : Type}

theorem sourceAt_mono {a b : Nat} (h : a ≤ b) : r.sourceAt a ≤ r.sourceAt b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem due_mono {a b : Nat} (h : a ≤ b) : r.due a ≤ r.due b :=
  (r.due_le_iff ..).mpr (Nat.le_trans h ((r.due_le_iff ..).mp (Nat.le_refl _)))

/-- First source tick still pending just before playback tick t. -/
def boundary : Nat → Nat
  | 0 => 0
  | t + 1 => r.sourceAt t + 1

@[simp] theorem clock_boundary (t : Nat) : r.clock.boundary t = r.boundary t := by
  cases t <;> simp [PlaybackClock.boundary, boundary]

theorem lt_boundary_iff (k t : Nat) : k < r.boundary t ↔ r.due k < t := by
  rw [← clock_boundary, PlaybackClock.lt_boundary_iff]
  rfl

/-- Use integer tick arithmetic for a constant playback speed. -/
def toEventGrid : EventGrid where
  due := r.due
  firstIndex := r.boundary
  firstIndex_le_iff t i := by rw [← Nat.not_lt, r.lt_boundary_iff, Nat.not_lt]

@[simp] theorem clock_toEventGrid : r.clock.toEventGrid = r.toEventGrid := by
  have h : r.clock.boundary = r.boundary := funext r.clock_boundary
  simp only [PlaybackClock.toEventGrid, toEventGrid, h]
  rfl

theorem boundary_mono {a b : Nat} (h : a ≤ b) : r.boundary a ≤ r.boundary b :=
  r.toEventGrid.firstIndex_mono h

theorem in_window_iff (k a b : Nat) :
    r.boundary a ≤ k ∧ k < r.boundary b ↔ a ≤ r.due k ∧ r.due k < b := by
  rw [← clock_boundary, ← clock_boundary, PlaybackClock.in_window_iff]
  rfl

variable (emit : Nat → Nat → Timeline Nat E)

/-- Retime every event in emitter order, including ties. To restrict playback to
`[start, stop)`, the emitter must return only events in the half-open source
window it receives. See `events_inside`. -/
def events (start stop : Nat) : Timeline Nat E :=
  (emit (r.boundary start) (r.boundary stop)).map fun e => ⟨r.due e.atTime, e.event⟩

@[simp] theorem clock_events (a b : Nat) :
    r.clock.events emit a b = r.events emit a b := by
  simp only [PlaybackClock.events, events, clock_boundary]
  rfl

theorem events_inside
    (inside : ∀ a b, ∀ e ∈ emit a b, a ≤ e.atTime ∧ e.atTime < b)
    (a b : Nat) (e : Timed Nat E) (h : e ∈ r.events emit a b) :
    a ≤ e.atTime ∧ e.atTime < b := by
  rw [← clock_events] at h
  exact r.clock.events_inside emit inside a b e h

theorem events_ordered
    (ordered : ∀ a b, (emit a b).Pairwise (fun x y => x.atTime ≤ y.atTime)) (a b : Nat) :
    (r.events emit a b).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
  simpa only [clock_events] using r.clock.events_ordered emit ordered a b

theorem events_append
    (split : ∀ a b c, a ≤ b → b ≤ c → emit a b ++ emit b c = emit a c)
    (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    r.events emit a b ++ r.events emit b c = r.events emit a c := by
  simpa only [clock_events] using r.clock.events_append emit split a b c ab bc

end PlaybackRate
end Gamelib
