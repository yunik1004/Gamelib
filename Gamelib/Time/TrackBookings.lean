import Gamelib.Time.Tracks
import Gamelib.Time.Channels

namespace Gamelib

namespace Cycle
variable (c : Cycle)

/-- Include earlier occurrences that are still playing when the window
opens. A zero-duration clip consumes no time. -/
def overlapping (duration : Nat) (w : Window) : List Nat :=
  if h : duration = 0 then []
  else c.indices ⟨w.start + 1 - duration,w.stop,by have := w.ordered; omega⟩

theorem mem_overlapping (duration : Nat) (w : Window) (i : Nat) :
    i ∈ c.overlapping duration w ↔
      max w.start (c.due i) < min w.stop (c.due i + duration) := by
  have := w.ordered
  unfold overlapping
  split
  · simp; omega
  · rw [mem_indices]
    simp [Window.active]
    omega

theorem overlapping_unique (duration : Nat) (w : Window) :
    (c.overlapping duration w).Nodup := by
  unfold overlapping
  split
  · simp
  · exact List.nodup_range'

end Cycle

namespace Cadence

variable {K I : Type} [DecidableEq K] (cycle : K → Cycle)
  (keys : List K) (bus : K → I) (duration : K → Nat) (w : Window)

/-- Clip each occurrence to the playback window. Tasks retain the original
track key and index, including clips that started before the window. -/
def bookings : List (Booking I (K × Nat)) :=
  keys.eraseDups.flatMap fun k =>
    let c := cycle k
    (c.overlapping (duration k) w).attach.map fun i =>
      ⟨bus k,(k,i.val),⟨max w.start (c.due i.val),min w.stop (c.due i.val + duration k),
        (c.mem_overlapping _ _ _).mp i.property⟩⟩

theorem bookings_unique :
    ((bookings cycle keys bus duration w).map Booking.task).Nodup := by
  unfold bookings
  rw [List.map_flatMap]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    simp only [List.map_map,Function.comp_def]
    rw [List.attach_map_val (f := fun i => (k,i)),List.pairwise_map]
    exact ((cycle k).overlapping_unique (duration k) w).imp (by simp)
  · apply (eraseDups_nodup keys).imp
    intro a b ne x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_,⟨i,_,rfl⟩,rfl⟩ := hx
    obtain ⟨_,⟨j,_,rfl⟩,rfl⟩ := hy
    simp [ne]

variable [DecidableEq I] (owner : I)

theorem active_iff (k : K) (i t : Nat) :
    (k,i) ∈ Capacity.activeAt owner (bookings cycle keys bus duration w) t ↔
      k ∈ keys ∧ bus k = owner ∧ w.active t ∧
        (cycle k).due i ≤ t ∧ t < (cycle k).due i + duration k := by
  simp only [Capacity.activeAt,List.mem_map,List.mem_filter,bookings,List.mem_flatMap,
    List.mem_eraseDups,List.mem_attach,true_and,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨⟨a,mem,j,rfl⟩,eq,act⟩,hit⟩
    cases hit
    simp [Window.active] at act ⊢
    grind
  · rintro ⟨mem,eq,act,lo,hi⟩
    simp [Window.active] at act
    have hit := ((cycle k).mem_overlapping (duration k) w i).mpr (by omega)
    refine ⟨_,⟨⟨k,mem,⟨i,hit⟩,rfl⟩,eq,?_⟩,rfl⟩
    simp [Window.active]
    omega

/-- Count active occurrences without constructing a playback history.
The number of operations per track is independent of the clip length. -/
def demand (t : Nat) : Nat :=
  ((keys.eraseDups.filter fun k => bus k == owner).map fun k =>
    let c := cycle k
    c.before (t+1) - c.before (t+1-duration k)).sum

private def playing (t : Nat) :=
  (keys.eraseDups.filter fun k => bus k == owner).flatMap fun k =>
    ((cycle k).overlapping (duration k) ⟨t,t+1,by omega⟩).map (k,·)

private theorem playing_length (t : Nat) :
    (playing cycle keys bus duration owner t).length = demand cycle keys bus duration owner t := by
  unfold playing demand
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro k _
  by_cases h : duration k = 0 <;> simp [Cycle.overlapping,h,Cycle.indices]

private theorem playing_unique (t : Nat) :
    (playing cycle keys bus duration owner t).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    rw [List.pairwise_map]
    exact ((cycle k).overlapping_unique _ _).imp (by simp)
  · apply ((eraseDups_nodup keys).filter _).imp
    intro a b ne x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact fun h => ne (Prod.mk.inj h).1

theorem active_length (t : Nat) :
    (Capacity.activeAt owner (bookings cycle keys bus duration w) t).length =
      if w.active t then demand cycle keys bus duration owner t else 0 := by
  split
  next inside =>
    rw [← playing_length cycle]
    apply List.Perm.length_eq
    have unique : (Capacity.activeAt owner (bookings cycle keys bus duration w) t).Nodup :=
      (bookings_unique cycle keys bus duration w).sublist
        ((List.filter_sublist (p := fun b : Booking I (K × Nat) =>
          b.owner == owner && b.slot.active t)).map Booking.task)
    apply (List.perm_ext_iff_of_nodup unique (playing_unique cycle ..)).mpr
    rintro ⟨k,i⟩
    rw [active_iff]
    simp [playing,List.mem_flatMap,List.mem_map,Cycle.mem_overlapping,inside]
    grind
  next outside =>
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨k,i⟩ hit
    exact outside ((active_iff cycle ..).mp hit).2.2.1

/-- The minimum channel count fits a budget exactly when every tick in
the window fits it, even if clips from the same track overlap. -/
theorem channels_iff (limit : Nat) :
    (Booking.channels owner (bookings cycle keys bus duration w)).length ≤ limit ↔
      ∀ t, w.active t → demand cycle keys bus duration owner t ≤ limit := by
  let bs := bookings cycle keys bus duration w
  constructor
  · intro le t inside
    have bound := (Booking.channels_packing owner bs).bound owner bs t
    rw [active_length cycle,ite_eq_left inside] at bound
    exact Nat.le_trans bound le
  · intro bound
    rw [Booking.channels_eq_peak owner bs limit]
    let c : Capacity (K × Nat) := {limit}
    let t := c.peakTime owner bs
    change c.loadAt owner bs t ≤ limit
    have eq : c.loadAt owner bs t = (Capacity.activeAt owner bs t).length := by
      simp [Capacity.loadAt,Capacity.load,c,List.map_const',List.sum_replicate_nat]
    rw [eq,active_length cycle]
    split
    · exact bound t ‹_›
    · exact Nat.zero_le _

namespace Timing

variable {K I : Type} [DecidableEq K] (timing : Timing K)
  (keys : List K) (bus : K → I) (duration : K → Nat) (w : Window)

/-- Clip each occurrence to the playback window. Tasks retain the original
track key and index, including clips that started before the window. -/
def bookings := Cadence.bookings timing.cycle keys bus duration w

theorem bookings_unique :
    ((timing.bookings keys bus duration w).map Booking.task).Nodup :=
  Cadence.bookings_unique timing.cycle keys bus duration w

variable [DecidableEq I] (owner : I)

theorem active_iff (k : K) (i t : Nat) :
    (k,i) ∈ Capacity.activeAt owner (timing.bookings keys bus duration w) t ↔
      k ∈ keys ∧ bus k = owner ∧ w.active t ∧
        (timing.cycle k).due i ≤ t ∧ t < (timing.cycle k).due i + duration k :=
  Cadence.active_iff timing.cycle keys bus duration w owner k i t

/-- Count active occurrences without constructing a playback history.
The number of operations per track is independent of the clip length. -/
def demand (t : Nat) := Cadence.demand timing.cycle keys bus duration owner t

theorem active_length (t : Nat) :
    (Capacity.activeAt owner (timing.bookings keys bus duration w) t).length =
      if w.active t then timing.demand keys bus duration owner t else 0 :=
  Cadence.active_length timing.cycle keys bus duration w owner t

theorem channels_iff (limit : Nat) :
    (Booking.channels owner (timing.bookings keys bus duration w)).length ≤ limit ↔
      ∀ t, w.active t → timing.demand keys bus duration owner t ≤ limit :=
  Cadence.channels_iff timing.cycle keys bus duration w owner limit

end Timing
end Cadence
end Gamelib
