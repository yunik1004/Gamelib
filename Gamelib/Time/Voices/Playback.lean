import Gamelib.Time.Voices.Scheduling
import Gamelib.Time.Capacity.Peak.Basic

/-! Relate losses to peak demand and size a voice pool. -/

namespace Gamelib.VoicePool

variable {I T : Type}

variable (pool : VoicePool T)

variable [DecidableEq I] (bus : I) (bookings : List (Booking I T))

/-- Every booking consumes one voice. Use the same demand model for bus sizing. -/
def capacity : Capacity T := {limit := pool.limit}

private theorem unit_load (xs : List T) : pool.capacity.load xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Capacity.load,capacity] at ih ⊢; omega

private theorem demand (tick : Nat) :
    pool.capacity.loadAt bus bookings tick =
      ((requests bus bookings).filter (fun v => v.slot.active tick)).length := by
  rw [Capacity.loadAt,unit_load,Capacity.activeAt,List.length_map]
  unfold requests
  rw [List.filter_map,List.length_map,List.filter_filter]
  conv => lhs; rw [← List.zipIdx_map_fst 0 bookings,List.filter_map,List.length_map]
  simp [Function.comp_def,Bool.and_comm]

theorem demand_before_loss (tick : Nat)
    (safe : ∀ f ∈ pool.frames bus bookings, f.tick ≤ tick → f.lost = []) :
    pool.capacity.loadAt bus bookings tick ≤ pool.limit := by
  rw [pool.demand]
  apply Nat.le_trans _ (pool.playingAt_bound bus bookings tick)
  apply List.Nodup.length_le_of_subset ((requests_nodup bus bookings).filter _)
  intro v mem
  obtain ⟨requested,live⟩ := List.mem_filter.mp mem
  apply ((pool.follows_frames bus bookings).snapshot_iff bus bookings v requested tick).mpr
  exact ⟨live,fun f h before => by simp [safe f h before]⟩

theorem loss_overload {f : Frame T} (mem : f ∈ pool.frames bus bookings) (lost : f.lost ≠ []) :
    pool.limit < pool.capacity.loadAt bus bookings f.tick := by
  obtain ⟨_,full,nd,live,_⟩ := pool.frames_valid bus bookings f mem
  rw [pool.demand]
  have le := nd.length_le_of_subset (l₂ := (requests bus bookings).filter
    (fun v => v.slot.active f.tick)) fun v m => List.mem_filter.mpr (live v m)
  rw [List.length_append,full lost] at le
  have : f.lost.length ≠ 0 := by simpa using lost
  omega

/-- The first loss occurs at the earliest tick when the original demand exceeds
the limit. Later overloads can include voices that have already been dropped. -/
theorem firstLoss_spec {f : Frame T} (hit : pool.firstLoss bus bookings = some f) :
    f ∈ pool.frames bus bookings ∧ f.lost ≠ [] ∧
    pool.limit < pool.capacity.loadAt bus bookings f.tick ∧
    ∀ t, t < f.tick → pool.capacity.loadAt bus bookings t ≤ pool.limit := by
  rw [firstLoss_eq] at hit
  have mem := List.mem_of_find?_eq_some hit
  have lost : f.lost ≠ [] := by simpa using List.find?_some hit
  refine ⟨mem,lost,pool.loss_overload bus bookings mem lost,?_⟩
  obtain ⟨_,before,after,eq,clean⟩ := List.find?_eq_some_iff_append.mp hit
  have order := pool.no_resumption bus bookings
  rw [eq,List.pairwise_append] at order
  have later := (List.pairwise_cons.mp order.2.1).1
  intro t lt
  apply pool.demand_before_loss
  intro g m le
  rw [eq] at m
  rcases List.mem_append.mp m with early | rest
  · simpa using clean g early
  · rcases List.mem_cons.mp rest with rfl | tail
    · omega
    · have := (later g tail).1
      omega

/-- Peak demand is the minimum number of voices that preserves every booking. -/
theorem firstLoss_none_iff :
    pool.firstLoss bus bookings = none ↔ pool.capacity.peak bus bookings ≤ pool.limit := by
  constructor
  · intro none
    rw [firstLoss_eq] at none
    apply pool.demand_before_loss
    intro f m _
    simpa using List.find?_eq_none.mp none f m
  · intro bound
    cases h : pool.firstLoss bus bookings with
    | none => rfl
    | some f =>
      have over := (pool.firstLoss_spec bus bookings h).2.2.1
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans
        (pool.capacity.peak_spec bus bookings f.tick).1 bound) over)

/-- Size a bus before deciding on a priority function. -/
def required : Nat := ({limit := 0} : Capacity T).peak bus bookings

/-- Survivors and losses at a tick are distinct active requests, so their
combined count never exceeds peak demand. -/
theorem Follows.frame_le_required {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
    {f : Frame T} (mem : f ∈ trace) :
    (f.playing ++ f.lost).length ≤ required bus bookings := by
  have nd := (path.distinct (requests_nodup bus bookings) (by simp) (by simp) (times_sorted _)).1 f mem
  let base : VoicePool T := ⟨0,fun _ => 0⟩
  have le := (base.capacity.peak_spec bus bookings f.tick).1
  rw [base.demand] at le
  apply Nat.le_trans _ le
  exact nd.length_le_of_subset fun v m => List.mem_filter.mpr (path.source (by simp) f mem v m)

theorem required_iff (limit : Nat) (priority : T → Nat) :
    required bus bookings ≤ limit ↔
      (VoicePool.mk limit priority).firstLoss bus bookings = none :=
  ((VoicePool.mk limit priority).firstLoss_none_iff bus bookings).symm

end Gamelib.VoicePool
