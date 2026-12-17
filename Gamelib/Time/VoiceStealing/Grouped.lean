import Gamelib.Time.VoiceStealing.Group

/-! Schedule a bus with shared and per-group voice limits. -/

namespace Gamelib.VoicePool.Grouped

variable {T G : Type} (p : Grouped T G) [DecidableEq G]

/-- Expire voices before processing new starts in booking order. A later
start at the same tick can displace a voice before it becomes audible. -/
def frames (schedule : Prepared T) := Admission.frames p.admit schedule

/-- Every recorded set of survivors respects both kinds of limits. -/
theorem frames_valid (schedule : Prepared T) :
    ∀ f ∈ p.frames schedule, p.Valid f.playing :=
  Admission.frames_invariant p.admit schedule (fun active _ => p.Valid active) p.valid_nil
    (fun _ _ _ ok => p.valid_filter ok _) (fun _ _ v ok => p.admit_valid ok v)

/-- The same limits hold between events and after the last recorded frame. -/
theorem snapshot_valid (schedule : Prepared T) (tick : Nat) :
    p.Valid (snapshot (p.frames schedule) tick) := by
  unfold snapshot
  rw [List.findRev?_eq_find?_reverse]
  apply p.valid_filter
  cases h : (p.frames schedule).reverse.find? (fun x => decide (x.tick ≤ tick))
  · exact p.valid_nil
  · rename_i f
    exact p.frames_valid schedule f (List.mem_reverse.mp (List.mem_of_find?_eq_some h))

variable {I : Type} [DecidableEq I] (bus : I) (bookings : List (Booking I T))

/-- Every active or arriving request occurs exactly once among survivors
and losses at that tick. A lost voice never resumes. -/
theorem follows_frames :
    Follows (requests bus bookings) [] (times (requests bus bookings))
      (p.frames (prepare bus bookings)) :=
  Admission.follows_frames p.admit p.admit_perm bus bookings

theorem frame_source (f : Frame T) (mem : f ∈ p.frames (prepare bus bookings)) :
    ∀ v ∈ f.playing ++ f.lost, v ∈ requests bus bookings ∧ v.slot.active f.tick :=
  (p.follows_frames bus bookings).source (by simp) f mem

/-- Uninterrupted playback ticks in booking order, including zero for
requests lost on arrival. -/
def durations := traceDurations bus bookings (p.frames (prepare bus bookings))

theorem durations_order :
    (p.durations bus bookings).map Prod.fst = requests bus bookings :=
  traceDurations_order ..

theorem duration_spec {v : Voice T} {n : Nat} (m : (v,n) ∈ p.durations bus bookings) :
    v ∈ requests bus bookings ∧ n ≤ v.slot.stop - v.slot.start ∧
    ((n = v.slot.stop - v.slot.start ∧ ∀ f ∈ p.frames (prepare bus bookings), v ∉ f.lost) ∨
      ∃ f ∈ p.frames (prepare bus bookings), v ∈ f.lost ∧
        f.tick = v.slot.start + n ∧ f.tick < v.slot.stop) :=
  traceDuration_spec bus bookings _ (fun f h w lost =>
    p.frame_source bus bookings f h w (List.mem_append_right _ lost)) m

/-- The reported interval matches the final survivors at every tick. -/
theorem duration_iff {v : Voice T} {n : Nat} (m : (v,n) ∈ p.durations bus bookings)
    (tick : Nat) :
    v ∈ snapshot (p.frames (prepare bus bookings)) tick ↔
      v.slot.start ≤ tick ∧ tick < v.slot.start + n :=
  (p.follows_frames bus bookings).duration_iff bus bookings m tick

variable (need : Voice T → Nat)

/-- Every requested tick from the start of each booking survives admission. -/
def Meets : Prop :=
  ∀ v ∈ requests bus bookings, ∀ t, v.slot.start ≤ t → t < v.slot.start + need v →
    v ∈ snapshot (p.frames (prepare bus bookings)) t

/-- Return each voice whose playback ended before its required duration. -/
def shortfalls :=
  (p.durations bus bookings).filter fun (v,n) => n < need v

theorem shortfalls_empty_iff :
    p.shortfalls bus bookings need = [] ↔ p.Meets bus bookings need :=
  (p.follows_frames bus bookings).shortfalls_empty_iff bus bookings need

end Gamelib.VoicePool.Grouped
