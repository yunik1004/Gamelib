import Gamelib.Time.Voices.Scheduling

/-! Process arrivals in booking order with a caller-supplied admission rule. -/

namespace Gamelib.VoicePool

/-- Given the current survivors and one arrival, return the new survivors
and at most one rejected or interrupted voice. -/
abbrev Admission (T : Type) :=
  List (Voice T) → Voice T → List (Voice T) × Option (Voice T)

namespace Admission
variable {T : Type} (admit : Admission T)

private def batch (active lost : List (Voice T)) : List (Voice T) → List (Voice T) × List (Voice T)
  | [] => (active,lost.reverse)
  | v :: vs =>
    let next := admit active v
    batch next.1 (next.2.toList ++ lost) vs

private def run (active : List (Voice T)) (acc : List (Frame T)) :
    List (Nat × List (Voice T)) → List (Frame T)
  | [] => acc.reverse
  | (t,starts) :: rest =>
    let next := admit.batch (active.filter fun v => v.slot.active t) [] starts
    run next.1 (⟨t,next.1,next.2⟩ :: acc) rest

/-- Process starts one by one. A later arrival can displace an earlier one
at the same tick before the frame becomes audible. -/
def frames (schedule : Prepared T) := admit.run [] [] schedule.arrivalsAtTicks

private theorem batch_invariant (P : List (Voice T) → List (Voice T) → Prop)
    (step : ∀ active lost v, P active lost →
      P (admit active v).1 (lost ++ (admit active v).2.toList))
    (active lost incoming : List (Voice T)) (ok : P active lost.reverse) :
    P (admit.batch active lost incoming).1 (admit.batch active lost incoming).2 := by
  induction incoming generalizing active lost with
  | nil => exact ok
  | cons v vs ih =>
    rw [batch]
    apply ih
    cases h : (admit active v).2 <;> simpa [h] using step active lost.reverse v ok

/-- Prove a property of survivors and losses in each frame. Expire old
voices before the first arrival. Reset the loss list at each new tick. -/
theorem frames_invariant (schedule : Prepared T) (P : List (Voice T) → List (Voice T) → Prop)
    (initial : P [] [])
    (expire : ∀ active lost t, P active lost → P (active.filter fun v => v.slot.active t) [])
    (step : ∀ active lost v, P active lost →
      P (admit active v).1 (lost ++ (admit active v).2.toList)) :
    ∀ f ∈ admit.frames schedule, P f.playing f.lost := by
  suffices ∀ (bs : List (Nat × List (Voice T))) (active lost : List (Voice T))
      (acc : List (Frame T)), P active lost →
      (∀ f ∈ acc, P f.playing f.lost) →
      ∀ f ∈ admit.run active acc bs, P f.playing f.lost from
    this _ [] [] [] initial (by simp)
  intro bs
  induction bs with
  | nil => simp [run]
  | cons b rest ih =>
    obtain ⟨t,starts⟩ := b
    intro active lost acc valid prior
    have ok := admit.batch_invariant P step _ [] starts (expire active lost t valid)
    rw [run]
    exact ih _ _ _ ok (List.forall_mem_cons.mpr ⟨ok,prior⟩)

variable (account : ∀ active v, ((admit active v).1 ++ (admit active v).2.toList).Perm (v :: active))
include account in
private theorem batch_perm (active lost incoming : List (Voice T)) :
    ((admit.batch active lost incoming).1 ++ (admit.batch active lost incoming).2).Perm
      (active ++ lost ++ incoming) := by
  induction incoming generalizing active lost with
  | nil => simpa [batch] using (List.reverse_perm lost).append_left active
  | cons v vs ih =>
    rw [batch]
    refine (ih _ _).trans ?_
    rw [← List.append_assoc]
    exact (((account active v).append_right lost).append_right vs).trans
      (by simpa using (List.perm_middle (a := v) (l₁ := active ++ lost) (l₂ := vs)).symm)

variable {I : Type} [DecidableEq I] (bus : I) (bookings : List (Booking I T))

private theorem run_acc (active : List (Voice T)) (acc : List (Frame T))
    (batches : List (Nat × List (Voice T))) :
    admit.run active acc batches = acc.reverse ++ admit.run active [] batches := by
  induction batches generalizing active acc with
  | nil => simp [run]
  | cons b rest ih =>
    obtain ⟨t,starts⟩ := b
    simp only [run]
    rw [ih _ (_ :: acc),ih _ [_]]
    simp

/-- Agreement below a capacity suffices for identical playback and loss order
when each batch of survivors and losses fits that capacity. -/
theorem frames_congr (other : Admission T) (schedule : Prepared T) (cap : Nat)
    (account : ∀ active v, ((admit active v).1 ++ (admit active v).2.toList).Perm (v :: active))
    (bounded : ∀ f ∈ admit.frames schedule, (f.playing ++ f.lost).length ≤ cap)
    (same : ∀ active v, active.length < cap → admit active v = other active v) :
    admit.frames schedule = other.frames schedule := by
  have agree (active lost starts : List (Voice T))
      (fits : active.length + starts.length ≤ cap) :
      admit.batch active lost starts = other.batch active lost starts := by
    induction starts generalizing active lost with
    | nil => rfl
    | cons v vs ih =>
      rw [List.length_cons] at fits
      have len := (account active v).length_eq
      rw [List.length_append,List.length_cons] at len
      rw [batch,batch,← same active v (by omega)]
      exact ih _ _ (by omega)
  unfold frames at bounded ⊢
  generalize schedule.arrivalsAtTicks = batches at bounded ⊢
  suffices ∀ active, (∀ f ∈ admit.run active [] batches, (f.playing ++ f.lost).length ≤ cap) →
      admit.run active [] batches = other.run active [] batches from this [] bounded
  clear bounded
  induction batches with
  | nil => intro _ _; rfl
  | cons b rest ih =>
    obtain ⟨t,starts⟩ := b
    intro active bound
    rw [run,run_acc] at bound
    simp only [List.reverse_singleton,List.singleton_append,List.forall_mem_cons] at bound
    obtain ⟨fits,tail⟩ := bound
    rw [(admit.batch_perm account _ [] starts).length_eq,List.append_nil,List.length_append] at fits
    rw [run,run,admit.run_acc,other.run_acc,← agree _ [] starts fits,ih _ tail]

include account in
/-- Per-arrival accounting implies trace accounting for a prepared bus. -/
theorem follows_frames :
    Follows (requests bus bookings) [] (times (requests bus bookings))
      (admit.frames (prepare bus bookings)) := by
  unfold frames
  rw [prepared_ticks]
  generalize requests bus bookings = vs
  suffices ∀ (ts : List Nat) (active : List (Voice T)),
      Follows vs active ts (admit.run active []
        (ts.map fun t => (t,vs.filter fun v => v.slot.start == t))) from this _ _
  intro ts
  induction ts with
  | nil => intro active; exact .nil
  | cons t ts ih =>
    intro active
    simp only [List.map_cons]
    rw [run,run_acc]
    refine .cons ?_ (ih _)
    simpa only [List.append_nil] using admit.batch_perm account
      (active.filter fun v => v.slot.active t) [] (vs.filter fun v => v.slot.start == t)

end Admission
end Gamelib.VoicePool
