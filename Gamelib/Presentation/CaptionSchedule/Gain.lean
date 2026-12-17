import Gamelib.Presentation.CaptionSchedule.Timing
import Gamelib.Presentation.CaptionGain.Audit

namespace Gamelib.Caption.Panel

variable {C : Type} (lead linger : Nat)

private theorem Retimed.matches {xs ys : List (Caption C)} (ok : Retimed lead linger xs ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, y.booking = x.booking ∧ Within x.slot lead linger y.slot) ∧
    (∀ y ∈ ys, ∃ x ∈ xs, y.booking = x.booking ∧ Within x.slot lead linger y.slot) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Retimed] at *
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨same,_,inside,tail⟩ := ok
      obtain ⟨a,b⟩ := ih tail
      constructor
      · intro r m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨y,by simp,same,inside⟩
        obtain ⟨q,mq,h⟩ := a r m
        exact ⟨q,List.mem_cons_of_mem _ mq,h⟩
      · intro r m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨x,by simp,same,inside⟩
        obtain ⟨q,mq,h⟩ := b r m
        exact ⟨q,List.mem_cons_of_mem _ mq,h⟩

/-- Starting from zero-margin captions prevents applying the allowances twice. -/
theorem Retimed.auditGain {I A : Type} [DecidableEq I] {xs ys : List (Caption C)}
    {lead linger : Nat} (ok : Retimed lead linger xs ys)
    {pool : VoicePool A} {bus : I} {bookings : List (Booking I A)}
    {fade : VoicePool.Voice A → Fade} {level : VoicePool.Voice A → Rat}
    {required : VoicePool.Voice A → Bool}
    (aligned : Caption.auditGain xs pool bus bookings fade level required 0 0 |>.ok) :
    (Caption.auditGain ys pool bus bookings fade level required lead linger).ok := by
  obtain ⟨cover,inside⟩ := (auditGain_iff ..).mp aligned
  obtain ⟨forward,back⟩ := Retimed.matches lead linger ok
  apply (auditGain_iff ..).mpr
  constructor
  · intro v m req t heard
    obtain ⟨x,mx,eq,on⟩ := cover v m req t heard
    obtain ⟨y,my,same,within⟩ := forward x mx
    refine ⟨y,my,same.trans eq,?_⟩
    unfold Within at within
    simp [Window.active] at on ⊢
    omega
  · intro y m
    obtain ⟨x,mx,same,within⟩ := back y m
    obtain ⟨d,md,eq,pos,lo,hi⟩ := inside x mx
    refine ⟨d,md,eq.trans same.symm,pos,?_⟩
    unfold Within at within
    omega

end Gamelib.Caption.Panel
