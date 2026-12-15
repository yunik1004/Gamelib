import Gamelib.Core.Grouping
import Gamelib.Time.Coverage
import Gamelib.Time.Voices

namespace Gamelib

/-- The booking index identifies one occurrence in the original audio schedule. -/
structure Caption (C : Type) where
  booking : Nat
  content : C
  slot : Window
  deriving Repr

namespace Caption
open VoicePool
variable {I T C : Type}

structure Report (C : Type) where
  /-- Booking index and first uncovered tick, in booking order. -/
  gaps : List (Nat × Nat)
  /-- Rows without a matching audible interval within tolerance, in input order. -/
  outside : List (Caption C)
  deriving Repr

def Report.ok (r : Report C) := r.gaps.isEmpty && r.outside.isEmpty

variable (rows : List (Caption C))

private def slots (i : Nat) := (rows.filter fun c => c.booking == i).map (·.slot)

private theorem slots_iff (i t : Nat) :
    (∃ w ∈ slots rows i, w.active t) ↔ ∃ c ∈ rows, c.booking = i ∧ c.slot.active t := by
  simp [slots]
  grind

section Intervals
variable (ds : List (Voice T × Nat)) (start : Voice T → Nat)
    (required : Voice T → Bool) (lead linger : Nat)

/-- Tolerances allow extra display time. They never excuse a missing tick. -/
def auditDurations : Report C :=
  let ends := (ds.filter fun p => required p.1).map fun (v,n) =>
    ((v.index,Window.coveredUntil (slots rows v.index) (start v)),start v + n)
  let gaps := (ends.filter fun p => p.1.2 < p.2).map Prod.fst
  let outside := rows.filter fun c => !(ds.any fun (v,n) =>
    v.index == c.booking && 0 < n && start v ≤ c.slot.start + lead &&
    c.slot.stop ≤ start v + n + linger)
  ⟨gaps,outside⟩

-- Index both sides once. The two output lists still follow their own input order.
private def indexedAudit : Report C :=
  let byBooking := groupByKey Caption.booking rows
  let byVoice := groupByKey (fun p => p.1.index) ds
  let ends := (ds.filter fun p => required p.1).map fun (v,n) =>
    let ws := (byBooking.getD v.index []).map (·.slot)
    ((v.index,Window.coveredUntil ws (start v)),start v + n)
  let gaps := (ends.filter fun p => p.1.2 < p.2).map Prod.fst
  let outside := rows.filter fun c => !((byVoice.getD c.booking []).any fun (v,n) =>
    0 < n && start v ≤ c.slot.start + lead && c.slot.stop ≤ start v + n + linger)
  ⟨gaps,outside⟩

@[csimp] private theorem audit_indexed : @auditDurations = @indexedAudit := by
  funext T C rows ds start required lead linger
  simp only [auditDurations,indexedAudit,slots,groupByKey_lookup,List.any_filter,Bool.and_assoc]

/-- Changing content alone preserves all timing diagnostics and their order. -/
theorem auditDurations_map {D : Type} (f : Caption C → D) :
    let change := fun r : Caption C => (⟨r.booking,f r,r.slot⟩ : Caption D)
    let original := auditDurations rows ds start required lead linger
    auditDurations (rows.map change) ds start required lead linger =
      ⟨original.gaps,original.outside.map change⟩ := by
  simp [auditDurations,slots,List.filter_map,List.map_map,Function.comp_def]

variable (live : Voice T → Nat → Prop)
    (interval : ∀ {v n}, (v,n) ∈ ds → ∀ t, start v ≤ t ∧ t < start v + n ↔ live v t)
include interval

theorem auditDurations_iff :
    (auditDurations rows ds start required lead linger).ok ↔
    ((∀ v ∈ ds.map Prod.fst, required v → ∀ t, live v t →
      ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t) ∧
    ∀ c ∈ rows, ∃ p ∈ ds, p.1.index = c.booking ∧ 0 < p.2 ∧
      start p.1 ≤ c.slot.start + lead ∧ c.slot.stop ≤ start p.1 + p.2 + linger) := by
  simp [Report.ok,auditDurations,List.filter_eq_nil_iff,and_assoc]
  intro _
  constructor
  · intro ok w n mem req t playing
    obtain ⟨lo,hi⟩ := (interval mem t).mpr playing
    have bound := ok _ _ _ w n mem req rfl rfl rfl
    exact (slots_iff rows w.index t).mp ((Window.coveredUntil_iff _ _ _).mp bound t lo hi)
  · rintro ok _ _ _ v n mem req rfl rfl rfl
    apply (Window.coveredUntil_iff _ _ _).mpr
    intro t lo hi
    exact (slots_iff rows v.index t).mpr (ok v n mem req t
      ((interval mem t).mp ⟨lo,hi⟩))

/-- A gap identifies the first audible tick without a caption for that occurrence. -/
theorem gapDurations_spec {i t : Nat}
    (h : (i,t) ∈ (auditDurations rows ds start required lead linger).gaps) :
    ∃ v ∈ ds.map Prod.fst, v.index = i ∧ required v ∧
      live v t ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → live v u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u := by
  obtain ⟨p,mp,eq⟩ := List.mem_map.mp h
  obtain ⟨m,lt⟩ := List.mem_filter.mp mp
  obtain ⟨⟨v,n⟩,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨mv,req⟩ := List.mem_filter.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨lo,cover,miss⟩ := Window.coveredUntil_spec (slots rows v.index) (start v)
  refine ⟨v,List.mem_map_of_mem mv,rfl,req,
    (interval mv _).mp ⟨lo,of_decide_eq_true lt⟩,?_,?_⟩
  · intro c mc same active
    obtain ⟨w,mw,a⟩ := (slots_iff rows v.index _).mpr ⟨c,mc,same,active⟩
    exact miss w mw a
  · intro u before heard
    exact (slots_iff rows v.index u).mp
      (cover u ((interval mv u).mpr heard).1 before)

end Intervals

variable [DecidableEq I] (pool : VoicePool T) (bus : I) (bookings : List (Booking I T))
    (required : Voice T → Bool) (lead linger : Nat)

section Trace
variable (trace : List (Frame T))

/-- Check captions against a completed playback trace using original booking indices. -/
def auditTrace :=
  auditDurations rows (traceDurations bus bookings trace) (·.slot.start) required lead linger

variable (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
include path

theorem auditTrace_iff :
    (auditTrace rows bus bookings required lead linger trace).ok ↔
    ((∀ v ∈ requests bus bookings, required v → ∀ t, v ∈ snapshot trace t →
      ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t) ∧
    ∀ c ∈ rows, ∃ p ∈ traceDurations bus bookings trace,
      p.1.index = c.booking ∧ 0 < p.2 ∧ p.1.slot.start ≤ c.slot.start + lead ∧
      c.slot.stop ≤ p.1.slot.start + p.2 + linger) := by
  have eq := auditDurations_iff rows (traceDurations bus bookings trace)
    (·.slot.start) required lead linger (fun v t => v ∈ snapshot trace t)
    (fun m t => (path.duration_iff bus bookings m t).symm)
  rw [traceDurations_order] at eq
  exact eq

theorem gapTrace_spec {i t : Nat}
    (h : (i,t) ∈ (auditTrace rows bus bookings required lead linger trace).gaps) :
    ∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      v ∈ snapshot trace t ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → v ∈ snapshot trace u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u := by
  have gap := gapDurations_spec rows (traceDurations bus bookings trace)
    (·.slot.start) required lead linger (fun v u => v ∈ snapshot trace u)
    (fun m u => (path.duration_iff bus bookings m u).symm) h
  rw [traceDurations_order] at gap
  exact gap

end Trace

/-- Check caption timing over each occurrence's entire playback. -/
def audit : Report C :=
  auditDurations rows (pool.durations bus bookings) (·.slot.start) required lead linger

/-- Every required playing voice has a caption, and every caption belongs to
an audible occurrence on the selected bus within the permitted margins. -/
def Aligned : Prop :=
  (∀ v ∈ requests bus bookings, required v → ∀ t, v ∈ pool.playingAt bus bookings t →
    ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t) ∧
  ∀ c ∈ rows, ∃ p ∈ pool.durations bus bookings,
    p.1.index = c.booking ∧ 0 < p.2 ∧ p.1.slot.start ≤ c.slot.start + lead ∧
    c.slot.stop ≤ p.1.slot.start + p.2 + linger

theorem audit_iff :
    (audit rows pool bus bookings required lead linger).ok ↔
    Aligned rows pool bus bookings required lead linger :=
  auditTrace_iff rows bus bookings required lead linger _ (pool.follows_frames bus bookings)

/-- A gap identifies the first audible tick without a caption for that occurrence. -/
theorem gap_spec {i t : Nat}
    (h : (i,t) ∈ (audit rows pool bus bookings required lead linger).gaps) :
    ∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      v ∈ pool.playingAt bus bookings t ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → v ∈ pool.playingAt bus bookings u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u :=
  gapTrace_spec rows bus bookings required lead linger _ (pool.follows_frames bus bookings) h

/-- Changing content alone preserves all timing diagnostics and their order. -/
theorem audit_map {D : Type} (f : Caption C → D) :
    let change := fun r : Caption C => (⟨r.booking,f r,r.slot⟩ : Caption D)
    let original := audit rows pool bus bookings required lead linger
    audit (rows.map change) pool bus bookings required lead linger =
      ⟨original.gaps,original.outside.map change⟩ := by
  exact auditDurations_map _ _ _ _ _ _ f

end Caption
end Gamelib
