import Gamelib.Core.NatRange
import Gamelib.Core.Foundation.Sum
import Gamelib.Time.Voices.Durations

/-! Find pool sizes and priorities that meet duration targets. -/

namespace Gamelib.VoicePool

variable {I T : Type}
variable (pool : VoicePool T)
variable [DecidableEq I] (bus : I) (bookings : List (Booking I T))

variable (need : Voice T → Nat)

private def Fits := ∀ v ∈ requests bus bookings, need v ≤ v.slot.stop - v.slot.start

private theorem fits_of_meets (ok : pool.Meets bus bookings need) : Fits bus bookings need := by
  intro v m
  apply Nat.le_of_not_gt
  intro long
  have ordered := v.slot.ordered
  have heard := ok v m v.slot.stop (by omega) (by omega)
  have := (pool.playingAt_iff bus bookings v m _).mp heard
  simp [Window.active] at this

-- Only early losses can violate a feasible prefix requirement.
private def protectedFrames (trace : List (Frame T)) :=
  trace.all fun f => f.lost.all fun v => v.slot.start + need v ≤ f.tick

private theorem protected_iff (fits : Fits bus bookings need) :
    protectedFrames need (pool.frames bus bookings) ↔ pool.Meets bus bookings need := by
  simp only [protectedFrames,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro ok v m t lo hi
    have duration := fits v m
    have := v.slot.ordered
    apply (pool.playingAt_iff bus bookings v m t).mpr
    refine ⟨by simp [Window.active]; omega,?_⟩
    intro f seen le lost
    have bound := ok f seen v lost
    omega
  · intro ok f seen v lost
    have src := (pool.frames_valid bus bookings f seen).2.2.2.1 v
      (List.mem_append_right _ lost)
    apply Nat.le_of_not_gt
    intro early
    have lo : v.slot.start ≤ f.tick := (show v.slot.start ≤ f.tick ∧ f.tick < v.slot.stop by simpa [Window.active] using src.2).1
    have heard := ok v src.1 f.tick lo early
    exact ((pool.playingAt_iff bus bookings v src.1 f.tick).mp heard).2 f seen (Nat.le_refl _) lost

private theorem meets_peak (priority : T → Nat) (fits : Fits bus bookings need) :
    (VoicePool.mk (required bus bookings) priority).Meets bus bookings need := by
  have safe := (required_iff bus bookings _ priority).mp (Nat.le_refl _)
  rw [firstLoss_eq,List.find?_eq_none] at safe
  apply (protected_iff _ bus bookings need fits).mp
  apply List.all_eq_true.mpr
  intro f m
  have empty : f.lost = [] := by simpa using safe f m
  simp [empty]

private theorem full_bound (priority : T → Nat) (fits : Fits bus bookings need)
    (full : (requests bus bookings).all (fun v => v.slot.stop - v.slot.start ≤ need v))
    (k : Nat) (ok : (VoicePool.mk k priority).Meets bus bookings need) :
    required bus bookings ≤ k := by
  let p := VoicePool.mk k priority
  rw [required_iff bus bookings k priority,firstLoss_eq,List.find?_eq_none]
  intro f m
  have protectedAll := (protected_iff p bus bookings need fits).mpr ok
  have all := List.all_eq_true.mp protectedAll f m
  have empty : f.lost = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v lost
    obtain ⟨mem,active⟩ := (p.frames_valid bus bookings f m).2.2.2.1 v (List.mem_append_right _ lost)
    have long := List.all_eq_true.mp full v mem
    have enough := List.all_eq_true.mp all v lost
    simp [Window.active] at active long enough
    omega
  simp [empty]

/-- Find the fewest voices for a fixed priority policy and per-occurrence minimums.
An error identifies the first request longer than its booking. -/
def minimumFor (priority : T → Nat) : Except (Voice T) Nat :=
  let vs := requests bus bookings
  match vs.find? (fun v => v.slot.stop - v.slot.start < need v) with
  | some v => .error v
  | none =>
    if vs.all (fun v => v.slot.stop - v.slot.start ≤ need v) then .ok (required bus bookings) else
    let schedule := prepareRequests vs
    let peak := required bus bookings
    let passes := fun n => protectedFrames need (schedule.frames ⟨n,priority⟩)
    .ok ((NatRange.find? passes 0 peak).getD peak)

theorem minimumFor_spec (priority : T → Nat) :
    match minimumFor bus bookings need priority with
    | .error v => v ∈ requests bus bookings ∧ v.slot.stop - v.slot.start < need v ∧
        ∀ n, ¬ (VoicePool.mk n priority).Meets bus bookings need
    | .ok n => (VoicePool.mk n priority).Meets bus bookings need ∧
        ∀ k, (VoicePool.mk k priority).Meets bus bookings need → n ≤ k := by
  unfold minimumFor
  dsimp only
  cases found : (requests bus bookings).find? (fun v => v.slot.stop - v.slot.start < need v) with
  | some v =>
    have wrong := List.find?_some found
    have bad := of_decide_eq_true wrong
    have mem := List.mem_of_find?_eq_some found
    exact ⟨mem,bad,fun n ok => Nat.not_lt_of_ge (fits_of_meets _ _ _ _ ok v mem) bad⟩
  | none =>
    have fits : Fits bus bookings need := by
      intro v m
      simpa using List.find?_eq_none.mp found v m
    by_cases full : (requests bus bookings).all (fun v => v.slot.stop - v.slot.start ≤ need v)
    · simp only [full,ite_true]
      exact ⟨meets_peak bus bookings need priority fits,full_bound bus bookings need priority fits full⟩
    simp only [full]
    let passes := fun n => protectedFrames need ((prepare bus bookings).frames ⟨n,priority⟩)
    have pass (n) : passes n ↔ (VoicePool.mk n priority).Meets bus bookings need :=
      protected_iff _ _ _ _ fits
    rw [NatRange.find_zero_eq]
    change (VoicePool.mk (((List.range (required bus bookings)).find? passes).getD
      (required bus bookings)) priority).Meets bus bookings need ∧
        ∀ k, (VoicePool.mk k priority).Meets bus bookings need →
          ((List.range (required bus bookings)).find? passes).getD (required bus bookings) ≤ k
    cases h : (List.range (required bus bookings)).find? passes with
    | none =>
      refine ⟨meets_peak bus bookings need priority fits,fun k ok => ?_⟩
      exact Nat.le_of_not_gt fun lt =>
        List.find?_eq_none.mp h k (List.mem_range.mpr lt) ((pass k).mpr ok)
    | some n =>
      obtain ⟨hit,_,earlier⟩ := List.find?_range_eq_some.mp h
      refine ⟨(pass n).mp hit,fun k ok => Nat.le_of_not_gt fun lt => ?_⟩
      simpa [(pass k).mpr ok] using earlier k lt

variable (weight : Voice T → Nat)

private def lossScore (need weight : Voice T → Nat) (played : List (Voice T × Nat)) :=
  sumBy (fun (v,n) => weight v * (need v - n)) (played.filter fun (v,n) => n < need v)

/-- Charge for each missing tick of requested playback. A weight of zero
exempts an occurrence from the score without removing it from the bus. -/
def shortfallCost : Nat :=
  lossScore need weight (pool.durations bus bookings)

theorem shortfallCost_eq :
    pool.shortfallCost bus bookings need weight =
      ((pool.shortfalls bus bookings need).map fun (v,n) => weight v * (need v - n)).sum := rfl

theorem shortfallCost_zero_iff (positive : ∀ v ∈ requests bus bookings, 0 < weight v) :
    pool.shortfallCost bus bookings need weight = 0 ↔ pool.Meets bus bookings need := by
  rw [shortfallCost_eq,← shortfalls_empty_iff]
  cases h : pool.shortfalls bus bookings need with
  | nil => simp
  | cons x xs =>
    obtain ⟨v,n⟩ := x
    have mem : (v,n) ∈ pool.shortfalls bus bookings need := by rw [h]; simp
    obtain ⟨played,lt⟩ := List.mem_filter.mp mem
    have pos := positive v (pool.duration_spec bus bookings played).1
    have missing : n < need v := of_decide_eq_true lt
    have fee := Nat.mul_pos pos (Nat.sub_pos_of_lt missing)
    simp only [List.map_cons,List.sum_cons]
    exact iff_of_false (by omega) (by simp)

variable {P : Type} (limit : Nat) (policies : List P) (priority : P → T → Nat)

/-- Compare named priority policies at a fixed voice limit. Index starts once,
score each policy once and take the first minimum in input order. -/
def bestPriority : Option (P × Nat) :=
  let play := prepareDurations bus bookings
  (policies.map fun p =>
    (p,lossScore need weight (play ⟨limit,priority p⟩))).minOn? Prod.snd

theorem bestPriority_spec :
    let score := fun p => (VoicePool.mk limit (priority p)).shortfallCost bus bookings need weight
    match bestPriority bus bookings need weight limit policies priority with
    | none => policies = []
    | some (p,total) => p ∈ policies ∧ total = score p ∧ ∀ q ∈ policies, total ≤ score q := by
  intro score
  let entries := policies.map fun p => (p,score p)
  change match entries.minOn? Prod.snd with
    | none => policies = []
    | some (p,total) => p ∈ policies ∧ total = score p ∧ ∀ q ∈ policies, total ≤ score q
  rw [List.minOn?_eq_ite]
  by_cases h : entries ≠ []
  · rw [dite_eq_left h]
    have m : entries.minOn Prod.snd h ∈ entries := List.minOn_mem
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp m
    rw [← eq]
    refine ⟨mem,rfl,?_⟩
    intro q mq
    have best := List.apply_minOn_le_of_mem (f := Prod.snd)
      (show (q,score q) ∈ entries from List.mem_map_of_mem mq)
    rw [← eq] at best
    exact best
  · rw [dite_eq_right h]
    simpa [entries] using h

variable (policy : T → Nat) (test : List (Voice T × Nat) → Bool)

/-- Find the first passing size even for a nonmonotone duration check.
Above peak demand the duration list cannot change. -/
def leastForDurations : Option Nat :=
  let play := prepareDurations bus bookings
  NatRange.find? (fun k => test (play ⟨k,policy⟩)) 0 (required bus bookings + 1)

theorem leastForDurations_spec :
    let passes := fun k => test ((VoicePool.mk k policy).durations bus bookings)
    match leastForDurations bus bookings policy test with
    | none => ∀ k, ¬ passes k
    | some n => passes n ∧ ∀ k, passes k → n ≤ k := by
  intro passes
  apply NatRange.find_stable passes (required bus bookings)
  intro k le
  unfold passes
  rw [durations_full _ _ _ (Nat.le_refl _),durations_full _ _ _ le]

end Gamelib.VoicePool
