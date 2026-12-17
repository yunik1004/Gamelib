import Gamelib.Time.Voices.Admission
import Gamelib.Time.Voices.Measurement

/-! Admit voices sequentially, protect incumbents and measure uninterrupted playback. -/

namespace Gamelib.VoicePool

/-- Score each incumbent for an incoming voice at its start tick.
None protects the incumbent. Lower scores are removed first. -/
structure Stealing (T : Type) where
  limit : Nat
  score : Voice T → Voice T → Option Nat

namespace Stealing
variable {T : Type} (policy : Stealing T)

/-- The active list is oldest first, with input order breaking same-tick ties. -/
def victim (incoming : Voice T) (active : List (Voice T)) : Option (Voice T) := do
  let n ← (active.filterMap (policy.score incoming)).min?
  active.find? fun v => policy.score incoming v == some n

theorem victim_none (incoming : Voice T) (active : List (Voice T)) :
    policy.victim incoming active = none ↔ ∀ v ∈ active, policy.score incoming v = none := by
  unfold victim
  cases h : (active.filterMap (policy.score incoming)).min? with
  | none =>
    refine iff_of_true rfl ?_
    intro v mem
    cases e : policy.score incoming v with
    | none => rfl
    | some n =>
      have m := List.mem_filterMap.mpr ⟨v,mem,e⟩
      rw [List.min?_eq_none_iff.mp h] at m
      contradiction
  | some n =>
    obtain ⟨v,mem,eq⟩ := List.mem_filterMap.mp (List.min?_eq_some_iff.mp h).1
    change (active.find? (fun v => policy.score incoming v == some n)) = none ↔ _
    simp only [List.find?_eq_none,beq_iff_eq]
    exact ⟨fun bad => (bad v mem eq).elim,fun bad => by simp [bad v mem] at eq⟩

theorem victim_spec {incoming v : Voice T} {active : List (Voice T)}
    (hit : policy.victim incoming active = some v) :
    ∃ n before after, policy.score incoming v = some n ∧ active = before ++ v :: after ∧
      (∀ w ∈ before, ∀ m, policy.score incoming w = some m → n < m) ∧
      (∀ w ∈ after, ∀ m, policy.score incoming w = some m → n ≤ m) := by
  unfold victim at hit
  cases h : (active.filterMap (policy.score incoming)).min? with
  | none => simp [h] at hit
  | some n =>
    rw [h] at hit
    change active.find? (fun v => policy.score incoming v == some n) = some v at hit
    simp only [List.find?_eq_some_iff_append,beq_iff_eq] at hit
    obtain ⟨eq,before,after,rfl,earlier⟩ := hit
    have best := (List.min?_eq_some_iff.mp h).2
    refine ⟨n,before,after,eq,rfl,?_,?_⟩
    · intro w mem m e
      have le := best m (List.mem_filterMap.mpr ⟨w,by simp [mem],e⟩)
      have ne := earlier w mem
      simp [e] at ne
      omega
    · intro w mem m e
      exact best m (List.mem_filterMap.mpr ⟨w,by simp [mem],e⟩)

/-- Return the next active list and the one lost voice, if any. -/
def admit (active : List (Voice T)) (incoming : Voice T) :
    List (Voice T) × Option (Voice T) :=
  if active.length < policy.limit then (active ++ [incoming],none)
  else
    match policy.victim incoming active with
    | none => (active,some incoming)
    | some v =>
      let keep := active.eraseP fun w => policy.score incoming w == policy.score incoming v
      (keep ++ [incoming],some v)

theorem reject (active : List (Voice T)) (incoming : Voice T)
    (full : policy.limit ≤ active.length)
    (safe : ∀ v ∈ active, policy.score incoming v = none) :
    policy.admit active incoming = (active,some incoming) := by
  simp [admit,Nat.not_lt.mpr full,(policy.victim_none incoming active).mpr safe]

theorem replace_oldest {active : List (Voice T)} {incoming v : Voice T}
    (full : policy.limit ≤ active.length) (hit : policy.victim incoming active = some v) :
    ∃ before after, active = before ++ v :: after ∧
      policy.admit active incoming = (before ++ after ++ [incoming],some v) ∧
      ∀ w ∈ before, policy.score incoming w ≠ policy.score incoming v := by
  obtain ⟨n,b,a,eq,split,strict,_⟩ := policy.victim_spec hit
  have ne : ∀ w ∈ b, policy.score incoming w ≠ policy.score incoming v := by
    intro w mem same
    exact Nat.lt_irrefl n (strict w mem n (same.trans eq))
  refine ⟨b,a,split,?_,ne⟩
  simp only [admit,ite_eq_right (Nat.not_lt.mpr full),hit]
  rw [split,List.eraseP_append_right _ (by simpa using ne),List.eraseP_cons_of_pos (by simp)]

theorem admit_bound {active : List (Voice T)} (bound : active.length ≤ policy.limit)
    (incoming : Voice T) : (policy.admit active incoming).1.length ≤ policy.limit := by
  unfold admit
  split
  · simp; omega
  split
  · exact bound
  · rename_i v hit
    obtain ⟨n,b,a,_,rfl,_,_⟩ := policy.victim_spec hit
    have mem : v ∈ b ++ v :: a := by simp
    simp only [List.length_append,List.length_singleton,
      List.length_eraseP_of_mem (p := fun w => policy.score incoming w == policy.score incoming v) mem (by simp)]
    simp at bound ⊢
    omega

theorem keep_protected {active : List (Voice T)} {incoming v : Voice T} (mem : v ∈ active)
    (safe : policy.score incoming v = none) :
    v ∈ (policy.admit active incoming).1 := by
  unfold admit
  split
  · exact List.mem_append_left _ mem
  split
  · exact mem
  · rename_i w hit
    obtain ⟨_,_,_,eq,_⟩ := policy.victim_spec hit
    apply List.mem_append_left
    exact (List.mem_eraseP_of_neg (by simp [safe,eq])).mpr mem

/-- Process starts one by one. A later arrival can displace an earlier one
at the same tick before the frame becomes audible. -/
def frames (schedule : Prepared T) := Admission.frames policy.admit schedule

theorem frames_bound (schedule : Prepared T) :
    ∀ f ∈ policy.frames schedule, f.playing.length ≤ policy.limit := by
  apply Admission.frames_invariant policy.admit schedule (fun active _ => active.length ≤ policy.limit)
  · exact Nat.zero_le _
  · exact fun active _ t ok => Nat.le_trans (List.length_filter_le _ active) ok
  · exact fun _ _ v ok => policy.admit_bound ok v

theorem admit_perm (active : List (Voice T)) (v : Voice T) :
    ((policy.admit active v).1 ++ (policy.admit active v).2.toList).Perm (v :: active) := by
  by_cases room : active.length < policy.limit
  · simp [admit,room]
  cases h : policy.victim v active with
  | none =>
    rw [policy.reject active v (Nat.le_of_not_lt room) ((policy.victim_none v active).mp h)]
    exact List.perm_append_comm (l₂ := [v])
  | some w =>
    obtain ⟨b,a,eq,change,_⟩ := policy.replace_oldest (Nat.le_of_not_lt room) h
    rw [change,eq]
    change ((b ++ a ++ [v]) ++ [w]).Perm _
    exact ((List.perm_append_comm (l₂ := [v])).append_right [w]).trans
      (.cons v ((List.perm_append_comm (l₁ := b ++ a) (l₂ := [w])).trans
        (List.perm_middle (l₁ := b) (l₂ := a) (a := w)).symm))

variable {I : Type} [DecidableEq I] (bus : I) (bookings : List (Booking I T))

theorem follows_frames :
    Follows (requests bus bookings) [] (times (requests bus bookings))
      (policy.frames (prepare bus bookings)) :=
  Admission.follows_frames policy.admit policy.admit_perm bus bookings

theorem frame_source (f : Frame T) (mem : f ∈ policy.frames (prepare bus bookings)) :
    ∀ v ∈ f.playing ++ f.lost, v ∈ requests bus bookings ∧ v.slot.active f.tick :=
  (policy.follows_frames bus bookings).source (by simp) f mem

def durations := traceDurations bus bookings (policy.frames (prepare bus bookings))

theorem durations_order :
    (policy.durations bus bookings).map Prod.fst = requests bus bookings :=
  traceDurations_order ..

theorem duration_spec {v : Voice T} {n : Nat} (m : (v,n) ∈ policy.durations bus bookings) :
    v ∈ requests bus bookings ∧ n ≤ v.slot.stop - v.slot.start ∧
    ((n = v.slot.stop - v.slot.start ∧ ∀ f ∈ policy.frames (prepare bus bookings), v ∉ f.lost) ∨
      ∃ f ∈ policy.frames (prepare bus bookings), v ∈ f.lost ∧
        f.tick = v.slot.start + n ∧ f.tick < v.slot.stop) :=
  traceDuration_spec bus bookings _ (fun f h w lost =>
    policy.frame_source bus bookings f h w (List.mem_append_right _ lost)) m

/-- The reported interval matches the final survivors at every tick. -/
theorem duration_iff {v : Voice T} {n : Nat} (m : (v,n) ∈ policy.durations bus bookings)
    (tick : Nat) :
    v ∈ snapshot (policy.frames (prepare bus bookings)) tick ↔
      v.slot.start ≤ tick ∧ tick < v.slot.start + n :=
  (policy.follows_frames bus bookings).duration_iff bus bookings m tick

/-- A rejected or interrupted voice implies that the final survivors fill the pool. -/
theorem full_of_loss (schedule : Prepared T) {f : Frame T}
    (mem : f ∈ policy.frames schedule) (loss : f.lost ≠ []) :
    f.playing.length = policy.limit := by
  refine Nat.le_antisymm (policy.frames_bound schedule f mem) ?_
  exact Admission.frames_invariant policy.admit schedule
    (fun active lost => lost ≠ [] → policy.limit ≤ active.length) (by simp)
    (by simp) (by
      intro active lost v prior dropped
      by_cases room : active.length < policy.limit
      · simp [admit,room] at dropped
        exact (Nat.not_le.mpr room (prior dropped)).elim
      · have len := (policy.admit_perm active v).length_eq
        rw [List.length_append,List.length_cons] at len
        cases h : (policy.admit active v).2 <;> simp [h] at len <;> omega) f mem loss

variable (need : Voice T → Nat)

/-- Every requested tick from the start of each booking survives admission. -/
def Meets : Prop :=
  ∀ v ∈ requests bus bookings, ∀ t, v.slot.start ≤ t → t < v.slot.start + need v →
    v ∈ snapshot (policy.frames (prepare bus bookings)) t

def shortfalls :=
  (policy.durations bus bookings).filter fun (v,n) => n < need v

theorem shortfalls_empty_iff :
    policy.shortfalls bus bookings need = [] ↔ policy.Meets bus bookings need :=
  (policy.follows_frames bus bookings).shortfalls_empty_iff bus bookings need

end Stealing
end Gamelib.VoicePool
