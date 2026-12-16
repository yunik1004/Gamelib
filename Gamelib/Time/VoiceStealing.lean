import Gamelib.Time.Voices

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

private def batch (active lost : List (Voice T)) : List (Voice T) → List (Voice T) × List (Voice T)
  | [] => (active,lost.reverse)
  | v :: vs =>
    let next := policy.admit active v
    batch next.1 (next.2.toList ++ lost) vs

private theorem batch_bound {active : List (Voice T)} (bound : active.length ≤ policy.limit)
    (lost incoming : List (Voice T)) :
    (policy.batch active lost incoming).1.length ≤ policy.limit := by
  induction incoming generalizing active lost with
  | nil => exact bound
  | cons v vs ih => exact ih (policy.admit_bound bound v) _

private def run (active : List (Voice T)) (acc : List (Frame T)) :
    List (Nat × List (Voice T)) → List (Frame T)
  | [] => acc.reverse
  | (t,starts) :: rest =>
    let next := policy.batch (active.filter fun v => v.slot.active t) [] starts
    run next.1 (⟨t,next.1,next.2⟩ :: acc) rest

/-- Process starts one by one. A later arrival can displace an earlier one
at the same tick before the frame becomes audible. -/
def frames (schedule : Prepared T) := policy.run [] [] schedule.arrivalsAtTicks

theorem frames_bound (schedule : Prepared T) :
    ∀ f ∈ policy.frames schedule, f.playing.length ≤ policy.limit := by
  suffices ∀ (batches : List (Nat × List (Voice T))) (active : List (Voice T))
      (acc : List (Frame T)), active.length ≤ policy.limit →
      (∀ f ∈ acc, f.playing.length ≤ policy.limit) →
      ∀ f ∈ policy.run active acc batches, f.playing.length ≤ policy.limit from
    this _ [] [] (Nat.zero_le _) (by simp)
  intro batches
  induction batches with
  | nil => simp [run]
  | cons b rest ih =>
    obtain ⟨t,starts⟩ := b
    intro active acc bound prior
    have ok := policy.batch_bound (Nat.le_trans
      (List.length_filter_le (fun v => v.slot.active t) active) bound) [] starts
    rw [run]
    exact ih _ _ ok (List.forall_mem_cons.mpr ⟨ok,prior⟩)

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

private theorem batch_perm (active lost incoming : List (Voice T)) :
    ((policy.batch active lost incoming).1 ++ (policy.batch active lost incoming).2).Perm
      (active ++ lost ++ incoming) := by
  induction incoming generalizing active lost with
  | nil => simpa [batch] using (List.reverse_perm lost).append_left active
  | cons v vs ih =>
    rw [batch]
    refine (ih _ _).trans ?_
    rw [← List.append_assoc]
    exact (((policy.admit_perm active v).append_right lost).append_right vs).trans
      (by simpa using (List.perm_middle (a := v) (l₁ := active ++ lost) (l₂ := vs)).symm)

variable {I : Type} [DecidableEq I] (bus : I) (bookings : List (Booking I T))

private theorem run_acc (active : List (Voice T)) (acc : List (Frame T))
    (batches : List (Nat × List (Voice T))) :
    policy.run active acc batches = acc.reverse ++ policy.run active [] batches := by
  induction batches generalizing active acc with
  | nil => simp [run]
  | cons b rest ih =>
    obtain ⟨t,starts⟩ := b
    simp only [run]
    rw [ih _ (_ :: acc),ih _ [_]]
    simp

theorem follows_frames :
    Follows (requests bus bookings) [] (times (requests bus bookings))
      (policy.frames (prepare bus bookings)) := by
  unfold frames
  rw [prepared_ticks]
  generalize requests bus bookings = vs
  suffices ∀ (ts : List Nat) (active : List (Voice T)),
      Follows vs active ts (policy.run active []
        (ts.map fun t => (t,vs.filter fun v => v.slot.start == t))) from this _ _
  intro ts
  induction ts with
  | nil => intro active; exact .nil
  | cons t ts ih =>
    intro active
    simp only [List.map_cons]
    rw [run,run_acc]
    refine .cons ?_ (ih _)
    simpa only [List.append_nil] using policy.batch_perm
      (active.filter fun v => v.slot.active t) [] (vs.filter fun v => v.slot.start == t)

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

private theorem batch_fits (active incoming : List (Voice T))
    (room : active.length + incoming.length ≤ policy.limit) :
    (policy.batch active [] incoming).2 = [] := by
  induction incoming generalizing active with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at room
    have free : active.length < policy.limit := by omega
    simp only [batch,admit,free,↓reduceIte,Option.toList_none,List.nil_append]
    apply ih
    simp only [List.length_append,List.length_singleton]
    omega

private theorem run_fits (active : List (Voice T)) (batches : List (Nat × List (Voice T)))
    (f : Frame T) (mem : f ∈ policy.run active [] batches)
    (room : (f.playing ++ f.lost).length ≤ policy.limit) : f.lost = [] := by
  induction batches generalizing active with
  | nil => simp [run] at mem
  | cons b rest ih =>
    obtain ⟨t,starts⟩ := b
    rw [run,run_acc] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · rw [(policy.batch_perm _ [] starts).length_eq,List.append_nil,List.length_append] at room
      exact policy.batch_fits _ _ room
    · exact ih _ later

/-- At peak capacity no request has to compete, regardless of protection rules. -/
theorem durations_full (enough : required bus bookings ≤ policy.limit) :
    policy.durations bus bookings =
      (requests bus bookings).map fun v => (v,v.slot.stop - v.slot.start) := by
  apply traceDurations_full
  intro f mem
  exact policy.run_fits _ _ f mem (Nat.le_trans
    ((policy.follows_frames bus bookings).frame_le_required bus bookings mem) enough)

variable (score : Voice T → Voice T → Option Nat)
  (test : List (Voice T × Nat) → Bool)

/-- Test capacities in ascending order using the same start batches.
The check sees durations in booking order, including rejected requests. -/
def leastForDurations : Option Nat :=
  let schedule := prepare bus bookings
  (List.range (required bus bookings + 1)).find? fun k =>
    test (traceDurations bus bookings ((Stealing.mk k score).frames schedule))

theorem leastForDurations_spec :
    let passes := fun k => test ((Stealing.mk k score).durations bus bookings)
    match leastForDurations bus bookings score test with
    | none => ∀ k, ¬ passes k
    | some n => passes n ∧ ∀ k, passes k → n ≤ k := by
  intro passes
  apply leastThroughPeak (required bus bookings) passes
  intro k le
  unfold passes
  rw [durations_full _ _ _ (Nat.le_refl _),durations_full _ _ _ le]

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

/-- Return the smallest passing limit or the first impossible playback request. -/
def minimumFor (rank : Voice T → Voice T → Option Nat) : Except (Voice T) Nat :=
  match (requests bus bookings).find? (fun v => v.slot.stop - v.slot.start < need v) with
  | some v => .error v
  | none =>
    let passes := fun rows : List (Voice T × Nat) =>
      (rows.filter fun (v,n) => n < need v).isEmpty
    .ok ((leastForDurations bus bookings rank passes).getD (required bus bookings))

theorem minimumFor_spec (rank : Voice T → Voice T → Option Nat) :
    match minimumFor bus bookings need rank with
    | .error v => v ∈ requests bus bookings ∧ v.slot.stop - v.slot.start < need v ∧
        ∀ k, ¬ (Stealing.mk k rank).Meets bus bookings need
    | .ok n => (Stealing.mk n rank).Meets bus bookings need ∧
        ∀ k, (Stealing.mk k rank).Meets bus bookings need → n ≤ k := by
  unfold minimumFor
  cases hit : (requests bus bookings).find? (fun v => v.slot.stop - v.slot.start < need v) with
  | some v =>
    have mem := List.mem_of_find?_eq_some hit
    have long := List.find?_some hit
    simp only [decide_eq_true_eq] at long
    refine ⟨mem,long,fun k ok => ?_⟩
    have heard := ok v mem v.slot.stop (Nat.le_of_lt v.slot.ordered) (by omega)
    have active := ((Stealing.mk k rank).follows_frames bus bookings).snapshot_iff
      bus bookings v mem v.slot.stop
    simp [Window.active] at active
    contradiction
  | none =>
    let passes := fun rows : List (Voice T × Nat) =>
      (rows.filter fun (v,n) => n < need v).isEmpty
    have spec := leastForDurations_spec bus bookings rank passes
    simp only [passes,List.isEmpty_iff] at spec
    simp only [← shortfalls_empty_iff,shortfalls]
    cases h : leastForDurations bus bookings rank passes with
    | some n =>
      rw [show leastForDurations bus bookings rank _ = some n from h] at spec
      exact spec
    | none =>
      rw [show leastForDurations bus bookings rank _ = none from h] at spec
      exfalso
      apply spec (required bus bookings)
      rw [durations_full _ _ _ (Nat.le_refl _),List.filter_eq_nil_iff]
      rintro _ m
      obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
      exact List.find?_eq_none.mp hit v mem

end Stealing
end Gamelib.VoicePool
