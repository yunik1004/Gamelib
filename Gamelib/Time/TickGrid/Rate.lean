import Gamelib.Time.TickGrid

/-! Choose an integer tick rate for a finite set of absolute timestamps. -/

namespace Gamelib.TickGrid

variable (origin : Rat)

private def collect (limit : Option Nat) (rate : Nat) : List Rat → Option Nat
  | [] => if limit.all (rate ≤ ·) then some rate else none
  | t :: ts =>
    if limit.all (rate ≤ ·) && origin ≤ t then collect limit (rate.lcm (t - origin).den) ts else none

/-- Least positive integer rate that represents all supplied times relative
to `origin`. Return one for no times and reject any time before the origin.
Input order and duplicates do not affect the rate. -/
def minimumRate? (timestamps : List Rat) : Option Nat :=
  collect origin none 1 timestamps

variable (timestamps : List Rat)

private theorem collect_spec (acc : Nat) (pos : 0 < acc) :
    match collect origin none acc timestamps with
    | none => ∃ t ∈ timestamps, t < origin
    | some n => 0 < n ∧ (∀ t ∈ timestamps, origin ≤ t) ∧
        ∀ r, n ∣ r ↔ acc ∣ r ∧ ∀ t ∈ timestamps, (t - origin).den ∣ r := by
  induction timestamps generalizing acc with
  | nil => simp [collect,pos]
  | cons t ts ih =>
    simp only [collect,Option.all_none,Bool.true_and,decide_eq_true_eq]
    by_cases ht : origin ≤ t
    · rw [ite_eq_left ht]
      specialize ih _ (Nat.lcm_pos pos (t - origin).den_pos)
      cases h : collect origin none (acc.lcm (t - origin).den) ts <;>
        simp [h,ht,Nat.lcm_dvd_iff,and_assoc] at ih ⊢
      · exact Or.inr ih
      · exact ih
    · rw [ite_eq_right ht]
      exact ⟨t,by simp,by grind⟩

/-- A positive integer rate exists exactly when no timestamp precedes tick zero. -/
theorem minimumRate?_isSome_iff :
    (minimumRate? origin timestamps).isSome ↔ ∀ t ∈ timestamps, origin ≤ t := by
  have spec := collect_spec origin timestamps 1 (by decide)
  unfold minimumRate?
  cases h : collect origin none 1 timestamps <;> simp [h] at spec ⊢ <;> grind

/-- Stop as soon as the running rate exceeds the inclusive limit.
A zero limit rejects even an empty input. -/
def minimumRateWithin? (limit : Nat) : Option Nat :=
  collect origin (some limit) 1 timestamps

private theorem collect_limit (limit acc : Nat) (pos : 0 < acc) :
    collect origin (some limit) acc timestamps =
      (collect origin none acc timestamps).filter (· ≤ limit) := by
  induction timestamps generalizing acc with
  | nil => simp [collect,Option.filter_some]
  | cons t ts ih =>
    by_cases fits : acc ≤ limit
    · by_cases ht : origin ≤ t
      · simp [collect,fits,ht,ih _ (Nat.lcm_pos pos (t - origin).den_pos)]
      · simp [collect,fits,ht]
    · have skip : collect origin (some limit) acc (t :: ts) = none := by
        simp [collect,fits]
      rw [skip]
      have spec := collect_spec origin (t :: ts) acc pos
      cases h : collect origin none acc (t :: ts) with
      | none => rfl
      | some n =>
        rw [h] at spec
        have le := Nat.le_of_dvd spec.1 (((spec.2.2 n).mp (Nat.dvd_refl n)).1)
        simp [Option.filter_some,show ¬ n ≤ limit by omega]

/-- Early rejection gives the same answer as checking the full minimum. -/
theorem minimumRateWithin?_eq_filter (limit : Nat) :
    minimumRateWithin? origin timestamps limit =
      (minimumRate? origin timestamps).filter (· ≤ limit) :=
  collect_limit origin timestamps limit 1 (by decide)

variable {origin timestamps} {n : Nat}

private theorem minimum_spec (ok : minimumRate? origin timestamps = some n) :
    0 < n ∧ (∀ t ∈ timestamps, origin ≤ t) ∧
    ∀ r, n ∣ r ↔ ∀ t ∈ timestamps, (t - origin).den ∣ r := by
  have spec := collect_spec origin timestamps 1 (by decide)
  unfold minimumRate? at ok
  simpa [ok] using spec

theorem minimumRate?_pos (ok : minimumRate? origin timestamps = some n) : 0 < n :=
  (minimum_spec ok).1

/-- The compatible positive integer rates are exactly the multiples of the minimum. -/
theorem minimumRate?_dvd_iff (ok : minimumRate? origin timestamps = some n)
    (rate : Nat) (positive : 0 < rate) :
    n ∣ rate ↔ ∀ t ∈ timestamps, ((ofNat origin rate positive).tick? t).isSome := by
  obtain ⟨_,after,dvd⟩ := minimum_spec ok
  rw [dvd]
  simp only [tick?_ofNat_iff]
  exact ⟨fun h t ht => ⟨after t ht,h t ht⟩,fun h t ht => (h t ht).2⟩

/-- No smaller positive integer rate can represent every input timestamp. -/
theorem minimumRate?_le (ok : minimumRate? origin timestamps = some n)
    (rate : Nat) (positive : 0 < rate)
    (fits : ∀ t ∈ timestamps, ((ofNat origin rate positive).tick? t).isSome) : n ≤ rate :=
  Nat.le_of_dvd positive ((minimumRate?_dvd_iff ok rate positive).mpr fits)

/-- Construct the grid at the least positive integer rate. Include the end
time among the timestamps if a frame must end on a tick. -/
def fit? (origin : Rat) (timestamps : List Rat) : Option TickGrid :=
  (minimumRate? origin timestamps).attach.map fun n =>
    ofNat origin n.val (minimumRate?_pos n.property)

theorem fit?_of_minimumRate? (ok : minimumRate? origin timestamps = some n) :
    fit? origin timestamps = some (ofNat origin n (minimumRate?_pos ok)) :=
  Option.map_eq_some_iff.mpr ⟨⟨n,ok⟩,by simp [Option.attach,ok],rfl⟩

/-- Only membership matters. Reordering or repeating times preserves the result. -/
theorem minimumRate?_congr {other : List Rat} (same : ∀ t, t ∈ timestamps ↔ t ∈ other) :
    minimumRate? origin timestamps = minimumRate? origin other := by
  have valid : (minimumRate? origin timestamps).isSome ↔ (minimumRate? origin other).isSome := by
    simp only [minimumRate?_isSome_iff,same]
  cases a : minimumRate? origin timestamps <;> cases b : minimumRate? origin other <;>
    simp [a,b] at valid ⊢
  apply Nat.dvd_antisymm
  · rw [(minimum_spec a).2.2]
    simp only [same,← (minimum_spec b).2.2]
    exact Nat.dvd_refl _
  · rw [(minimum_spec b).2.2]
    simp only [← same,← (minimum_spec a).2.2]
    exact Nat.dvd_refl _

variable {g : TickGrid}

/-- A fitted clock converts every supplied time without rounding. -/
theorem tick?_of_fit? (ok : fit? origin timestamps = some g) {t : Rat}
    (mem : t ∈ timestamps) : (g.tick? t).isSome := by
  obtain ⟨⟨n,found⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact (minimumRate?_dvd_iff found n (minimumRate?_pos found)).mp (Nat.dvd_refl _) t mem

/-- After fitting the stop and every event, only order and the upper bound
remain to check. Simultaneous events at the stop are valid. -/
theorem frame?_of_fit?_iff {E : Type} (stop : Rat) (events : Timeline Rat E)
    (ok : fit? origin (stop :: events.map Timed.atTime) = some g) :
    (g.frame? stop events).isSome ↔
      events.Pairwise (fun x y => x.atTime ≤ y.atTime) ∧ ∀ e ∈ events, e.atTime ≤ stop := by
  rw [frame?_isSome_iff,and_iff_right (tick?_of_fit? ok (by simp)),and_iff_right]
  exact fun e mem => tick?_of_fit? ok (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))

end Gamelib.TickGrid
