import Gamelib.Time.Coverage
import Gamelib.Time.Fade.Thresholds
import Gamelib.Time.Voices.Measurement

/-! Reduce a bus level during playback and check when the mix recovers.
Measure attenuation in decibels and time in playback ticks. Each window
includes its start and excludes its stop. -/

namespace Gamelib

/-- Positive attenuation in decibels. Attack and release use the playback clock. -/
structure Duck where
  depth : Rat
  positive : 0 < depth := by decide +kernel
  attack : Nat := 0
  release : Nat := 0
  deriving Repr, DecidableEq

namespace Duck

/-- The trigger spans the ticks actually played. Release follows its exclusive end. -/
structure Request (Source : Type) where
  source : Source
  trigger : Window
  rule : Duck
  deriving Repr

variable {S : Type}

/-- The trigger plus its release tail. A zero release ends the request at
`trigger.stop`. -/
def Request.span (r : Request S) : Window :=
  ⟨r.trigger.start,r.trigger.stop+r.rule.release,by have := r.trigger.ordered; omega⟩

/-- Shorten attack so the last audible tick always reaches the requested depth. -/
def Request.ramp (r : Request S) : Fade :=
  ⟨min r.rule.attack (r.trigger.stop-r.trigger.start-1),r.rule.release⟩

/-- Reduction in dB at this tick, zero outside the request span. -/
def Request.attenuation (r : Request S) (tick : Nat) : Rat :=
  r.ramp.gain r.span tick * r.rule.depth

theorem Request.bounds (r : Request S) (tick : Nat) :
    0 ≤ r.attenuation tick ∧ r.attenuation tick ≤ r.rule.depth := by
  have pos := Rat.le_of_lt r.rule.positive
  obtain ⟨lo,hi⟩ := r.ramp.gain_bounds r.span tick
  exact ⟨Rat.mul_nonneg lo pos,by
    simpa [attenuation,Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hi pos⟩

/-- Preserve attack speed when playback stops early. Release starts from the last
audible level. A silent ramp produces no request. -/
def Request.fixedAttack (r : Request S) : Option (Request S) :=
  let last := r.trigger.stop-r.trigger.start-1
  let peak := Fade.progress r.rule.attack last * r.rule.depth
  if h : 0 < peak then
    some {r with rule := {r.rule with depth := peak, positive := h, attack := min r.rule.attack last}}
  else none

theorem Request.fixedAttack_stable {r q : Request S} (h : r.fixedAttack = some q) :
    q.fixedAttack = some q := by
  unfold fixedAttack at h
  dsimp only at h
  split at h
  · rename_i pos
    cases h
    unfold Fade.progress at pos
    simp [fixedAttack,Fade.progress,Nat.min_le_right,Rat.one_mul,
      Nat.min_eq_left (Nat.min_le_right _ _),pos]
  · contradiction

/-- During playback the level depends only on elapsed time and the original rule. -/
theorem Request.fixedAttack_active (r : Request S) (tick : Nat) (on : r.trigger.active tick) :
    (r.fixedAttack.map (·.attenuation tick)).getD 0 =
      Fade.progress r.rule.attack (tick-r.trigger.start) * r.rule.depth := by
  simp [Window.active] at on
  let last := r.trigger.stop-r.trigger.start-1
  have scale := Fade.progress_scale r.rule.attack last (tick-r.trigger.start) (by unfold last; omega)
  rw [← scale,Rat.mul_assoc]
  unfold fixedAttack
  dsimp only
  split
  · simp only [Option.map_some,Option.getD_some,attenuation]
    rw [Fade.gain_rising]
    · simp only [span,ramp,last]
      rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
    · simp [Window.active,span,on.1,show tick < r.trigger.stop+r.rule.release by omega]
    · simp [span,ramp]; omega
  · rename_i h
    have lo := Rat.mul_nonneg (Fade.progress_bounds r.rule.attack last).1
      (Rat.le_of_lt r.rule.positive)
    have zero := Rat.le_antisymm (Rat.not_lt.mp h) lo
    simp [last,zero,Rat.mul_zero]

/-- Maximum reduction in dB at this tick, zero when no request is active. -/
def attenuation (rs : List (Request S)) (tick : Nat) :=
  rs.foldr (fun r current => max (r.attenuation tick) current) (0 : Rat)

theorem attenuation_nonneg (rs : List (Request S)) (tick : Nat) :
    0 ≤ attenuation rs tick := by
  induction rs with
  | nil => exact Rat.le_refl
  | cons r rs ih =>
    change 0 ≤ max (r.attenuation tick) (attenuation rs tick)
    grind

theorem attenuation_le (rs : List (Request S)) (tick : Nat) {cap : Rat}
    (nonneg : 0 ≤ cap) (bounded : ∀ r ∈ rs, r.rule.depth ≤ cap) :
    attenuation rs tick ≤ cap := by
  induction rs with
  | nil => exact nonneg
  | cons r rs ih =>
    simp only [List.forall_mem_cons] at bounded
    have head := Rat.le_trans (r.bounds tick).2 bounded.1
    have tail := ih bounded.2
    change max (r.attenuation tick) (attenuation rs tick) ≤ cap
    grind

theorem attenuation_iff (rs : List (Request S)) (tick : Nat) {level : Rat}
    (pos : 0 < level) :
    level ≤ attenuation rs tick ↔ ∃ r ∈ rs, level ≤ r.attenuation tick := by
  induction rs with
  | nil => simp [attenuation,Rat.not_le.mpr pos]
  | cons r rs ih =>
    change level ≤ max (r.attenuation tick) (attenuation rs tick) ↔ _
    simp only [List.mem_cons]
    grind

/-- Window within the request span at or above `level` dB. A level above
the depth returns `none`. A nonpositive level covers the whole span. -/
def Request.interval (r : Request S) (level : Rat) : Option Window :=
  let ratio := level / r.rule.depth
  let start := r.span.start + r.ramp.riseTicks r.span ratio
  let n := r.ramp.gainTicks r.span ratio (r.span.stop-r.span.start)
  if h : 0 < n then some ⟨start,start+n,by omega⟩ else none

theorem Request.interval_iff (r : Request S) {level : Rat} (pos : 0 < level) (tick : Nat) :
    (∃ w, r.interval level = some w ∧ w.active tick) ↔ level ≤ r.attenuation tick := by
  have eq : level ≤ r.attenuation tick ↔ level / r.rule.depth ≤ r.ramp.gain r.span tick := by
    rw [attenuation,← Rat.not_lt,← Rat.not_lt (a := r.ramp.gain r.span tick),
      Rat.lt_div_iff r.rule.positive]
  have within : level ≤ r.attenuation tick → r.span.active tick := by
    intro le
    apply Classical.byContradiction
    intro bad
    rw [attenuation,Fade.gain_inactive _ bad,Rat.zero_mul] at le
    exact Rat.not_le.mpr pos le
  have spec := r.ramp.gainTicks_iff r.span (level/r.rule.depth) (r.span.stop-r.span.start) tick
  rw [eq] at within ⊢
  unfold interval
  dsimp only at spec ⊢
  have full : (r.span.active tick ∧ tick < r.span.start+(r.span.stop-r.span.start) ∧
      level / r.rule.depth ≤ r.ramp.gain r.span tick) ↔ level / r.rule.depth ≤ r.ramp.gain r.span tick := by
    refine ⟨fun h => h.2.2,fun h => ⟨within h,?_,h⟩⟩
    have a := within h
    simp [Window.active] at a
    omega
  rw [← full,← spec]
  split <;> simp [Window.active] <;> omega

theorem Request.last_tick (r : Request S) :
    r.attenuation (r.trigger.stop-1) = r.rule.depth := by
  have := r.trigger.ordered
  unfold attenuation
  rw [Fade.gain_full,Rat.one_mul]
  · simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
    simp [span]; omega
  · simp [span,ramp]; omega
  · simp [span,ramp]

/-- First tick in `w` below `level` dB. Returns `none` if the minimum holds
throughout the window, including for any nonpositive minimum. -/
def firstGap (rs : List (Request S)) (w : Window) (level : Rat) : Option Nat :=
  if 0 < level then
    let t := Window.coveredUntil (rs.filterMap (·.interval level)) w.start
    if t < w.stop then some t else none
  else none

theorem firstGap_spec (rs : List (Request S)) (w : Window) (level : Rat) :
    match firstGap rs w level with
    | none => ∀ t, w.active t → level ≤ attenuation rs t
    | some t => w.active t ∧ attenuation rs t < level ∧
        ∀ u, w.active u → u < t → level ≤ attenuation rs u := by
  unfold firstGap
  by_cases hpos : 0 < level
  · rw [ite_eq_left hpos]
    let spans := rs.filterMap (·.interval level)
    have covered (t) : (∃ a ∈ spans, a.active t) ↔ level ≤ attenuation rs t := by
      rw [attenuation_iff rs t hpos]
      simp only [spans,List.mem_filterMap,← Request.interval_iff _ hpos]
      grind
    obtain ⟨lo,all,miss⟩ := Window.coveredUntil_spec spans w.start
    dsimp only
    by_cases within : Window.coveredUntil spans w.start < w.stop
    · rw [ite_eq_left within]
      refine ⟨by simp [Window.active]; exact ⟨lo,within⟩,Rat.not_le.mp ?_,fun u hu lt => ?_⟩
      · intro h
        obtain ⟨a,m,on⟩ := (covered _).mpr h
        exact miss a m on
      · exact (covered u).mp (all u (by simp [Window.active] at hu; exact hu.1) lt)
    · rw [ite_eq_right within]
      intro t on
      simp [Window.active] at on
      exact (covered t).mp (all t on.1 (Nat.lt_of_lt_of_le on.2 (Nat.le_of_not_lt within)))
  · rw [ite_eq_right hpos]
    exact fun t _ => Rat.le_trans (Rat.not_lt.mp hpos) (attenuation_nonneg rs t)

/-- First tick in the query window at which a request exceeds the cap. -/
private def crossing (w : Window) (cap : Rat) (r : Request S) : Option Nat := do
  let v ← r.ramp.above r.span (cap/r.rule.depth)
  let t := max w.start v.start
  if t < min w.stop v.stop then some t else none

private theorem above_iff (r : Request S) {cap : Rat} (lo : 0 ≤ cap) (u : Nat) : cap < r.attenuation u ↔
      ∃ v, r.ramp.above r.span (cap/r.rule.depth) = some v ∧ v.active u := by
    rw [Fade.above_iff,Rat.div_lt_iff r.rule.positive,Request.attenuation]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    apply Classical.byContradiction
    intro off
    rw [Fade.gain_inactive _ off,Rat.zero_mul] at h
    exact Rat.not_lt.mpr lo h

private theorem over_iff (rs : List (Request S)) {cap : Rat} (lo : 0 ≤ cap) (u : Nat) :
    cap < attenuation rs u ↔ ∃ r ∈ rs, cap < r.attenuation u := by
  induction rs with
  | nil => simp [attenuation,Rat.not_lt.mpr lo]
  | cons r rs ih =>
    change cap < max (r.attenuation u) (attenuation rs u) ↔ _
    simp only [List.mem_cons,Rat.max_def]
    grind

private theorem crossing_iff (w : Window) {cap : Rat} (lo : 0 ≤ cap) (r : Request S) (t : Nat) :
    (∃ u, crossing w cap r = some u ∧ u ≤ t) ↔
      ∃ u, w.active u ∧ cap < r.attenuation u ∧ u ≤ t := by
  have eq := above_iff r lo
  simp only [eq,crossing]
  cases r.ramp.above r.span (cap/r.rule.depth) with
  | none => simp
  | some v =>
    simp [Window.active]
    constructor
    · rintro ⟨u,h,le⟩
      exact ⟨u,by omega⟩
    · rintro ⟨u,h⟩
      exact ⟨max w.start v.start,by omega⟩

/-- First tick in `w` above `cap` dB, or `none` if attenuation stays at or
below the cap. A negative cap fails at the start even without requests. -/
def firstExcess (rs : List (Request S)) (w : Window) (cap : Rat) : Option Nat :=
  if cap < 0 then some w.start else (rs.filterMap (crossing w cap)).min?

theorem firstExcess_spec (rs : List (Request S)) (w : Window) (cap : Rat) :
    match firstExcess rs w cap with
    | none => ∀ t, w.active t → attenuation rs t ≤ cap
    | some t => w.active t ∧ cap < attenuation rs t ∧
        ∀ u, w.active u → u < t → attenuation rs u ≤ cap := by
  unfold firstExcess
  by_cases nonneg : cap < 0
  · rw [ite_eq_left nonneg]
    have on : w.active w.start := by simp [Window.active,w.ordered]
    have := attenuation_nonneg rs w.start
    exact ⟨on,by grind,fun u hu => by simp [Window.active] at hu; omega⟩
  rw [ite_eq_right nonneg]
  let ts := rs.filterMap (crossing w cap)
  have hits (t : Nat) : (∃ u ∈ ts, u ≤ t) ↔
      ∃ u, w.active u ∧ cap < attenuation rs u ∧ u ≤ t := by
    have over := over_iff rs (Rat.not_lt.mp nonneg)
    simp only [ts,List.mem_filterMap,over]
    constructor
    · rintro ⟨u,⟨r,m,h⟩,le⟩
      obtain ⟨v,on,above,lt⟩ := (crossing_iff w (Rat.not_lt.mp nonneg) r t).mp ⟨u,h,le⟩
      exact ⟨v,on,⟨r,m,above⟩,lt⟩
    · rintro ⟨u,on,⟨r,m,h⟩,le⟩
      obtain ⟨v,hv,lt⟩ := (crossing_iff w (Rat.not_lt.mp nonneg) r t).mpr ⟨u,on,h,le⟩
      exact ⟨v,⟨r,m,hv⟩,lt⟩
  cases h : (rs.filterMap (crossing w cap)).min? with
  | none =>
    intro t on
    apply Rat.not_lt.mp
    intro bad
    obtain ⟨u,m,_⟩ := (hits t).mpr ⟨t,on,bad,Nat.le_refl _⟩
    simp [ts,List.min?_eq_none_iff.mp h] at m
  | some t =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp h
    have earlier (u) (on : w.active u) (above : cap < attenuation rs u) : t ≤ u := by
      obtain ⟨v,m,le⟩ := (hits u).mpr ⟨u,on,above,Nat.le_refl _⟩
      exact Nat.le_trans (least v m) le
    obtain ⟨u,on,above,le⟩ := (hits t).mp ⟨t,mem,Nat.le_refl _⟩
    have := Nat.le_antisymm le (earlier u on above)
    subst u
    exact ⟨on,above,fun v hv lt => Rat.not_lt.mp fun bad => Nat.not_le.mpr lt (earlier v hv bad)⟩

/-- First tick in [start, stop) without coverage while attenuation is at most
the cap. A negative cap exempts the entire interval. -/
def firstUncovered (rs : List (Request S)) (cap : Rat) (ws : List Window)
    (start stop : Nat) : Option Nat :=
  if cap < 0 then none else
    let exempt := rs.filterMap fun r => r.ramp.above r.span (cap / r.rule.depth)
    let t := Window.coveredUntil (ws ++ exempt) start
    if t < stop then some t else none

theorem firstUncovered_spec (rs : List (Request S)) (cap : Rat) (ws : List Window)
    (start stop : Nat) :
    match firstUncovered rs cap ws start stop with
    | none => ∀ t, start ≤ t → t < stop → attenuation rs t ≤ cap → ∃ w ∈ ws, w.active t
    | some t => start ≤ t ∧ t < stop ∧ attenuation rs t ≤ cap ∧
        (∀ w ∈ ws, ¬w.active t) ∧
        ∀ u, start ≤ u → u < t → attenuation rs u ≤ cap → ∃ w ∈ ws, w.active u := by
  unfold firstUncovered
  by_cases neg : cap < 0
  · rw [ite_eq_left neg]
    intro t _ _ le
    have := attenuation_nonneg rs t
    grind
  rw [ite_eq_right neg]
  have lo := Rat.not_lt.mp neg
  let exempt := rs.filterMap fun r => r.ramp.above r.span (cap / r.rule.depth)
  have over (t : Nat) : cap < attenuation rs t ↔ ∃ w ∈ exempt, w.active t := by
    simp only [over_iff rs lo,above_iff _ lo,exempt,List.mem_filterMap]
    grind
  obtain ⟨le,cover,miss⟩ := Window.coveredUntil_spec (ws ++ exempt) start
  have covered (t : Nat) (a : start ≤ t) (b : t < Window.coveredUntil (ws ++ exempt) start)
      (ok : attenuation rs t ≤ cap) : ∃ w ∈ ws, w.active t := by
    obtain ⟨w,mem,on⟩ := cover t a b
    rcases List.mem_append.mp mem with yes | no
    · exact ⟨w,yes,on⟩
    · exact (Rat.not_lt.mpr ok ((over t).mpr ⟨w,no,on⟩)).elim
  dsimp only
  by_cases lt : Window.coveredUntil (ws ++ exempt) start < stop
  · rw [ite_eq_left lt]
    refine ⟨le,lt,Rat.not_lt.mp ?_,fun w m => miss w (List.mem_append_left _ m),covered⟩
    intro bad
    obtain ⟨w,m,on⟩ := (over _).mp bad
    exact miss w (List.mem_append_right _ m) on
  · rw [ite_eq_right lt]
    exact fun t a b => covered t a (Nat.lt_of_lt_of_le b (Nat.le_of_not_lt lt))

/-- Pair the first tick above the cap in `w` with its exact attenuation in dB.
Returns `none` if the window has no violation. -/
def firstExcessWithValue (rs : List (Request S)) (w : Window) (cap : Rat) : Option (Nat × Rat) :=
  (firstExcess rs w cap).map fun t => (t, attenuation rs t)

@[simp] theorem firstExcessWithValue_tick (rs : List (Request S)) (w : Window) (cap : Rat) :
    (firstExcessWithValue rs w cap).map Prod.fst = firstExcess rs w cap := by
  unfold firstExcessWithValue
  cases firstExcess rs w cap <;> rfl

theorem firstExcessWithValue_spec (rs : List (Request S)) (w : Window) (cap : Rat) :
    match firstExcessWithValue rs w cap with
    | none => ∀ t, w.active t → attenuation rs t ≤ cap
    | some (t, value) => value = attenuation rs t ∧ w.active t ∧ cap < value ∧
        ∀ u, w.active u → u < t → attenuation rs u ≤ cap := by
  have h := firstExcess_spec rs w cap
  unfold firstExcessWithValue
  cases e : firstExcess rs w cap <;> rw [e] at h
  · exact h
  · exact ⟨rfl, h⟩

end Duck

namespace VoicePool

variable {I T : Type} [DecidableEq I] (pool : VoicePool T) (bus : I)
  (bookings : List (Booking I T)) (rule : Voice T → Option Duck)

/-- Build requests from the playback durations in a supplied trace. Skip zero
durations and voices whose rule returns `none`. This does not validate the trace. -/
def traceDucks (trace : List (Frame T)) : List (Duck.Request (Voice T)) :=
  (traceDurations bus bookings trace).filterMap fun (v,n) =>
    if h : 0 < n then
      (rule v).map fun d => ⟨v,⟨v.slot.start,v.slot.start+n,by omega⟩,d⟩
    else none

theorem Follows.ducks_trigger {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
    {r : Duck.Request (Voice T)} (mem : r ∈ traceDucks bus bookings rule trace) :
    rule r.source = some r.rule ∧ ∀ t,
      r.trigger.active t ↔ r.source ∈ snapshot trace t := by
  obtain ⟨⟨v,n⟩,m,h⟩ := List.mem_filterMap.mp mem
  dsimp only at h
  split at h
  · obtain ⟨d,yes,rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨yes,fun t => ?_⟩
    simp [Window.active,path.duration_iff bus bookings m]
  · contradiction

/-- Run the voice pool on this bus and trigger requests for voices that play
and have a rule. A stolen voice starts releasing at the cut. -/
def ducks := traceDucks bus bookings rule (pool.frames bus bookings)

theorem ducks_trigger {r : Duck.Request (Voice T)} (mem : r ∈ pool.ducks bus bookings rule) :
    rule r.source = some r.rule ∧ ∀ t,
      r.trigger.active t ↔ r.source ∈ pool.playingAt bus bookings t :=
  (pool.follows_frames bus bookings).ducks_trigger bus bookings rule mem

end VoicePool
end Gamelib
