namespace Gamelib.Particle

/-- Emit a burst at the start, then accumulate a fixed fraction per tick
for `duration` ticks, including the start tick. Each birth has the same lifetime. -/
structure Emitter (I : Type) where
  id : I
  start : Nat
  lifetime : Nat
  positive : 0 < lifetime := by decide
  burst : Nat := 0
  duration : Nat := 0
  count : Nat := 0
  period : Nat := 1
  valid : 0 < period := by decide
  phase : Nat := 0
  deriving Repr

variable {I : Type}

namespace Emitter
variable (e : Emitter I)

/-- Total births strictly before a tick. Phase is the initial remainder
in units of the denominator, reduced modulo the period. -/
def birthsBefore (tick : Nat) : Nat :=
  if e.start < tick then
    e.burst + (min e.duration (tick-e.start) * e.count + e.phase % e.period) / e.period
  else 0

theorem birthsBefore_mono {a b : Nat} (le : a ≤ b) : e.birthsBefore a ≤ e.birthsBefore b := by
  unfold birthsBefore
  split
  · rw [ite_eq_left (show e.start < b by omega)]
    exact Nat.add_le_add_left (Nat.div_le_div_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right e.count (by omega)) _)) _
  · exact Nat.zero_le _

def births (t : Nat) := e.birthsBefore (t+1) - e.birthsBefore t

/-- Expirations at tick t free capacity before that tick's births. -/
def live (t : Nat) := e.birthsBefore (t+1) - e.birthsBefore (t+1-e.lifetime)

private def liveBefore (t cut : Nat) :=
  e.birthsBefore (min cut (t+1)) - e.birthsBefore (min cut (t+1-e.lifetime))

private theorem liveBefore_mono (t : Nat) {a b : Nat} (le : a ≤ b) :
    e.liveBefore t a ≤ e.liveBefore t b := by
  unfold liveBefore
  by_cases early : a ≤ t+1-e.lifetime
  · rw [Nat.min_eq_left early,Nat.min_eq_left (show a ≤ t+1 by omega)]
    omega
  rw [Nat.min_eq_right (show t+1-e.lifetime ≤ a by omega),
    Nat.min_eq_right (show t+1-e.lifetime ≤ b by omega)]
  exact Nat.sub_le_sub_right (e.birthsBefore_mono (by omega)) _

private theorem liveBefore_step (t a : Nat) :
    e.liveBefore t (a+1) - e.liveBefore t a =
      if a ≤ t ∧ t < a + e.lifetime then e.births a else 0 := by
  unfold liveBefore births
  split
  · have h := e.birthsBefore_mono (show t+1-e.lifetime ≤ a by omega)
    rw [Nat.min_eq_left (show a+1 ≤ t+1 by omega),
      Nat.min_eq_left (show a ≤ t+1 by omega),
      Nat.min_eq_right (show t+1-e.lifetime ≤ a+1 by omega),
      Nat.min_eq_right (show t+1-e.lifetime ≤ a by omega)]
    omega
  · by_cases past : t < a
    · rw [Nat.min_eq_right (show t+1 ≤ a+1 by omega),
        Nat.min_eq_right (show t+1 ≤ a by omega),
        Nat.min_eq_right (show t+1-e.lifetime ≤ a+1 by omega),
        Nat.min_eq_right (show t+1-e.lifetime ≤ a by omega)]
      omega
    · rw [Nat.min_eq_left (show a+1 ≤ t+1 by omega),
        Nat.min_eq_left (show a ≤ t+1 by omega),
        Nat.min_eq_left (show a+1 ≤ t+1-e.lifetime by omega),
        Nat.min_eq_left (show a ≤ t+1-e.lifetime by omega)]
      omega

private theorem capped (t : Nat) :
    e.birthsBefore (min (e.start + max 1 e.duration) t) = e.birthsBefore t := by
  by_cases small : t ≤ e.start + max 1 e.duration
  · rw [Nat.min_eq_right small]
  rw [Nat.min_eq_left (by omega)]
  simp only [birthsBefore,show e.start < t by omega,
    show e.start < e.start + max 1 e.duration by omega,↓reduceIte,
    Nat.min_eq_left (show e.duration ≤ t-e.start by omega),
    Nat.min_eq_left (show e.duration ≤ e.start + max 1 e.duration - e.start by omega)]


/-- Interpret the start tick as a delay from an event. -/
def shift (offset : Nat) := { e with start := offset + e.start }

theorem shift_birthsBefore (offset t : Nat) :
    (e.shift offset).birthsBefore t = e.birthsBefore (t-offset) := by
  simp only [shift, birthsBefore, show t-(offset+e.start) = t-offset-e.start by omega]
  split <;> split <;> first | rfl | omega

theorem shift_live (offset t : Nat) :
    (e.shift offset).live t = if t < offset then 0 else e.live (t-offset) := by
  simp only [live, shift_birthsBefore, show (e.shift offset).lifetime = e.lifetime from rfl]
  split
  · rw [show t+1-offset = 0 by omega, show t+1-e.lifetime-offset = 0 by omega]
    simp
  · rw [show t+1-offset = t-offset+1 by omega,
        show t+1-e.lifetime-offset = t-offset+1-e.lifetime by omega]

/-- Suppress births at and after the cut. Existing particles keep their lifetime. -/
def stopAt (cut : Nat) : Emitter I :=
  { e with burst := if e.start < cut then e.burst else 0
           duration := min e.duration (cut-e.start) }

theorem stopAt_birthsBefore (cut t : Nat) :
    (e.stopAt cut).birthsBefore t = e.birthsBefore (min cut t) := by
  simp only [stopAt, birthsBefore]
  by_cases h : e.start < cut
  · rw [ite_eq_left h, show min (min e.duration (cut-e.start)) (t-e.start) =
        min e.duration (min cut t-e.start) by omega]
    simp only [show e.start < min cut t ↔ e.start < t by omega]
    rfl
  · simp [h, show cut-e.start = 0 by omega, show ¬e.start < min cut t by omega,
      Nat.div_eq_of_lt (Nat.mod_lt e.phase e.valid)]

theorem stopAt_births (cut t : Nat) :
    (e.stopAt cut).births t = if t < cut then e.births t else 0 := by
  simp only [births, stopAt_birthsBefore]
  split
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Nat.sub_self]

theorem stopAt_live (cut t : Nat) :
    (e.stopAt cut).live t = e.birthsBefore (min cut (t+1)) -
      e.birthsBefore (min cut (t+1-e.lifetime)) := by
  rw [live, stopAt_birthsBefore, stopAt_birthsBefore]; rfl

theorem stopAt_live_le (cut t : Nat) : (e.stopAt cut).live t ≤ e.live t := by
  rw [stopAt_live]
  exact Nat.le_trans (e.liveBefore_mono t (show cut ≤ max cut (t+1) by omega)) (by
    unfold liveBefore live
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; exact Nat.le_refl _)

theorem stopAt_live_mono (t : Nat) {a b : Nat} (le : a ≤ b) :
    (e.stopAt a).live t ≤ (e.stopAt b).live t := by
  rw [stopAt_live,stopAt_live]
  exact e.liveBefore_mono t le

/-- Extending the cutoff by one tick adds exactly the births from that tick
that are still alive at the observation time. -/
theorem stopAt_live_step (t cut : Nat) :
    (e.stopAt (cut+1)).live t - (e.stopAt cut).live t =
      if cut ≤ t ∧ t < cut + e.lifetime then e.births cut else 0 := by
  rw [stopAt_live,stopAt_live]
  exact e.liveBefore_step t cut

theorem stopAt_full : e.stopAt (e.start + max 1 e.duration) = e := by
  simp [stopAt,show e.start < e.start + max 1 e.duration by omega,Nat.min_eq_left (Nat.le_max_right 1 e.duration)]

theorem stopAt_stopAt (a b : Nat) :
    (e.stopAt a).stopAt b = e.stopAt (min a b) := by
  simp only [stopAt]
  congr 1
  · by_cases ha : e.start < a <;> by_cases hb : e.start < b <;> simp [ha,hb,Nat.lt_min]
  · omega

end Emitter

/-- Number of births over the entire emitter, including the initial burst. -/
def Emitter.total (e : Emitter I) := e.birthsBefore (e.start + max 1 e.duration)

theorem Emitter.birthsBefore_le_total (e : Emitter I) (t : Nat) : e.birthsBefore t ≤ e.total := by
  rw [← e.capped t]
  exact e.birthsBefore_mono (Nat.min_le_left _ _)

/-- Exclusive bound on birth ticks. Ignore a long stream if it adds no later births. -/
def Emitter.birthStop (e : Emitter I) :=
  if e.birthsBefore (e.start+1) = e.total then e.start+1 else e.start + max 1 e.duration

theorem Emitter.birthsBefore_eq_total (e : Emitter I) {t : Nat}
    (done : e.birthStop ≤ t) : e.birthsBefore t = e.total := by
  have last : e.birthsBefore e.birthStop = e.total := by
    unfold birthStop
    split
    · assumption
    · rfl
  have low := e.birthsBefore_mono done
  have high := e.birthsBefore_le_total t
  omega

theorem Emitter.live_expired (e : Emitter I) (t : Nat)
    (done : e.birthStop ≤ t+1-e.lifetime) : e.live t = 0 := by
  rw [live, e.birthsBefore_eq_total done, e.birthsBefore_eq_total (by omega), Nat.sub_self]

theorem Emitter.stopAt_live_zero (e : Emitter I) (cut t : Nat)
    (inactive : min cut (t+1) ≤ e.start ∨ cut ≤ t+1-e.lifetime) :
    (e.stopAt cut).live t = 0 := by
  rw [stopAt_live]
  rcases inactive with early | late
  · simp [birthsBefore, show ¬e.start < min cut (t+1) by omega,
      show ¬e.start < min cut (t+1-e.lifetime) by omega]
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left late, Nat.sub_self]

end Gamelib.Particle
