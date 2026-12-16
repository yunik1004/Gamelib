import Gamelib.Presentation.ParticlePlayback

namespace Gamelib.Particle.Emitter

variable {I : Type} (e : Emitter I) (c : Cycle)

private def rounds (span period : Nat) := (span+period-1)/period

private theorem covered (span period : Nat) (pos : 0 < period) :
    span ≤ rounds span period * period := by
  have lt := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((span+period-1)/period))
  rw [Nat.succ_mul] at lt
  unfold rounds
  omega

/-- Bound the live count by the larger of the initial buildup and a full
lifetime of streaming with the most favorable fractional remainder. -/
def liveBound :=
  min e.total (max (e.birthsBefore (e.start+e.lifetime))
    (rounds (e.lifetime*e.count) e.period))

private theorem ratio_bound (a b d m : Nat) (pos : 0 < m) (le : a ≤ b+d) :
    a/m - b/m ≤ rounds d m := by
  have bound := Nat.div_le_div_right (c := m) (Nat.le_trans le
    (Nat.add_le_add_left (covered d m pos) b))
  rw [Nat.add_mul_div_right _ _ pos] at bound
  omega

theorem live_le_bound (t : Nat) : e.live t ≤ e.liveBound := by
  unfold live liveBound
  apply Nat.le_min.mpr
  refine ⟨Nat.le_trans (Nat.sub_le _ _) (e.birthsBefore_le_total _), ?_⟩
  by_cases early : t+1 ≤ e.start+e.lifetime
  · exact Nat.le_trans (Nat.sub_le _ _)
      (Nat.le_trans (e.birthsBefore_mono early) (Nat.le_max_left _ _))
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  rw [birthsBefore, birthsBefore, ite_eq_left (by omega), ite_eq_left (by omega),
    Nat.add_sub_add_left]
  apply ratio_bound _ _ _ _ e.valid
  have mul := Nat.mul_le_mul_right e.count
    (show min e.duration (t+1-e.start) ≤ min e.duration (t+1-e.lifetime-e.start) + e.lifetime
      by omega)
  rw [Nat.add_mul] at mul
  omega

private theorem cumulative_bound (u n : Nat) :
    e.cycleBirthsBefore c u ≤ n*e.total + e.cycleBirthsBefore c (u-n*c.period) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [e.cycleBirthsBefore_step c u, Nat.succ_mul, Nat.succ_mul, Nat.add_comm (n*c.period),
      ← Nat.sub_sub]
    have first := e.birthsBefore_le_total (u-c.first)
    rw [shift_birthsBefore]
    have rest := ih (u-c.period)
    omega

private def active (u : Nat) :=
  e.cycleBirthsBefore c u - e.cycleBirthsBefore c (u-e.lifetime)

private theorem active_step (u : Nat) :
    e.active c u = e.active c (u-c.period) +
      ((e.shift c.first).birthsBefore u - (e.shift c.first).birthsBefore (u-e.lifetime)) := by
  unfold active
  rw [e.cycleBirthsBefore_step c u, e.cycleBirthsBefore_step c (u-e.lifetime),
    show u-e.lifetime-c.period = u-c.period-e.lifetime by omega]
  have := (e.shift c.first).birthsBefore_mono (Nat.sub_le u e.lifetime)
  have := e.cycleBirthsBefore_mono c (Nat.sub_le (u-c.period) e.lifetime)
  omega

private theorem initial (u n : Nat) (early : u ≤ c.first+e.start+n*c.period) :
    e.active c u ≤ n*e.liveBound := by
  induction n generalizing u with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at early
    have z : c.before (u-e.start) ≤ 0 := by
      have := c.lt_before 0 (u-e.start)
      simp only [Cycle.due, Nat.zero_mul, Nat.add_zero] at this
      omega
    rw [active, e.cycleBirthsBefore_eq c _ 0 z]
    simp [Series.sum]
  | succ n ih =>
    rw [active_step, Nat.succ_mul]
    apply Nat.add_le_add (ih _ (by rw [Nat.succ_mul] at early; omega))
    cases u with
    | zero => simp
    | succ t =>
      change (e.shift c.first).live t ≤ e.liveBound
      rw [shift_live]
      split
      · exact Nat.zero_le _
      · exact e.live_le_bound _

private def copies :=
  rounds (e.birthStop+e.lifetime-1-e.start) c.period

private theorem copies_bound (u : Nat) : e.active c u ≤ e.copies c * e.liveBound := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases early : u ≤ c.first+e.start+e.copies c*c.period
    · exact e.initial c _ _ early
    have span : e.birthStop+e.lifetime-1-e.start ≤ e.copies c*c.period :=
      covered _ _ c.positive
    have pos := c.positive
    rw [active_step, shift_birthsBefore, shift_birthsBefore,
      e.birthsBefore_eq_total (by omega), e.birthsBefore_eq_total (by omega),
      Nat.sub_self, Nat.add_zero]
    exact ih _ (by omega)

/-- Each active copy contributes at most its own live bound. Independently,
a lifetime spans only so many complete periods of births. -/
def cycleLiveBound :=
  min (e.copies c * e.liveBound) (rounds e.lifetime c.period * e.total)

theorem cycleLive_le_bound (t : Nat) : e.cycleLive c t ≤ e.cycleLiveBound c := by
  rw [cycleLive_uncut, cycleLiveBound]
  apply Nat.le_min.mpr
  refine ⟨e.copies_bound c _, ?_⟩
  have ge := covered e.lifetime c.period c.positive
  have le := e.cycleBirthsBefore_mono c
    (show t+1-rounds e.lifetime c.period*c.period ≤ t+1-e.lifetime by omega)
  have := e.cumulative_bound c (t+1) (rounds e.lifetime c.period)
  omega

def markerLiveBound (w : Window) (k : Nat) :=
  if k < w.start then e.liveBound
  else if k < w.stop then
    e.cycleLiveBound ⟨k,w.stop-w.start,Nat.sub_pos_of_lt w.ordered⟩
  else 0

theorem markerLive_le_bound (w : Window) (k t : Nat) :
    e.markerLive w k t ≤ e.markerLiveBound w k := by
  unfold markerLive markerLiveBound
  split
  · rw [shift_live]
    split
    · exact Nat.zero_le _
    · exact e.live_le_bound _
  split
  · exact e.cycleLive_le_bound _ _
  · exact Nat.le_refl _

end Gamelib.Particle.Emitter
