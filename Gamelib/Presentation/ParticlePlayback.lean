import Gamelib.Core.FloorSum
import Gamelib.Presentation.Markers.Loop
import Gamelib.Presentation.Particles.Emitter
import Gamelib.Presentation.Particles.Playback

namespace Gamelib.Particle
open Series

variable {I E : Type}

private theorem splitThree {x y n : Nat} (xy : x ≤ y) (yn : y ≤ n) (f : Nat → Nat) :
    sum n f = sum x f + sum (y-x) (fun i => f (x+i)) + sum (n-y) (fun i => f (y+i)) := by
  have splitAt (a b : Nat) (le : a ≤ b) :
      sum b f = sum a f + sum (b-a) (fun i => f (a+i)) := by
    simpa only [Nat.add_sub_of_le le] using sum_split a (b-a) f
  rw [splitAt y n yn, splitAt x y xy]

namespace Emitter
variable (e : Emitter I) (c : Cycle)

/-- Cumulative births strictly before a tick for an emitter triggered on each cycle.
Sum partially emitted streams from newest to oldest. -/
def cycleBirthsBefore (tick : Nat) :=
  let full := c.before (tick+1-e.birthStop)
  let started := c.before (tick-e.start)
  let age := tick-c.due (started-1)-e.start
  full*e.total + ((started-full)*e.burst +
    floorSum (started-full) (c.period*e.count) (age*e.count + e.phase%e.period) e.period)

private theorem partial_births (tick x y i : Nat)
    (hx : x = c.before (tick+1-e.birthStop)) (hy : y = c.before (tick-e.start))
    (hi : i < y-x) :
    e.birthsBefore (tick-c.due (x+(y-x-1-i))) =
      e.burst + (c.period*e.count*i +
        ((tick-c.due (y-1)-e.start)*e.count + e.phase%e.period))/e.period := by
  let j := x+(y-x-1-i)
  have late := (c.lt_before (y-1) (tick-e.start)).mp (by omega)
  have openStream : ¬ c.due j < tick+1-e.birthStop := by
    rw [← c.lt_before]
    unfold j
    omega
  have times : c.due j + c.period*i = c.due (y-1) := by
    unfold Cycle.due
    rw [Nat.add_assoc, Nat.mul_comm c.period i, ← Nat.add_mul,
      show j+i=y-1 by unfold j; omega]
  have bound : e.birthStop ≤ e.start + max 1 e.duration := by
    unfold birthStop
    split <;> omega
  change e.birthsBefore (tick-c.due j) = _
  rw [birthsBefore, ite_eq_left (by omega), Nat.min_eq_right (by omega),
    show tick-c.due j-e.start = c.period*i+(tick-c.due (y-1)-e.start) by omega,
    Nat.add_mul, Nat.mul_assoc c.period, Nat.mul_comm i e.count, ← Nat.mul_assoc,
    Nat.add_assoc]

theorem cycleBirthsBefore_eq (tick n : Nat) (enough : c.before (tick-e.start) ≤ n) :
    e.cycleBirthsBefore c tick = sum n (fun i => e.birthsBefore (tick-c.due i)) := by
  let x := c.before (tick+1-e.birthStop)
  let y := c.before (tick-e.start)
  have xy : x ≤ y := by
    have start : e.start < e.birthStop := by unfold birthStop; split <;> omega
    have := c.lt_before y (tick+1-e.birthStop)
    have := c.lt_before y (tick-e.start)
    unfold x y at *
    omega
  rw [splitThree xy enough]
  have full : ∀ i < x, e.birthsBefore (tick-c.due i) = e.total := by
    intro i hi
    have := (c.lt_before i _).mp hi
    apply e.birthsBefore_eq_total
    omega
  have pending : ∀ i < n-y, e.birthsBefore (tick-c.due (y+i)) = 0 := by
    intro i _
    have := c.lt_before (y+i) (tick-e.start)
    unfold y at *
    rw [birthsBefore, ite_eq_right (by omega)]
  rw [sum_congr full, sum_congr pending, sum_const, sum_const, Nat.mul_zero, Nat.add_zero,
    sum_rev (y-x), sum_congr (fun i hi => e.partial_births c tick x y i rfl rfl hi), sum_add, sum_const,
    cycleBirthsBefore, floorSum_eq]

/-- Live particles across all repeats, with an optional exclusive stop for births. -/
def cycleLive (t : Nat) (cut : Nat := t+1) :=
  e.cycleBirthsBefore c (min cut (t+1)) -
    e.cycleBirthsBefore c (min cut (t+1-e.lifetime))

theorem cycleLive_eq (t cut : Nat) :
    e.cycleLive c t cut = sum (c.before (t+1))
      (fun i => ((e.shift (c.due i)).stopAt cut).live t) := by
  have enough (u : Nat) (bound : u ≤ t+1) : c.before (u-e.start) ≤ c.before (t+1) := by
    have := c.lt_before (c.before (t+1)) (u-e.start)
    have := c.lt_before (c.before (t+1)) (t+1)
    omega
  rw [cycleLive, e.cycleBirthsBefore_eq c _ _ (enough (min cut (t+1)) (by omega)),
    e.cycleBirthsBefore_eq c _ _ (enough (min cut (t+1-e.lifetime)) (by omega)),
    ← sum_sub (fun i _ => e.birthsBefore_mono (by omega))]
  apply sum_congr
  intro i _
  rw [stopAt_live, shift_birthsBefore, shift_birthsBefore]
  rfl

theorem cycleBirthsBefore_step (u : Nat) :
    e.cycleBirthsBefore c u =
      (e.shift c.first).birthsBefore u + e.cycleBirthsBefore c (u-c.period) := by
  let n := c.before (u-e.start)
  have le : c.before (u-c.period-e.start) ≤ n := by
    have := c.lt_before n (u-c.period-e.start)
    have := c.lt_before n (u-e.start)
    unfold n at *
    omega
  rw [e.cycleBirthsBefore_eq c u (n+1) (Nat.le_succ _), e.cycleBirthsBefore_eq c _ n le,
    show n+1 = 1+n by omega, sum_split, shift_birthsBefore]
  congr 1
  · simp [Series.sum, Cycle.due]
  · apply sum_congr
    intro i _
    rw [show c.due (1+i) = c.period+c.due i by simp [Cycle.due, Nat.add_mul]; omega,
      Nat.sub_add_eq]

theorem cycleLive_uncut (t : Nat) :
    e.cycleLive c t = e.cycleBirthsBefore c (t+1) - e.cycleBirthsBefore c (t+1-e.lifetime) := by
  simp [cycleLive, Nat.min_eq_right (show t+1-e.lifetime ≤ t+1 by omega)]

theorem cycleBirthsBefore_mono {a b : Nat} (le : a ≤ b) :
    e.cycleBirthsBefore c a ≤ e.cycleBirthsBefore c b := by
  let n := max (c.before (a-e.start)) (c.before (b-e.start))
  rw [e.cycleBirthsBefore_eq c _ n (Nat.le_max_left _ _),
    e.cycleBirthsBefore_eq c _ n (Nat.le_max_right _ _)]
  generalize n = k
  induction k with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [sum_succ, sum_succ]
    exact Nat.add_le_add ih (e.birthsBefore_mono (by omega))

/-- One period later, all repeats except the first reproduce the previous sample. -/
theorem cycleLive_step (t : Nat) :
    e.cycleLive c (t+c.period) = e.cycleLive c t + (e.shift c.first).live (t+c.period) := by
  have mono := e.cycleBirthsBefore_mono c (Nat.sub_le (t+1) e.lifetime)
  have first := (e.shift c.first).birthsBefore_mono
    (Nat.sub_le (t+c.period+1) e.lifetime)
  rw [cycleLive_uncut, cycleLive_uncut, e.cycleBirthsBefore_step c (t+c.period+1),
    e.cycleBirthsBefore_step c (t+c.period+1-e.lifetime), live,
    show (e.shift c.first).lifetime = e.lifetime from rfl,
    show t+c.period+1-c.period = t+1 by omega,
    show t+c.period+1-e.lifetime-c.period = t+1-e.lifetime by omega]
  omega

end Emitter

variable (w : Window)

private def contribution (cost : I → Nat) (cut t k : Nat) (e : Emitter I) :=
  cost e.id * ((e.shift k).stopAt cut).live t

private def sampleOne (m : Timed Nat E) (cost : I → Nat) (cut t : Nat) (e : Emitter I) :=
  if m.atTime < w.start then
    if m.atTime ≤ t then contribution cost cut t m.atTime e else 0
  else if m.atTime < w.stop then
    let c : Cycle := ⟨m.atTime,w.stop-w.start,Nat.sub_pos_of_lt w.ordered⟩
    cost e.id * e.cycleLive c t cut
  else 0

private theorem sampleOne_eq (m : Timed Nat E) (cost : I → Nat) (cut t : Nat) (e : Emitter I) :
    sampleOne w m cost cut t e =
      ((w.loopEvents [m] 0 (t+1)).map fun x => contribution cost cut t x.atTime e).sum := by
  rw [w.loopEvents_single_sum m t (fun k => contribution cost cut t k e)]
  unfold sampleOne
  split
  · rfl
  split
  · dsimp only
    rw [Emitter.cycleLive_eq, ← sum_mul]
    rfl
  · rfl

/-- Sample a looping clip by summing each periodic stream arithmetically.
The optional cut stops births, including delayed starts. -/
def loopLoadAt (markers : Timeline Nat E) (templates : E → List (Emitter I))
    (cost : I → Nat) (t : Nat) (cut : Nat := t+1) :=
  (markers.map fun m => ((templates m.event).map (sampleOne w m cost cut t)).sum).sum

private theorem sum_swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons] at *
      omega

variable (markers : Timeline Nat E) (templates : E → List (Emitter I)) (cost : I → Nat)

/-- The bounded sample agrees with replay from zero, including the tail after cancellation. -/
theorem loopLoadAt_eq (t cut : Nat) :
    loopLoadAt w markers templates cost t cut =
      loadAt (stopAt (trigger templates (w.loopEvents markers 0 (t+1))) cut) cost t := by
  rw [loadAt_stopAt_eq]
  let f := fun (k : Nat) (v : E) =>
    ((templates v).map fun e => contribution cost cut t k e).sum
  have expand (xs : Timeline Nat E) :
      ((trigger templates xs).map fun e => cost e.id * (e.stopAt cut).live t).sum =
        (xs.map fun x => f x.atTime x.event).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [trigger, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons] at *
      rw [ih, List.map_map]
      rfl
  rw [expand, w.loopEvents_sum markers 0 (t+1) f]
  unfold loopLoadAt
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  rw [funext (sampleOne_eq w m cost cut t)]
  exact sum_swap (templates m.event) (w.loopEvents [m] 0 (t+1))
    (fun e x => contribution cost cut t x.atTime e)

theorem loopLoadAt_uncut (t : Nat) :
    loopLoadAt w markers templates cost t =
      loadAt (trigger templates (w.loopEvents markers 0 (t+1))) cost t := by
  rw [loopLoadAt_eq]
  exact (loadAt_stopAt _ cost _ t).2 (Nat.lt_succ_self _)

/-- Contribution of one local marker before weighting by particle cost. -/
def Emitter.markerLive (e : Emitter I) (k t : Nat) :=
  if k < w.start then (e.shift k).live t
  else if k < w.stop then e.cycleLive ⟨k,w.stop-w.start,Nat.sub_pos_of_lt w.ordered⟩ t
  else 0

/-- Cumulative births before an elapsed tick, counting the intro only once. -/
def Emitter.markerBirthsBefore (e : Emitter I) (k t : Nat) :=
  if k < w.start then (e.shift k).birthsBefore t
  else if k < w.stop then
    e.cycleBirthsBefore ⟨k,w.stop-w.start,Nat.sub_pos_of_lt w.ordered⟩ t
  else 0

theorem Emitter.markerBirthsBefore_mono (e : Emitter I) (k : Nat) {a b : Nat} (le : a ≤ b) :
    e.markerBirthsBefore w k a ≤ e.markerBirthsBefore w k b := by
  unfold markerBirthsBefore
  split
  · exact Emitter.birthsBefore_mono _ le
  split
  · exact e.cycleBirthsBefore_mono _ le
  · exact Nat.le_refl _

theorem Emitter.markerLive_eq (e : Emitter I) (k t : Nat) :
    e.markerLive w k t =
      e.markerBirthsBefore w k (t+1) - e.markerBirthsBefore w k (t+1-e.lifetime) := by
  unfold markerLive markerBirthsBefore
  split
  · rfl
  split
  · exact e.cycleLive_uncut _ t
  · rfl

/-- Pair each marker time with its emitters, preserving duplicate cues. -/
def sources :=
  markers.flatMap fun m => (templates m.event).map fun e => (m.atTime,e)

theorem loopLoadAt_cut_sources (t cut : Nat) :
    loopLoadAt w markers templates cost t cut =
      ((sources markers templates).map fun p => cost p.2.id *
        (p.2.markerBirthsBefore w p.1 (min cut (t+1)) -
          p.2.markerBirthsBefore w p.1 (min cut (t+1-p.2.lifetime)))).sum := by
  have one (m : Timed Nat E) (e : Emitter I) :
      sampleOne w m cost cut t e = cost e.id *
        (e.markerBirthsBefore w m.atTime (min cut (t+1)) -
          e.markerBirthsBefore w m.atTime (min cut (t+1-e.lifetime))) := by
    unfold sampleOne Emitter.markerBirthsBefore
    split
    · split
      · unfold contribution
        rw [Emitter.stopAt_live]
        rfl
      · have zero (a : Nat) (early : a ≤ t+1) : (e.shift m.atTime).birthsBefore a = 0 := by
          rw [Emitter.birthsBefore, ite_eq_right (by simp only [Emitter.shift]; omega)]
        rw [zero _ (by omega), zero _ (by omega), Nat.sub_zero, Nat.mul_zero]
    · split
      · rfl
      · simp
  induction markers with
  | nil => rfl
  | cons m ms ih =>
    simp only [loopLoadAt, sources, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at *
    rw [ih, List.map_map, funext (one m)]
    rfl

theorem loopLoadAt_sources (t : Nat) :
    loopLoadAt w markers templates cost t =
      ((sources markers templates).map fun p => cost p.2.id * p.2.markerLive w p.1 t).sum := by
  simp only [loopLoadAt_cut_sources, Nat.min_self, Nat.min_eq_right (Nat.sub_le _ _),
    Emitter.markerLive_eq]

theorem loopLoadAt_before_cut {t cut : Nat} (early : t < cut) :
    loopLoadAt w markers templates cost t cut = loopLoadAt w markers templates cost t := by
  rw [loopLoadAt_eq, loopLoadAt_uncut]
  exact (loadAt_stopAt _ _ _ _).2 early

/-- After the final allowed birth tick, only expirations can change the load. -/
theorem loopLoadAt_tail {a b cut : Nat} (stopped : cut ≤ a+1) (le : a ≤ b) :
    loopLoadAt w markers templates cost b cut ≤ loopLoadAt w markers templates cost a cut := by
  rw [loopLoadAt_cut_sources, loopLoadAt_cut_sources]
  generalize sources markers templates = ps
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_left
    have := p.2.markerBirthsBefore_mono w p.1
      (show min cut (a+1-p.2.lifetime) ≤ min cut (b+1-p.2.lifetime) by omega)
    rw [Nat.min_eq_left (show cut ≤ b+1 by omega), Nat.min_eq_left stopped]
    omega

end Gamelib.Particle
