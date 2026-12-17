import Gamelib.Space.Interpolation.Geometry
import Gamelib.Time.Schedule.Window

/-! Find the open overlap interval of two animations on separate clocks. -/

namespace Gamelib.CameraRig.Tween

/-- Progress on the original clock, including extrapolation outside the window. -/
def phase (w : Window) (t : Rat) := (t - w.start) / ((w.stop : Rat) - w.start)

def stamp (w : Window) (u : Rat) := w.start + u * ((w.stop : Rat) - w.start)

private theorem durationPos (w : Window) : 0 < (w.stop : Rat) - w.start := by
  have := Rat.natCast_lt_natCast.mpr w.ordered
  grind

theorem stamp_iff (w : Window) (t a b : Rat) :
    stamp w a < t ∧ t < stamp w b ↔ a < phase w t ∧ phase w t < b := by
  rw [phase,Rat.lt_div_iff (durationPos w),Rat.div_lt_iff (durationPos w)]
  unfold stamp
  grind

theorem phase_range (w : Window) (t : Rat) :
    (w.start : Rat) < t ∧ t < w.stop ↔ 0 < phase w t ∧ phase w t < 1 := by
  have := stamp_iff w t 0 1
  unfold stamp at this
  grind

def sampleAt (m : Tween) (w : Window) (t : Rat) := m.sample (phase w t)

private def rebase (m : Tween) (w s : Window) : Tween :=
  ⟨m.sampleAt w s.start,m.sampleAt w s.stop⟩

private theorem rebase_sample (m : Tween) (w s : Window) (t : Rat) :
    (m.rebase w s).sample (phase s t) = m.sampleAt w t := by
  have cancel : phase s t * ((s.stop : Rat) - s.start) = t - s.start :=
    Rat.div_mul_cancel (by have := durationPos s; grind)
  have aux (a b : Rat) :
      a + phase w s.start * (b-a) + phase s t *
        ((a + phase w s.stop * (b-a)) - (a + phase w s.start * (b-a))) =
        a + phase w t * (b-a) := by
    generalize phase s t = u at *
    simp only [phase,Rat.div_def]
    grind
  simp only [rebase,sampleAt,sample,aux]

/-- Open interval in absolute ticks. -/
structure Crossing where
  enter : Rat
  leave : Rat
  ordered : enter < leave
  deriving Repr, DecidableEq

def Crossing.During (c : Crossing) (t : Rat) := c.enter < t ∧ t < c.leave

def Crossing.witness (c : Crossing) := (c.enter + c.leave)/2

theorem Crossing.during_witness (c : Crossing) : c.During c.witness := by
  have pos : (0 : Rat) < 2 := by decide
  have := c.ordered
  simp only [During,witness,Rat.lt_div_iff pos,Rat.div_lt_iff pos]
  grind

private def absolute (w : Window) (e : Exposure) : Crossing :=
  ⟨stamp w e.enter,stamp w e.leave,by
    have h := Rat.mul_lt_mul_of_pos_right e.ordered (durationPos w)
    unfold stamp
    grind⟩

/-- Compare linear edge motion on independent clocks. Both windows are open. -/
def overlapAt (a : Tween) (w : Window) (b : Tween) (v : Window) : Option Crossing :=
  if h : max w.start v.start < min w.stop v.stop then
    let s := Window.mk _ _ h
    ((a.rebase w s).overlap (b.rebase v s)).map (absolute s)
  else none

theorem overlapAt_iff (a : Tween) (w : Window) (b : Tween) (v : Window) (t : Rat) :
    (∃ c, a.overlapAt w b v = some c ∧ c.During t) ↔
      ((w.start : Rat) < t ∧ t < w.stop) ∧ ((v.start : Rat) < t ∧ t < v.stop) ∧
        (a.sampleAt w t).Overlaps (b.sampleAt v t) := by
  have range : (((max w.start v.start : Nat) : Rat) < t ∧ t < (min w.stop v.stop : Nat)) ↔
      ((w.start : Rat) < t ∧ t < w.stop) ∧ ((v.start : Rat) < t ∧ t < v.stop) := by
    simp only [Nat.max_def,Nat.min_def]
    split <;> split <;> rename_i lo hi <;>
      simp only [← Rat.natCast_le_natCast (a := w.start) (b := v.start),
        ← Rat.natCast_le_natCast (a := w.stop) (b := v.stop)] at lo hi <;> grind
  rw [← and_assoc,← range]
  unfold overlapAt
  split
  · rename_i h
    let s := Window.mk _ _ h
    have hit := overlap_iff (a.rebase w s) (b.rebase v s) (phase s t)
    rw [rebase_sample,rebase_sample,← phase_range] at hit
    refine Iff.trans ?_ hit
    constructor
    · rintro ⟨c,hc,on⟩
      obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hc
      exact ⟨e,he,(stamp_iff s t _ _).mp on⟩
    · rintro ⟨e,he,on⟩
      exact ⟨absolute s e,Option.map_eq_some_iff.mpr ⟨e,he,rfl⟩,(stamp_iff s t _ _).mpr on⟩
  · rename_i h
    simp only [reduceCtorEq,false_and,exists_false,false_iff]
    exact fun z => h (Rat.natCast_lt_natCast.mp (by have := z.1; grind))

theorem overlapAt_none_iff (a : Tween) (w : Window) (b : Tween) (v : Window) :
    a.overlapAt w b v = none ↔
      ∀ t : Rat, w.start < t → t < w.stop → v.start < t → t < v.stop →
        ¬ (a.sampleAt w t).Overlaps (b.sampleAt v t) := by
  constructor
  · intro no t lo hi lo' hi' shared
    obtain ⟨c,h,_⟩ := (overlapAt_iff a w b v t).mpr ⟨⟨lo,hi⟩,⟨lo',hi'⟩,shared⟩
    simp [no] at h
  · intro clear
    cases e : a.overlapAt w b v with
    | none => rfl
    | some c =>
      obtain ⟨⟨lo,hi⟩,⟨lo',hi'⟩,shared⟩ :=
        (overlapAt_iff a w b v _).mp ⟨c,e,c.during_witness⟩
      exact (clear _ lo hi lo' hi' shared).elim

end Gamelib.CameraRig.Tween
