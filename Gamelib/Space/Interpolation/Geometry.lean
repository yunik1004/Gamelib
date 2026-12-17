import Gamelib.Space.ScreenBox

/-! Interpolate screen edges and find positive-area overlaps in normalized time. -/

namespace Gamelib.CameraRig

/-- Open interval of normalized time within a camera transition. -/
structure Exposure where
  enter : Rat
  leave : Rat
  lower : 0 ≤ enter
  ordered : enter < leave
  upper : leave ≤ 1
  deriving Repr, DecidableEq

namespace Exposure

def During (span : Exposure) (t : Rat) := span.enter < t ∧ t < span.leave

def witness (span : Exposure) := (span.enter + span.leave) / 2

theorem during_witness (span : Exposure) : span.During span.witness := by
  have pos : (0 : Rat) < 2 := by decide
  have h := span.ordered
  simp only [During,witness,Rat.lt_div_iff pos,Rat.div_lt_iff pos]
  grind

private def restrict (s : Exposure) (a b : Rat) : Option Exposure :=
  if h : a < b then
    let start := max s.enter (-a / (b-a))
    if ok : start < s.leave then
      some ⟨start,s.leave,by have := s.lower; unfold start; grind,ok,s.upper⟩
    else none
  else if h : b < a then
    let stop := min s.leave (a / (a-b))
    if ok : s.enter < stop then
      some ⟨s.enter,stop,s.lower,ok,by have := s.upper; unfold stop; grind⟩
    else none
  else if 0 < a then some s else none

private theorem restrict_iff (s : Exposure) (a b t : Rat) :
    (∃ r, s.restrict a b = some r ∧ r.During t) ↔
      s.During t ∧ 0 < a + t*(b-a) := by
  unfold restrict
  split
  · have pos : 0 < b-a := by grind
    have eq : -a / (b-a) < t ↔ 0 < a + t*(b-a) := by rw [Rat.div_lt_iff pos]; grind
    dsimp only
    split <;> simp [During] <;> grind
  · split
    · have pos : 0 < a-b := by grind
      have eq : t < a / (a-b) ↔ 0 < a + t*(b-a) := by rw [Rat.lt_div_iff pos]; grind
      dsimp only
      split <;> simp [During] <;> grind
    · have e : b = a := by grind
      subst b
      split <;> simp [During] <;> grind

/-- Normalized times when a linearly interpolated value is strictly positive. -/
def positive (a b : Rat) :=
  restrict ⟨0,1,by decide,by decide,by decide⟩ a b

theorem positive_iff (a b t : Rat) :
    (∃ span, positive a b = some span ∧ span.During t) ↔
      (0 < t ∧ t < 1) ∧ 0 < a + t*(b-a) :=
  restrict_iff _ _ _ _

private def solve (s : Exposure) : List (Rat × Rat) → Option Exposure
  | [] => some s
  | (a,b)::rest => (s.restrict a b).bind fun r => solve r rest

private theorem solve_iff (s : Exposure) (gaps : List (Rat × Rat)) (t : Rat) :
    (∃ r, s.solve gaps = some r ∧ r.During t) ↔
      s.During t ∧ ∀ g ∈ gaps, 0 < g.1 + t*(g.2-g.1) := by
  induction gaps generalizing s with
  | nil => simp [solve]
  | cons g gs ih =>
    obtain ⟨a,b⟩ := g
    have step := restrict_iff s a b t
    cases h : s.restrict a b with
    | none => simp [solve,h] at step ⊢; grind
    | some r =>
      simp [solve,h] at step ⊢
      rw [ih,step]
      grind

end Exposure

structure Tween where
  start : ScreenBox
  finish : ScreenBox
  deriving Repr, DecidableEq

namespace Tween

def sample (m : Tween) (t : Rat) : ScreenBox :=
  let lerp := fun (f : ScreenBox → Rat) => f m.start + t*(f m.finish - f m.start)
  ⟨lerp ScreenBox.left,lerp ScreenBox.top,lerp ScreenBox.right,lerp ScreenBox.bottom⟩

@[simp] theorem sample_start (m : Tween) : m.sample 0 = m.start := by
  simp [sample,Rat.add_zero]

@[simp] theorem sample_finish (m : Tween) : m.sample 1 = m.finish := by
  have eq (a b : Rat) : a + 1*(b-a) = b := by grind
  simp only [sample,eq]

private def gap (a b : Tween) (hi lo : ScreenBox → Rat) : Rat × Rat :=
  (hi a.start - lo b.start,hi a.finish - lo b.finish)

private theorem gap_pos (a b : Tween) (hi lo : ScreenBox → Rat) (t : Rat) :
    0 < (gap a b hi lo).1 + t*((gap a b hi lo).2-(gap a b hi lo).1) ↔
      lo b.start + t*(lo b.finish-lo b.start) < hi a.start + t*(hi a.finish-hi a.start) := by
  simp only [gap]
  grind

private def gaps (a b : Tween) :=
  [gap a a ScreenBox.right ScreenBox.left,gap b b ScreenBox.right ScreenBox.left,
   gap a b ScreenBox.right ScreenBox.left,gap b a ScreenBox.right ScreenBox.left,
   gap a a ScreenBox.bottom ScreenBox.top,gap b b ScreenBox.bottom ScreenBox.top,
   gap a b ScreenBox.bottom ScreenBox.top,gap b a ScreenBox.bottom ScreenBox.top]

/-- Clip the transition against each linear inequality for positive area. -/
def overlap (a b : Tween) : Option Exposure :=
  Exposure.solve ⟨0,1,by decide,by decide,by decide⟩ (a.gaps b)

private theorem axis (x y u v : Rat) :
    max x y < min u v ↔ x < u ∧ y < v ∧ y < u ∧ x < v := by grind

theorem overlap_iff (a b : Tween) (t : Rat) :
    (∃ span, a.overlap b = some span ∧ span.During t) ↔
      (0 < t ∧ t < 1) ∧ (a.sample t).Overlaps (b.sample t) := by
  rw [overlap,Exposure.solve_iff]
  simp only [gaps,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,gap_pos,
    Exposure.During,ScreenBox.Overlaps,axis,sample]
  simp only [and_assoc]

/-- No positive-area overlap at any rational time strictly between the endpoints. -/
theorem overlap_none_iff (a b : Tween) :
    a.overlap b = none ↔ ∀ t : Rat, 0 < t → t < 1 → ¬ (a.sample t).Overlaps (b.sample t) := by
  constructor
  · intro no t lo hi hit
    obtain ⟨_,found,_⟩ := (a.overlap_iff b t).mpr ⟨⟨lo,hi⟩,hit⟩
    simp [no] at found
  · intro clear
    cases h : a.overlap b with
    | none => rfl
    | some span =>
      obtain ⟨⟨lo,hi⟩,hit⟩ := (a.overlap_iff b _).mp ⟨span,h,span.during_witness⟩
      exact (clear _ lo hi hit).elim

end Tween

def Tween.fixed (r : Rect) : Tween := ⟨.ofRect r,.ofRect r⟩

@[simp] theorem Tween.sample_fixed (r : Rect) (t : Rat) :
    (Tween.fixed r).sample t = .ofRect r := by
  have eq (x : Rat) : x + t*(x-x) = x := by grind
  simp only [fixed,sample,eq]

end Gamelib.CameraRig
