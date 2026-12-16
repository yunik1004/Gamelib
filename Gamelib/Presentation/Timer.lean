import Gamelib.Time.PausePlan

namespace Gamelib

inductive TimerLayout where
  | seconds
  | minutes
  | hours
  deriving Repr, DecidableEq

/-- One second contains a positive number of local ticks. Fractional digits
measure tenths, hundredths or smaller decimal units of a second. -/
structure TimerFormat where
  ticksPerSecond : Nat
  positive : 0 < ticksPerSecond := by decide
  places : Nat := 0
  layout : TimerLayout := .seconds
  separator : String := ":"
  decimalMark : String := "."
  deriving Repr, DecidableEq

namespace TimerFormat

variable (fmt : TimerFormat)

def scale := 10 ^ fmt.places

theorem scale_pos : 0 < fmt.scale := Nat.pow_pos (by decide)

/-- Elapsed counters show completed units only. -/
def elapsed (ticks : Nat) := ticks * fmt.scale / fmt.ticksPerSecond

/-- Count partial units up until the deadline. Both arguments use local ticks. -/
def remaining (deadline now : Nat) :=
  ((deadline - now) * fmt.scale + fmt.ticksPerSecond - 1) / fmt.ticksPerSecond

theorem elapsed_iff (ticks units : Nat) :
    units ≤ fmt.elapsed ticks ↔ units * fmt.ticksPerSecond ≤ ticks * fmt.scale :=
  Nat.le_div_iff_mul_le fmt.positive

theorem remaining_iff (deadline now units : Nat) :
    fmt.remaining deadline now ≤ units ↔
      (deadline-now) * fmt.scale ≤ units * fmt.ticksPerSecond := by
  unfold remaining
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul fmt.positive,Nat.succ_mul]
  have := fmt.positive
  omega

/-- The first local tick at which the countdown is at most the requested value. -/
def atMost (deadline units : Nat) :=
  deadline - units * fmt.ticksPerSecond / fmt.scale

theorem atMost_iff (deadline units t : Nat) :
    fmt.atMost deadline units ≤ t ↔ fmt.remaining deadline t ≤ units := by
  rw [remaining_iff,← Nat.le_div_iff_mul_le fmt.scale_pos]
  unfold atMost
  rw [Nat.sub_le_iff_le_add,Nat.sub_le_iff_le_add']

@[simp] theorem remaining_zero (deadline t : Nat) :
    fmt.remaining deadline t = 0 ↔ deadline ≤ t := by
  simpa [atMost] using (fmt.atMost_iff deadline 0 t).symm

theorem remaining_anti (deadline : Nat) {a b : Nat} (le : a ≤ b) :
    fmt.remaining deadline b ≤ fmt.remaining deadline a := by
  rw [← atMost_iff]
  exact Nat.le_trans ((fmt.atMost_iff deadline _ a).mpr (Nat.le_refl _)) le

private def pad (width n : Nat) :=
  String.ofList (List.replicate (width - n.repr.length) '0') ++ n.repr

/-- The leading field never wraps. Round the total before splitting at minute boundaries. -/
def render (units : Nat) : String :=
  let seconds := units / fmt.scale
  let whole := match fmt.layout with
    | .seconds => seconds.repr
    | .minutes => (seconds / 60).repr ++ fmt.separator ++ pad 2 (seconds % 60)
    | .hours => (seconds / 3600).repr ++ fmt.separator ++ pad 2 (seconds / 60 % 60) ++
        fmt.separator ++ pad 2 (seconds % 60)
  if fmt.places = 0 then whole
  else whole ++ fmt.decimalMark ++ pad fmt.places (units % fmt.scale)

private theorem pad_length (width n : Nat) (pos : 0 < width) (lt : n < 10 ^ width) :
    (pad width n).length = width := by
  have := (Nat.length_repr_le_iff pos).mpr lt
  simp only [pad,String.length_append,String.length_ofList,List.length_replicate]
  omega

/-- The leading field determines how much the text can grow. -/
def leading (units : Nat) :=
  let seconds := units / fmt.scale
  match fmt.layout with
  | .seconds => seconds
  | .minutes => seconds / 60
  | .hours => seconds / 3600

def suffixLength :=
  let fields := match fmt.layout with
    | .seconds => 0
    | .minutes => 1
    | .hours => 2
  fields * (fmt.separator.length + 2) +
    if fmt.places = 0 then 0 else fmt.decimalMark.length + fmt.places

theorem render_length (units : Nat) :
    (fmt.render units).length = (fmt.leading units).repr.length + fmt.suffixLength := by
  have field (n : Nat) : (pad 2 (n % 60)).length = 2 :=
    pad_length _ _ (by decide) (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  unfold render leading suffixLength
  dsimp only
  split
  · cases fmt.layout <;> simp only [String.length_append,field] <;> omega
  · rename_i ne
    have frac := pad_length fmt.places (units % fmt.scale) (by omega) (Nat.mod_lt _ fmt.scale_pos)
    cases fmt.layout <;> simp only [String.length_append,field,frac] <;> omega

theorem render_length_mono {a b : Nat} (le : a ≤ b) :
    (fmt.render a).length ≤ (fmt.render b).length := by
  have upper : fmt.leading a ≤ fmt.leading b := by
    unfold leading
    cases fmt.layout
    · exact Nat.div_le_div_right le
    · exact Nat.div_le_div_right (Nat.div_le_div_right le)
    · exact Nat.div_le_div_right (Nat.div_le_div_right le)
  rw [render_length,render_length]
  apply Nat.add_le_add_right
  have pos := Nat.length_repr_pos (n := fmt.leading b)
  exact (Nat.length_repr_le_iff pos).mpr (Nat.lt_of_le_of_lt upper
    ((Nat.length_repr_le_iff pos).mp (Nat.le_refl _)))

variable {plan : PausePlan} (idx : PausePlan.Index plan)

/-- The deadline counts active ticks since the start of the plan. -/
def countdown (deadline wall : Nat) := fmt.remaining deadline (idx.elapsed wall)

/-- Compute the next redraw in wall ticks without stepping through a pause. -/
def nextChange (deadline wall : Nat) : Option Nat :=
  let shown := fmt.countdown idx deadline wall
  if shown = 0 then none else some (idx.due (fmt.atMost deadline (shown-1)))

theorem countdown_iff (deadline units wall : Nat) :
    idx.due (fmt.atMost deadline units) ≤ wall ↔ fmt.countdown idx deadline wall ≤ units := by
  rw [countdown,idx.due_eq,idx.elapsed_eq,plan.due_le_iff,atMost_iff]

theorem countdown_anti (deadline : Nat) {a b : Nat} (le : a ≤ b) :
    fmt.countdown idx deadline b ≤ fmt.countdown idx deadline a := by
  rw [← countdown_iff]
  exact Nat.le_trans ((fmt.countdown_iff idx deadline _ a).mpr (Nat.le_refl _)) le

theorem nextChange_spec (deadline wall : Nat) :
    let shown := fmt.countdown idx deadline wall
    match fmt.nextChange idx deadline wall with
    | none => ∀ t, wall ≤ t → fmt.countdown idx deadline t = 0
    | some next => wall < next ∧
        (∀ t, wall ≤ t → t < next → fmt.countdown idx deadline t = shown) ∧
        ∀ t, next ≤ t ↔ fmt.countdown idx deadline t < shown := by
  unfold nextChange
  dsimp only
  by_cases zero : fmt.countdown idx deadline wall = 0
  · rw [ite_eq_left zero]
    intro t le
    have := fmt.countdown_anti idx deadline le
    omega
  rw [ite_eq_right zero]
  have change (t) := fmt.countdown_iff idx deadline (fmt.countdown idx deadline wall-1) t
  refine ⟨?_,?_,?_⟩
  · have := change wall
    omega
  · intro t le before
    have := change t
    have := fmt.countdown_anti idx deadline le
    omega
  · intro t
    rw [change]
    omega

end TimerFormat
end Gamelib
