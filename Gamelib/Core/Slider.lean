import Gamelib.Core.Threshold.Intervals
import Gamelib.Core.Foundation.Types
import Gamelib.Core.Rounding

namespace Gamelib

/-- Positions run from zero through steps, including both ends. -/
structure Slider where
  origin : Rat
  increment : Rat
  steps : Nat
  positive : 0 < increment := by decide +kernel
  deriving Repr, DecidableEq

namespace Slider
variable (s : Slider)

/-- Clamp an out-of-range input to the last position. -/
def value (n : Nat) := s.origin + (min n s.steps : Nat) * s.increment

/-- A normalized slider with a single mute position when steps is zero. -/
def unit (steps : Nat) : Slider :=
  ⟨0,if steps = 0 then 1 else (steps : Rat)⁻¹,steps,by
    split
    · decide
    · exact Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))⟩

theorem value_unit (steps n : Nat) :
    (unit steps).value n = if steps = 0 then 0 else (min n steps : Nat) / (steps : Rat) := by
  by_cases h : steps = 0 <;> simp [unit,value,h,Rat.div_def,Rat.zero_add]

theorem unit_bounds (steps n : Nat) :
    0 ≤ (unit steps).value n ∧ (unit steps).value n ≤ 1 := by
  rw [value_unit]
  split
  · decide
  · have pos := Rat.natCast_pos.mpr (show 0 < steps by omega)
    rw [← Rat.not_lt,Rat.div_lt_iff pos,Rat.zero_mul,Rat.not_lt,← Rat.not_lt (a := 1),
      Rat.lt_div_iff pos,Rat.one_mul,Rat.not_lt]
    exact ⟨Rat.natCast_nonneg,Rat.natCast_le_natCast.mpr (Nat.min_le_right _ _)⟩

variable (range : Interval Rat)

private def first := ((range.first - s.origin) / s.increment).ceil.toNat
private def last := ((range.last - s.origin) / s.increment).floor

/-- Round the lower bound up and the upper bound down, then intersect with the menu. -/
def positions : Option (Interval Nat) :=
  let lo := first s range
  let hi := min s.steps (last s range).toNat
  if h : 0 ≤ last s range ∧ lo ≤ hi then some ⟨lo,hi,h.2⟩ else none

private theorem bounds (n : Nat) :
    (n ≤ s.steps ∧ range.contains (s.value n)) ↔
      0 ≤ last s range ∧ first s range ≤ n ∧ n ≤ min s.steps (last s range).toNat := by
  by_cases le : n ≤ s.steps
  · rw [Interval.contains,value,Nat.min_eq_left le]
    have a : first s range ≤ n ↔ range.first ≤ s.origin + (n : Rat)*s.increment := by
      rw [first,Int.toNat_le,Rat.ceil_le_iff,Rat.intCast_natCast,← Rat.not_lt,
        Rat.lt_div_iff s.positive]
      grind
    have b : (n : Int) ≤ last s range ↔ s.origin + (n : Rat)*s.increment ≤ range.last := by
      rw [last,Rat.le_floor_iff,Rat.intCast_natCast,← Rat.not_lt,Rat.div_lt_iff s.positive]
      grind
    rw [← a,← b]
    omega
  · omega

theorem positions_spec :
    match s.positions range with
    | none => ∀ n, n ≤ s.steps → ¬range.contains (s.value n)
    | some indices => ∀ n, indices.contains n ↔ n ≤ s.steps ∧ range.contains (s.value n) := by
  simp only [positions]
  by_cases h : 0 ≤ last s range ∧ first s range ≤ min s.steps (last s range).toNat
  · rw [dite_eq_left h]
    intro n
    rw [bounds]
    exact (and_iff_right h.1).symm
  · rw [dite_eq_right h]
    intro n le inside
    obtain ⟨pos,a,b⟩ := (bounds s range n).mp ⟨le,inside⟩
    exact h ⟨pos,Nat.le_trans a b⟩

/-- Retain a requested position when allowed, otherwise move as few steps as possible. -/
def closest (requested : Nat) :=
  (s.positions range).map fun r => max r.first (min requested r.last)

theorem closest_spec (requested : Nat) :
    let distance := fun n => requested - n + (n - requested)
    match s.closest range requested with
    | none => ∀ n, n ≤ s.steps → ¬range.contains (s.value n)
    | some n => (n ≤ s.steps ∧ range.contains (s.value n)) ∧
        ∀ m, m ≤ s.steps → range.contains (s.value m) → m ≠ n → distance n < distance m := by
  have h := s.positions_spec range
  unfold closest
  cases eq : s.positions range with
  | none => rw [eq] at h; exact h
  | some r =>
    rw [eq] at h
    have := r.ordered
    simp only [Option.map_some]
    refine ⟨(h _).mp (by unfold Interval.contains; omega),?_⟩
    intro m le inside ne
    have hm := (h m).mpr ⟨le,inside⟩
    unfold Interval.contains at hm
    omega

theorem value_strict {a b : Nat} (lt : a < b) (valid : b ≤ s.steps) :
    s.value a < s.value b := by
  rw [value,value,Nat.min_eq_left valid,Nat.min_eq_left (by omega)]
  have := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr lt) s.positive
  grind

/-- Absolute deviation from the requested value in the slider's own units. -/
def deviation (target : Rat) (n : Nat) := (s.value n - target).abs

private def bracket (r : Interval Nat) (target : Rat) :=
  let i := ((target-s.origin)/s.increment).floor
  let clip := fun n => max r.first (min n r.last)
  (clip i.toNat,clip (i+1).toNat)

private def pick (target : Rat) (tie : Rounding) (a b : Nat) :=
  let x := s.deviation target a
  let y := s.deviation target b
  match tie with
  | .down => if x ≤ y then a else b
  | .up => if y ≤ x then b else a

/-- Choose by actual value, even when the old and new menus have different scales.
The rounding direction only decides exact ties. -/
def nearest (target : Rat) (tie : Rounding) :=
  (s.positions range).map fun r =>
    let pair := s.bracket r target
    s.pick target tie pair.1 pair.2

private theorem bracket_spec (r : Interval Nat) (last : r.last ≤ s.steps) (target : Rat) :
    let pair := s.bracket r target
    r.contains pair.1 ∧ r.contains pair.2 ∧ pair.1 ≤ pair.2 ∧
    ∀ n, r.contains n → n = pair.1 ∨ n = pair.2 ∨
      s.deviation target pair.1 < s.deviation target n ∨
      s.deviation target pair.2 < s.deviation target n := by
  let i := ((target-s.origin)/s.increment).floor
  let a := max r.first (min i.toNat r.last)
  let b := max r.first (min (i+1).toNat r.last)
  have ord := r.ordered
  have ha : r.contains a := by unfold Interval.contains a; omega
  have hb : r.contains b := by unfold Interval.contains b; omega
  refine ⟨ha,hb,show a ≤ b by unfold a b; omega,?_⟩
  intro n hn
  change n = a ∨ n = b ∨ s.deviation target a < s.deviation target n ∨
    s.deviation target b < s.deviation target n
  unfold Interval.contains at ha hb hn
  by_cases left : n < a
  · have h : (a : Int) ≤ i := by unfold a at *; omega
    have below : s.value a ≤ target := by
      rw [value,Nat.min_eq_left (by omega)]
      unfold i at h
      rw [Rat.le_floor_iff,Rat.intCast_natCast,← Rat.not_lt,Rat.div_lt_iff s.positive] at h
      grind
    have lt := s.value_strict left (by omega)
    right; right; left
    unfold deviation Rat.abs
    grind
  by_cases right : b < n
  · have h : i < (b : Int) := by unfold b at *; omega
    have above : target < s.value b := by
      rw [value,Nat.min_eq_left (by omega)]
      unfold i at h
      rw [Rat.floor_lt_iff,Rat.intCast_natCast,Rat.div_lt_iff s.positive] at h
      grind
    have lt := s.value_strict right (by omega)
    right; right; right
    unfold deviation Rat.abs
    grind
  unfold a b at *
  omega

private theorem pick_spec (target : Rat) (tie : Rounding) (a b : Nat) :
    let n := s.pick target tie a b
    n = a ∨ n = b := by
  cases tie <;> simp only [pick] <;> split <;> simp

theorem nearest_spec (target : Rat) (tie : Rounding) :
    match s.nearest range target tie with
    | none => ∀ n, n ≤ s.steps → ¬range.contains (s.value n)
    | some n => (n ≤ s.steps ∧ range.contains (s.value n)) ∧
      ∀ m, m ≤ s.steps → range.contains (s.value m) →
        s.deviation target n ≤ s.deviation target m ∧
        (s.deviation target n = s.deviation target m →
          match tie with
          | .down => n ≤ m
          | .up => m ≤ n) := by
  have h := s.positions_spec range
  unfold nearest
  cases eq : s.positions range with
  | none => rw [eq] at h; exact h
  | some r =>
    rw [eq] at h
    have last := ((h _).mp ⟨r.ordered,Nat.le_refl _⟩).1
    have spec := s.bracket_spec r last target
    simp only [Option.map_some]
    generalize s.bracket r target = pair at *
    obtain ⟨a,b⟩ := pair
    obtain ⟨ha,hb,ab,cover⟩ := spec
    refine ⟨(h _).mp ?_,?_⟩
    · rcases s.pick_spec target tie a b with e | e <;> simp only [e] <;> assumption
    intro m le inside
    have choice := cover m ((h m).mpr ⟨le,inside⟩)
    cases tie <;> simp only [pick] <;> split <;> grind

/-- Restoring a valid saved value on the same grid never changes its position. -/
theorem nearest_exact (tie : Rounding) {n : Nat} (valid : n ≤ s.steps)
    (inside : range.contains (s.value n)) :
    s.nearest range (s.value n) tie = some n := by
  have spec := s.nearest_spec range (s.value n) tie
  cases eq : s.nearest range (s.value n) tie with
  | none => rw [eq] at spec; exact False.elim (spec n valid inside)
  | some m =>
    rw [eq] at spec
    have best := (spec.2 n valid inside).1
    unfold deviation Rat.abs at best
    by_cases lt : m < n
    · have := s.value_strict lt valid
      grind
    by_cases gt : n < m
    · have := s.value_strict gt spec.1.1
      grind
    rw [show m = n by omega]

/-- Reject a migration when even the closest setting exceeds the error budget. -/
def within (target tolerance : Rat) (tie : Rounding) : Option Nat :=
  (s.nearest range target tie).filter fun n => s.deviation target n ≤ tolerance

theorem within_spec (target tolerance : Rat) (tie : Rounding) :
    match s.within range target tolerance tie with
    | none => ∀ n, n ≤ s.steps → range.contains (s.value n) → tolerance < s.deviation target n
    | some n => s.nearest range target tie = some n ∧ n ≤ s.steps ∧
        range.contains (s.value n) ∧ s.deviation target n ≤ tolerance := by
  have h := s.nearest_spec range target tie
  unfold within
  cases eq : s.nearest range target tie with
  | none =>
    rw [eq] at h
    exact fun n le inside => False.elim (h n le inside)
  | some n =>
    rw [eq] at h
    by_cases ok : s.deviation target n ≤ tolerance
    · simp only [Option.filter,decide_eq_true_eq,ite_eq_left ok]
      exact ⟨trivial,h.1.1,h.1.2,ok⟩
    · simp only [Option.filter,decide_eq_true_eq,ite_eq_right ok]
      intro m le inside
      have := (h.2 m le inside).1
      grind

private theorem ordered_targets {a b x y : Rat} (lt : a < b) (xy : x < y)
    (left : (b-x).abs ≤ (a-x).abs) (right : (a-y).abs ≤ (b-y).abs) : False := by
  unfold Rat.abs at *
  grind

theorem nearest_mono (tie : Rounding) {x y : Rat} (xy : x ≤ y) {i j : Nat}
    (a : s.nearest range x tie = some i) (b : s.nearest range y tie = some j) : i ≤ j := by
  by_cases same : x = y
  · subst y; rw [a] at b; exact Nat.le_of_eq (Option.some.inj b)
  have left := s.nearest_spec range x tie
  have right := s.nearest_spec range y tie
  rw [a] at left
  rw [b] at right
  by_cases lt : j < i
  · exact False.elim (ordered_targets (s.value_strict lt left.1.1) (by grind : x < y)
      (left.2 _ right.1.1 right.1.2).1 (right.2 _ left.1.1 left.1.2).1)
  · omega

variable (old : Slider) (tie : Rounding) (saved : Nat)

/-- Inclusive range of old positions that could have produced a saved position on s. -/
def sources : Option (Nat × Nat) :=
  if (s.positions range).isSome then
    Threshold.equalRange? (fun n => (s.nearest range (old.value n) tie).getD 0) old.steps saved
  else none

theorem sources_spec :
    match s.sources range old tie saved with
    | none => ∀ n, n ≤ old.steps → s.nearest range (old.value n) tie ≠ some saved
    | some (lo,hi) => lo ≤ hi ∧ ∀ n, lo ≤ n ∧ n ≤ hi ↔
        n ≤ old.steps ∧ s.nearest range (old.value n) tie = some saved := by
  unfold sources
  by_cases existsPos : (s.positions range).isSome
  · rw [ite_eq_left existsPos]
    let f := fun n => (s.nearest range (old.value n) tie).getD 0
    have hit (n : Nat) : s.nearest range (old.value n) tie = some (f n) := by
      unfold f nearest
      cases h : s.positions range with
      | none => simp [h] at existsPos
      | some r => rfl
    have mono {a b : Nat} (le : a ≤ b) : f a ≤ f b := by
      apply s.nearest_mono range tie _ (hit a) (hit b)
      have h : min a old.steps ≤ min b old.steps := by omega
      have eq := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
        (Rat.le_of_lt old.positive)
      unfold value
      grind
    have spec := Threshold.equalRange_spec f mono old.steps saved
    change match Threshold.equalRange? f old.steps saved with
      | none => _
      | some (lo,hi) => _
    cases eq : Threshold.equalRange? f old.steps saved with
    | none =>
      rw [eq] at spec
      intro n le
      rw [hit]
      exact fun h => spec n le (Option.some.inj h)
    | some p =>
      obtain ⟨lo,hi⟩ := p
      rw [eq] at spec
      refine ⟨spec.1,fun n => ?_⟩
      rw [hit,Option.some.injEq]
      exact spec.2 n
  · rw [ite_eq_right existsPos]
    intro n _
    simp [nearest,Option.not_isSome_iff_eq_none.mp existsPos]

/-- Invert a migration that also rejected settings outside the error budget. -/
def sourcesWithin (tolerance : Rat) : Option (Nat × Nat) := do
  let (a,b) ← s.sources range old tie saved
  if h : s.value saved - tolerance ≤ s.value saved + tolerance then
    let r ← old.positions ⟨s.value saved - tolerance,s.value saved + tolerance,h⟩
    let lo := max a r.first
    let hi := min b r.last
    if lo ≤ hi then some (lo,hi) else none
  else none

theorem sourcesWithin_spec (tolerance : Rat) :
    match s.sourcesWithin range old tie saved tolerance with
    | none => ∀ n, n ≤ old.steps → s.within range (old.value n) tolerance tie ≠ some saved
    | some (lo,hi) => lo ≤ hi ∧ ∀ n, lo ≤ n ∧ n ≤ hi ↔
        n ≤ old.steps ∧ s.within range (old.value n) tolerance tie = some saved := by
  have spec := s.sources_spec range old tie saved
  have eq (n : Nat) :
      s.within range (old.value n) tolerance tie = some saved ↔
      s.nearest range (old.value n) tie = some saved ∧
      s.value saved - tolerance ≤ old.value n ∧ old.value n ≤ s.value saved + tolerance := by
    simp only [within,Option.filter_eq_some_iff,deviation,Rat.abs]
    grind
  unfold sourcesWithin
  cases src : s.sources range old tie saved with
  | none =>
    rw [src] at spec
    exact fun n le hit => spec n le ((eq n).mp hit).1
  | some pair =>
    obtain ⟨a,b⟩ := pair
    rw [src] at spec
    simp only [Bind.bind,Option.bind]
    by_cases h : s.value saved - tolerance ≤ s.value saved + tolerance
    · rw [dite_eq_left h]
      let band : Interval Rat := ⟨_,_,h⟩
      have p := old.positions_spec band
      cases e : old.positions band with
      | none =>
        rw [e] at p
        exact fun n le hit => p n le ((eq n).mp hit).2
      | some r =>
        rw [e] at p
        have both (n : Nat) :
            max a r.first ≤ n ∧ n ≤ min b r.last ↔
              n ≤ old.steps ∧ s.within range (old.value n) tolerance tie = some saved := by
          rw [eq]
          have h1 := spec.2 n
          have h2 := p n
          simp only [Interval.contains,band] at h2
          grind
        by_cases good : max a r.first ≤ min b r.last
        · simp only [ite_eq_left good]
          exact ⟨good,both⟩
        · simp only [ite_eq_right good]
          intro n le hit
          have := (both n).mpr ⟨le,hit⟩
          omega
    · rw [dite_eq_right h]
      exact fun n _ hit => h (Rat.le_trans ((eq n).mp hit).2.1 ((eq n).mp hit).2.2)

/-- Restore an original index only when exactly one valid source could have produced it. -/
def recover? : Option Nat := do
  let (lo,hi) ← s.sources range old tie saved
  if lo = hi then some lo else none

theorem recover_iff (n : Nat) :
    s.recover? range old tie saved = some n ↔
      n ≤ old.steps ∧ s.nearest range (old.value n) tie = some saved ∧
      ∀ m, m ≤ old.steps → s.nearest range (old.value m) tie = some saved → m = n := by
  have h := s.sources_spec range old tie saved
  unfold recover?
  cases eq : s.sources range old tie saved with
  | none =>
    rw [eq] at h
    exact iff_of_false (by simp) fun bad => h n bad.1 bad.2.1
  | some pair =>
    obtain ⟨a,b⟩ := pair
    rw [eq] at h
    simp only [Bind.bind,Option.bind]
    have lo := (h.2 a).mp ⟨Nat.le_refl _,h.1⟩
    have hi := (h.2 b).mp ⟨h.1,Nat.le_refl _⟩
    constructor
    · intro hit
      split at hit
      · cases hit
        refine ⟨lo.1,lo.2,?_⟩
        intro m le selected
        have := (h.2 m).mpr ⟨le,selected⟩
        omega
      · contradiction
    · rintro ⟨_,_,unique⟩
      rw [unique a lo.1 lo.2,unique b hi.1 hi.2,ite_eq_left rfl]

end Slider
end Gamelib
