import Gamelib.Interaction.Analog
import Gamelib.Core.Threshold

namespace Gamelib.Analog

namespace Curve
variable (c : Curve)

private def covers (squared n : Nat) : Prop :=
  c.peak ≤ n ∨ squared * c.peak ^ 2 ≤ (c.dead * c.peak + n * (c.full - c.dead)) ^ 2

private theorem covers_mono (squared : Nat) {i j : Nat}
    (ok : c.covers squared i) (le : i ≤ j) : c.covers squared j := by
  rcases ok with high | low
  · exact .inl (Nat.le_trans high le)
  · exact .inr (Nat.le_trans low
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) 2))

/-- Apply the linear curve to the Euclidean radius. Searching integer output
levels avoids taking a square root or rounding the input radius. -/
def radial (squared : Nat) : Nat :=
  Threshold.least (fun n => decide (c.peak ≤ n ∨
    squared * c.peak ^ 2 ≤ (c.dead * c.peak + n * (c.full - c.dead)) ^ 2)) c.peak

theorem radial_le_iff (squared n : Nat) :
    c.radial squared ≤ n ↔ c.peak ≤ n ∨
      squared * c.peak ^ 2 ≤ (c.dead * c.peak + n * (c.full - c.dead)) ^ 2 := by
  let check := fun k => decide (c.peak ≤ k ∨
    squared * c.peak ^ 2 ≤ (c.dead * c.peak + k * (c.full - c.dead)) ^ 2)
  have spec := Threshold.least_spec check (c.covers squared) (fun _ => by simp [check,covers])
    (c.covers_mono squared) c.peak (.inl (Nat.le_refl _))
  exact ⟨fun le => c.covers_mono squared spec.1 le,spec.2 n⟩

theorem radial_bound (squared : Nat) : c.radial squared ≤ c.peak :=
  (c.radial_le_iff ..).mpr (.inl (Nat.le_refl _))

theorem radial_mono {a b : Nat} (le : a ≤ b) : c.radial a ≤ c.radial b := by
  apply (c.radial_le_iff ..).mpr
  exact ((c.radial_le_iff b _).mp (Nat.le_refl _)).imp_right
    (fun h => Nat.le_trans (Nat.mul_le_mul_right _ le) h)

theorem radial_zero (squared : Nat) : c.radial squared = 0 ↔ squared ≤ c.dead ^ 2 := by
  rw [← Nat.le_zero,radial_le_iff,Nat.zero_mul,Nat.add_zero,Nat.mul_pow]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right (h.resolve_left (Nat.not_le_of_gt c.positive))
    (Nat.pow_pos c.positive),fun h => .inr (Nat.mul_le_mul_right _ h)⟩

/-- Integer radii give the same result as a one-dimensional control. -/
theorem radial_square (n : Nat) : c.radial (n ^ 2) = c.level n := by
  have eq (k : Nat) : c.radial (n ^ 2) ≤ k ↔ c.level n ≤ k := by
    rw [radial_le_iff,← Nat.mul_pow,Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)]
    by_cases high : c.peak ≤ k
    · exact iff_of_true (.inl high) (Nat.le_trans (level_bound ..) high)
    rw [or_iff_right high,level_le_iff]
    have bound := c.ordered
    have strict := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge high) (Nat.sub_pos_of_lt bound)
    rw [Nat.mul_comm c.peak] at strict
    by_cases inside : n ≤ c.full
    · rw [Nat.min_eq_left (Nat.sub_le_sub_right inside _),Nat.sub_mul n]
      omega
    · rw [Nat.min_eq_right (by omega : c.full-c.dead ≤ n-c.dead)]
      have big := Nat.mul_le_mul_right c.peak (by omega : c.full ≤ n)
      rw [Nat.sub_mul c.full c.dead c.peak] at strict ⊢
      omega
  exact Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))

theorem radial_full {squared : Nat} (le : c.full ^ 2 ≤ squared) :
    c.radial squared = c.peak := by
  have lower := c.radial_mono le
  rw [radial_square,level_full _ (Nat.le_refl _)] at lower
  exact Nat.le_antisymm (c.radial_bound _) lower

end Curve

/-- Positive coordinates point east and north. -/
inductive Heading where
  | east | north | west | south
  | northEast | northWest | southWest | southEast
  deriving Repr, DecidableEq

namespace Heading

def cardinal := [east,north,west,south]
def compass := cardinal ++ [northEast,northWest,southWest,southEast]

/-- Twice the squared positive projection onto the unit heading. -/
def score (p : Int × Int) : Heading → Nat
  | east => 2 * p.1.toNat ^ 2
  | west => 2 * (-p.1).toNat ^ 2
  | north => 2 * p.2.toNat ^ 2
  | south => 2 * (-p.2).toNat ^ 2
  | northEast => (p.1 + p.2).toNat ^ 2
  | northWest => (p.2 - p.1).toNat ^ 2
  | southWest => (-p.1 - p.2).toNat ^ 2
  | southEast => (p.1 - p.2).toNat ^ 2

end Heading

structure Stick where
  curve : Curve
  center : Int × Int := (0,0)

namespace Stick
variable (s : Stick)

def offset (raw : Int × Int) : Int × Int := (raw.1 - s.center.1,raw.2 - s.center.2)

def squared (raw : Int × Int) : Nat :=
  let p := s.offset raw
  p.1.natAbs ^ 2 + p.2.natAbs ^ 2

def read (raw : Int × Int) : Nat := s.curve.radial (s.squared raw)

theorem read_zero (raw : Int × Int) : s.read raw = 0 ↔ s.squared raw ≤ s.curve.dead ^ 2 :=
  s.curve.radial_zero _

theorem read_horizontal (x : Int) :
    s.read (x,s.center.2) = s.curve.level (x - s.center.1).natAbs := by
  simp [read,squared,offset,Curve.radial_square]

/-- Choose the nearest enabled heading in the forward half-plane.
The first listed heading wins a tie. -/
def heading (keys : List Heading) (raw : Int × Int) : Option Heading :=
  let f := Heading.score (s.offset raw)
  if s.squared raw ≤ s.curve.dead ^ 2 then none
  else (keys.filter fun k => 0 < f k).maxOn? f

theorem heading_spec (keys : List Heading) (raw : Int × Int) :
    let f := Heading.score (s.offset raw)
    match s.heading keys raw with
    | none => s.read raw = 0 ∨ ∀ k ∈ keys, f k = 0
    | some k => 0 < s.read raw ∧ k ∈ keys ∧ 0 < f k ∧ ∀ j ∈ keys, f j ≤ f k := by
  let f := Heading.score (s.offset raw)
  let xs := keys.filter fun k => 0 < f k
  unfold heading
  dsimp only
  by_cases outside : s.squared raw ≤ s.curve.dead ^ 2
  · rw [ite_eq_left outside]
    exact .inl ((s.read_zero _).mpr outside)
  · rw [ite_eq_right outside]
    have pos := mt (s.read_zero raw).mp outside
    have mem (k) : k ∈ xs ↔ k ∈ keys ∧ 0 < f k := by simp [xs]
    cases hit : List.maxOn? (Heading.score (s.offset raw)) (keys.filter fun k =>
        0 < Heading.score (s.offset raw) k) with
    | none =>
      change List.maxOn? f xs = none at hit
      right
      intro k h
      apply Classical.byContradiction
      intro nz
      have some := List.isSome_maxOn?_of_mem (f := f) ((mem k).mpr ⟨h,Nat.pos_of_ne_zero nz⟩)
      simp [hit] at some
    | some k =>
      change List.maxOn? f xs = some k at hit
      obtain ⟨inKeys,forward⟩ := (mem k).mp (List.maxOn?_mem hit)
      refine ⟨Nat.pos_of_ne_zero pos,inKeys,forward,?_⟩
      intro j hj
      by_cases h : 0 < f j
      · have best := List.le_apply_get_maxOn?_of_mem (f := f) ((mem j).mpr ⟨hj,h⟩)
        rw [Option.get_of_eq_some _ hit] at best
        exact best
      exact Nat.le_trans (Nat.le_of_not_lt h) (Nat.zero_le _)

def level (keys : List Heading) (raw : Int × Int) (k : Heading) : Nat :=
  if s.heading keys raw = some k then s.read raw else 0

theorem active_heading {keys : List Heading} {raw : Int × Int} {k : Heading}
    {g : Gate} {held : Bool} (active : g.active held (s.level keys raw k)) :
    s.heading keys raw = some k := by
  by_cases hit : s.heading keys raw = some k
  · exact hit
  have := g.ordered
  cases held <;> simp [level,hit,Gate.active] at active <;> omega

theorem exclusive {keys : List Heading} {raw : Int × Int} {i j : Heading}
    {a b : Gate} {p q : Bool} (left : a.active p (s.level keys raw i))
    (right : b.active q (s.level keys raw j)) : i = j :=
  Option.some.inj ((s.active_heading left).symm.trans (s.active_heading right))

variable (keys : List Heading) (gate : Heading → Gate) (margin : Fin 101)

/-- Allow a held direction to trail the highest score by at most this
percentage of the highest score. Zero preserves the list's tie order. -/
def retain (raw : Int × Int) (best old : Heading) : Bool :=
  let f := Heading.score (s.offset raw)
  old == best || (margin.val > 0 && keys.contains old && 0 < f old &&
    (100 - margin.val) * f best ≤ 100 * f old)

private def choose (keep : Heading → Bool) (best : Heading) (strength : Nat)
    (previous : Option Heading) : Option Heading :=
  if previous.any (fun k => keep k && (gate k).release < strength) then previous
  else if (gate best).press ≤ strength then some best else none

/-- Resolve one sample using the last pressed direction. A released
direction loses its preference even if the stick still points near it. -/
def next (previous : Option Heading) (raw : Int × Int) : Option Heading :=
  (s.heading keys raw).bind fun best =>
    choose gate (s.retain keys margin raw best) best (s.read raw) previous

/-- The nearest direction can start a press only when the previous
direction fails its retention or release check. -/
theorem next_eq (previous : Option Heading) (raw : Int × Int) :
    s.next keys gate margin previous raw =
      (s.heading keys raw).bind fun best =>
        if previous.any (fun k => s.retain keys margin raw best k &&
            (gate k).release < s.read raw) then previous
        else if (gate best).press ≤ s.read raw then some best else none := rfl

theorem next_neutral {raw : Int × Int} (h : s.read raw = 0) (previous : Option Heading) :
    s.next keys gate margin previous raw = none := by
  simp [next,heading,(s.read_zero raw).mp h]

theorem next_keep {raw : Int × Int} {best old : Heading}
    (hit : s.heading keys raw = some best)
    (near : s.retain keys margin raw best old)
    (held : (gate old).release < s.read raw) :
    s.next keys gate margin (some old) raw = some old := by
  simp [next,hit,choose,near,held]

private theorem choose_twice (keep : Heading → Bool) (best : Heading) (strength : Nat)
    (previous : Option Heading) :
    choose gate keep best strength (choose gate keep best strength previous) =
      choose gate keep best strength previous := by
  unfold choose
  split
  next => simp
  next =>
    split
    next => simp
    next => simp

theorem next_twice (previous : Option Heading) (raw : Int × Int) :
    s.next keys gate margin (s.next keys gate margin previous raw) raw =
      s.next keys gate margin previous raw := by
  cases h : s.heading keys raw <;> simp [next,h,choose_twice]

/-- Emit at most one held direction per sample. A cancellation clears
the preferred direction along with the button state. -/
def system : System (State Heading) (Timed Nat (Option (Int × Int))) (Timed Nat (Hold.Input Heading)) :=
  buttonSystem fun held raw => (s.next keys gate margin held.head? raw).toList

private theorem eq_option_list {xs : List Heading} {k : Option Heading} (nd : xs.Nodup)
    (mem : ∀ i, i ∈ xs ↔ k = some i) : xs = k.toList := by
  cases xs with
  | nil => cases k <;> simp_all
  | cons x xs =>
    have h := (mem x).mp (by simp)
    subst k
    have empty : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      have eq := Option.some.inj ((mem i).mp (List.mem_cons_of_mem _ hi))
      exact (List.nodup_cons.mp nd).1 (eq.symm ▸ hi)
    simp [empty]

/-- With zero margin, the stateful reader agrees with the ordinary
independent gates for every possible previous direction. -/
theorem next_zero (previous : Option Heading) (raw : Int × Int) :
    (s.next keys gate 0 previous raw).toList =
      update keys gate (s.level keys) previous.toList raw := by
  symm
  apply eq_option_list (update_unique ..)
  intro i
  rw [mem_update]
  have hi := (gate i).ordered
  by_cases hit : s.heading keys raw = some i
  · have spec := s.heading_spec keys raw
    rw [hit] at spec
    have mem : i ∈ keys := spec.2.1
    cases previous with
    | none => simp [next,choose,hit,level,mem]
    | some k =>
      by_cases eq : k = i
      · subst k
        simp [next,choose,hit,level,mem,retain]
        omega
      · simp [next,choose,hit,level,mem,retain,eq,Ne.symm eq]
  · have no : s.next keys gate 0 previous raw ≠ some i := by
      cases h : s.heading keys raw with
      | none => simp [next,h]
      | some k =>
        have ne : k ≠ i := by simpa [h] using hit
        cases previous with
        | none => simp [next,h,choose,ne]
        | some j =>
          by_cases eq : j = k
          · subst j
            simp [next,h,choose,retain]
            split <;> simp [ne]
          · simp [next,h,choose,retain,ne,eq]
    simp [no,level,hit,Nat.not_le_of_gt (Nat.zero_lt_of_lt hi)]

end Stick
end Gamelib.Analog
