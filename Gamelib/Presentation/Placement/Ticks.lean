import Gamelib.Core.Ramp
import Gamelib.Core.Threshold.Intervals
import Gamelib.Core.Threshold.Witness
import Gamelib.Presentation.Placement.Slide

/-! Search sampled contact intervals and detect contact between adjacent ticks. -/

namespace Gamelib

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S]
  (a : Assembly I S D) (root : I) (c : MountContact S)
  (slides : I → S → I → Option JointSlide)

/-- Elapsed fraction of a slide lasting `ticks` intervals. Tick zero is
the only sample for a zero-duration slide. Later ticks clamp to the end. -/
def slideFraction (ticks n : Nat) : Rat :=
  Ramp.fraction ticks n

theorem slideFraction_mono (ticks : Nat) {i j : Nat} (le : i ≤ j) :
    slideFraction ticks i ≤ slideFraction ticks j :=
  Ramp.fraction_mono ticks le

theorem slideFraction_bounds (ticks n : Nat) :
    0 ≤ slideFraction ticks n ∧ slideFraction ticks n ≤ 1 :=
  Ramp.fraction_bounds ticks n

-- A miss before the minimum sorts below contact, a miss after it above.
private def contactPhase (d e : Vector3) (accept : Rat → Bool) (u t : Rat) : Nat :=
  if accept (d.lerp e t).normSq then 1 else if t < u then 0 else 2

private theorem phase_mono (d e : Vector3) (accept : Rat → Bool)
    (closed : ∀ {x y : Rat}, x ≤ y → accept y → accept x) (ticks : Nat)
    {i j : Nat} (le : i ≤ j) :
    contactPhase d e accept (d.closestFraction e) (slideFraction ticks i) ≤
      contactPhase d e accept (d.closestFraction e) (slideFraction ticks j) := by
  have order := slideFraction_mono ticks le
  obtain ⟨_,_,best⟩ := d.closestFraction_spec e
  have near (n : Nat) := best _ (slideFraction_bounds ticks n).1 (slideFraction_bounds ticks n).2
  unfold contactPhase
  split
  · rename_i hit
    split
    · decide
    rename_i miss
    split
    · rename_i before
      exact False.elim (miss (closed (d.lerp_normSq_between e order (Rat.le_of_lt before)
        Rat.le_refl (near i)) hit))
    · decide
  split
  · omega
  rename_i after
  split
  · rename_i hit
    exact False.elim (by
      have := closed (d.lerp_normSq_between e (Rat.not_lt.mp after) order (near j) Rat.le_refl) hit
      contradiction)
  split
  · grind
  · decide

/-- Inclusive range of slide ticks passing a downward-closed test on squared
distance. Only the two paths and points of the mount rule are used. -/
def slideDistanceTicks (ticks : Nat) (accept : Rat → Bool)
    (_closed : ∀ {x y : Rat}, x ≤ y → accept y → accept x) :
    Except (ContactIssue I S) (Option (Nat × Nat)) :=
  match a.mountOffset root c (slideFrames slides 0) with
  | .error err => .error err
  | .ok d =>
    match a.mountOffset root c (slideFrames slides 1) with
    | .error err => .error err
    | .ok e =>
      let phase := contactPhase d e accept (d.closestFraction e)
      .ok (Threshold.equalRange? (fun n => phase (slideFraction ticks n)) ticks 1)

theorem slideDistanceTicks_spec (ticks : Nat) (accept : Rat → Bool)
    (closed : ∀ {x y : Rat}, x ≤ y → accept y → accept x)
    {result : Option (Nat × Nat)}
    (ok : a.slideDistanceTicks root c slides ticks accept closed = .ok result) :
    let hit := fun n => ∃ d,
      a.mountOffset root c (slideFrames slides (slideFraction ticks n)) = .ok d ∧ accept d.normSq
    match result with
    | none => ∀ n, n ≤ ticks → ¬hit n
    | some (lo,hi) => lo ≤ hi ∧ ∀ n, lo ≤ n ∧ n ≤ hi ↔ n ≤ ticks ∧ hit n := by
  unfold slideDistanceTicks at ok
  split at ok <;> try contradiction
  rename_i d first
  split at ok <;> try contradiction
  rename_i e last
  cases ok
  let phase := fun n => contactPhase d e accept (d.closestFraction e) (slideFraction ticks n)
  have eq (n : Nat) : accept (d.lerp e (slideFraction ticks n)).normSq ↔ phase n = 1 := by
    simp only [phase,contactPhase]
    split <;> grind
  have spec := Threshold.equalRange_spec phase (phase_mono d e accept closed ticks) ticks 1
  have reduce (z : Vector3) : (∃ v, z = v ∧ accept v.normSq) ↔ accept z.normSq := by
    exact ⟨fun ⟨_,h,p⟩ => h.symm ▸ p,fun p => ⟨z,rfl,p⟩⟩
  simp only [a.mountOffset_slide root c slides first last,Except.ok.injEq,reduce,eq]
  split <;> rename_i h _ <;> simp only [phase] at spec <;> rw [h] at spec <;> exact spec

/-- Inclusive first and last contact ticks on a linear slide, found by two
binary searches. A valid slide with no matching tick returns `.ok none`.
A negative limit takes priority over placement errors. -/
def slideContactTicks (ticks : Nat) : Except (ContactIssue I S) (Option (Nat × Nat)) :=
  if c.maxGap < 0 then .error (.negativeLimit c.maxGap) else
    a.slideDistanceTicks root c slides ticks (fun d => d ≤ c.maxGap*c.maxGap)
      (fun le hit => by simp at hit ⊢; exact Rat.le_trans le hit)

/-- Every tick in the returned interval meets the contact rule. No other
tick through the deadline does, for any root pose. -/
theorem slideContactTicks_spec (ticks : Nat) {result : Option (Nat × Nat)}
    (ok : a.slideContactTicks root c slides ticks = .ok result) (world : Rigid3) :
    let hit := fun n => a.MeetsContact root c (slideFrames slides (slideFraction ticks n)) world
    match result with
    | none => ∀ n, n ≤ ticks → ¬hit n
    | some (lo,hi) => lo ≤ hi ∧ ∀ n, lo ≤ n ∧ n ≤ hi ↔ n ≤ ticks ∧ hit n := by
  unfold slideContactTicks at ok
  split at ok <;> try contradiction
  rename_i valid
  have spec := a.slideDistanceTicks_spec root c slides ticks (fun d => d ≤ c.maxGap*c.maxGap)
    (fun le hit => by simp at hit ⊢; exact Rat.le_trans le hit) ok
  have eq (n : Nat) :
      a.MeetsContact root c (slideFrames slides (slideFraction ticks n)) world ↔
        ∃ d, a.mountOffset root c (slideFrames slides (slideFraction ticks n)) = .ok d ∧
          decide (d.normSq ≤ c.maxGap*c.maxGap) := by
    rw [meetsContact_iff_offset]
    simp [Rat.not_lt.mp valid]
  simp only [eq]
  cases result with
  | none => exact spec
  | some pair => cases pair; exact spec

private def contactThrough (d e : Vector3) (limit u : Rat) (ticks n : Nat) : Option Rat :=
  let t := min u (slideFraction ticks n)
  if (d.lerp e t).normSq ≤ limit then some t else none

/-- First tick by which contact has occurred, even if it ended between ticks.
The returned fraction witnesses contact in that tick and need not be the
entry time. Initial contact belongs to tick zero. Later ticks include their
right endpoint only. A zero-duration slide tests only its starting pose. -/
def firstSlideContact (ticks : Nat) : Except (ContactIssue I S) (Option (Nat × Rat)) :=
  if c.maxGap < 0 then .error (.negativeLimit c.maxGap) else
  match a.mountOffset root c (slideFrames slides 0) with
  | .error err => .error err
  | .ok d =>
    match a.mountOffset root c (slideFrames slides 1) with
    | .error err => .error err
    | .ok e =>
      .ok (Threshold.findWith? (contactThrough d e (c.maxGap*c.maxGap)
        (d.closestFraction e) ticks) ticks)

/-- The reported fraction witnesses contact by the earliest possible tick.
A successful search returning `none` rules out contact throughout the slide. -/
theorem firstSlideContact_spec (ticks : Nat) {result : Option (Nat × Rat)}
    (ok : a.firstSlideContact root c slides ticks = .ok result) (world : Rigid3) :
    let hit := fun n t => 0 ≤ t ∧ t ≤ slideFraction ticks n ∧
      a.MeetsContact root c (slideFrames slides t) world
    match result with
    | none => ∀ n, n ≤ ticks → ¬ ∃ t, hit n t
    | some (n,t) => hit n t ∧ n ≤ ticks ∧ ∀ k, (∃ u, hit k u) → n ≤ k := by
  unfold firstSlideContact at ok
  split at ok <;> try contradiction
  rename_i valid
  split at ok <;> try contradiction
  rename_i d first
  split at ok <;> try contradiction
  rename_i e last
  cases ok
  let hit := fun n t => 0 ≤ t ∧ t ≤ slideFraction ticks n ∧
    a.MeetsContact root c (slideFrames slides t) world
  let run := contactThrough d e (c.maxGap*c.maxGap) (d.closestFraction e) ticks
  have correct (n : Nat) : match run n with
      | none => ∀ u, ¬ hit n u
      | some u => hit n u := by
    obtain ⟨lo,hi,best⟩ := d.closestPrefix_spec e
      (slideFraction_bounds ticks n).1 (slideFraction_bounds ticks n).2
    have eq (u : Rat) := a.mountOffset_contact root c
      (a.mountOffset_slide root c slides first last u) world
    by_cases bound : (d.lerp e (min (d.closestFraction e) (slideFraction ticks n))).normSq ≤
        c.maxGap*c.maxGap
    · simp only [run,contactThrough,hit,eq,ite_eq_left bound]
      exact ⟨lo,hi,Rat.not_lt.mp valid,bound⟩
    · simp only [run,contactThrough,hit,eq,ite_eq_right bound]
      rintro u ⟨l,h,_,le⟩
      exact bound (Rat.le_trans (best u l h) le)
  have mono : ∀ {i j t}, hit i t → i ≤ j → hit j t := by
    rintro i j t ⟨l,h,yes⟩ le
    exact ⟨l,Rat.le_trans h (slideFraction_mono ticks le),yes⟩
  have spec := Threshold.findWith_valid run ticks hit (fun n => by
    have h := correct n
    cases hn : run n <;> rw [hn] at h <;> exact h) mono
  split <;> rename_i h _ <;> unfold run at spec <;> rw [h] at spec <;> exact spec

/-- No contact at the preceding boundary can be counted in this tick. -/
theorem firstSlideContact_boundary (ticks : Nat) {n : Nat} {t : Rat}
    (ok : a.firstSlideContact root c slides ticks = .ok (some (n,t))) :
    (n = 0 ∧ t = 0) ∨
      (0 < n ∧ slideFraction ticks (n-1) < t ∧ t ≤ slideFraction ticks n) := by
  obtain ⟨⟨lo,hi,yes⟩,_,earliest⟩ := a.firstSlideContact_spec root c slides ticks ok {}
  by_cases zero : n = 0
  · subst n
    simp [slideFraction] at hi
    exact .inl ⟨rfl,Rat.le_antisymm hi lo⟩
  · refine .inr ⟨by omega,Rat.not_le.mp (fun le => ?_),hi⟩
    have := earliest (n-1) ⟨t,lo,le,yes⟩
    omega

end Assembly
end Gamelib
