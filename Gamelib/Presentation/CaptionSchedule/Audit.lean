import Gamelib.Presentation.CaptionSchedule.Timing

namespace Gamelib.Caption.Panel

/-- A change that no increase in lead or linger can repair. -/
inductive TimingIssue where
  | missing
  | extra
  | booking
  | content
  | startsLate
  | endsEarly
  deriving Repr, DecidableEq

variable {C : Type} [DecidableEq C]

/-- Compare one position, checking identity before the two endpoints. -/
def timingIssue? : Option (Caption C) → Option (Caption C) → Option TimingIssue
  | none, none => none
  | some _, none => some .missing
  | none, some _ => some .extra
  | some x, some y =>
    if y.booking ≠ x.booking then some .booking
    else if y.content ≠ x.content then some .content
    else if x.slot.start < y.slot.start then some .startsLate
    else if y.slot.stop < x.slot.stop then some .endsEarly
    else none

private theorem row_ok (x y : Caption C) :
    timingIssue? (some x) (some y) = none ↔
      y.booking = x.booking ∧ y.content = x.content ∧
        y.slot.start ≤ x.slot.start ∧ x.slot.stop ≤ y.slot.stop := by
  rw [timingIssue?]
  grind

private def scan : List (Caption C) → List (Caption C) → Nat → Nat → Nat →
    Except (Nat × TimingIssue) (Nat × Nat)
  | [], [], _, a, b => .ok (a,b)
  | _ :: _, [], i, _, _ => .error (i,.missing)
  | [], _ :: _, i, _, _ => .error (i,.extra)
  | x :: xs, y :: ys, i, a, b =>
    match timingIssue? (some x) (some y) with
    | some reason => .error (i,reason)
    | none => scan xs ys (i+1) (max a (x.slot.start - y.slot.start))
        (max b (y.slot.stop - x.slot.stop))

/-- Return the least (lead, linger) in ticks for a proposed edit, or the first
irreparable change with its zero-based list index. Empty tracks need (0,0).
Reading time, wrapping and line limits are separate panel checks. -/
def auditTiming (original edited : List (Caption C)) :=
  scan original edited 0 0 0

private theorem scan_spec (xs ys : List (Caption C)) (i a b lead linger : Nat) :
    (match scan xs ys i a b with
     | .error _ => False
     | .ok (l,r) => l ≤ lead ∧ r ≤ linger) ↔
    a ≤ lead ∧ b ≤ linger ∧ Retimed lead linger xs ys := by
  induction xs generalizing ys i a b with
  | nil => cases ys <;> simp [scan,Retimed]
  | cons x xs ih =>
    cases ys with
    | nil => simp [scan,Retimed]
    | cons y ys =>
      rw [scan,Retimed]
      cases hit : timingIssue? (some x) (some y) with
      | none =>
        obtain ⟨id,content,h₁,h₂⟩ := (row_ok x y).mp hit
        simp only [ih,id,content,Within,h₁,h₂,true_and,Nat.max_le,Nat.sub_le_iff_le_add]
        grind
      | some reason =>
        have bad := mt (row_ok x y).mpr (by simp [hit])
        simp only [Within]
        grind

/-- The reported pair characterizes every allowance that accepts this edit. -/
theorem auditTiming_iff (original edited : List (Caption C)) (lead linger : Nat) :
    Retimed lead linger original edited ↔
      match auditTiming original edited with
      | .error _ => False
      | .ok (l,r) => l ≤ lead ∧ r ≤ linger := by
  simpa [auditTiming] using (scan_spec original edited 0 0 0 lead linger).symm

private theorem scan_error (xs ys : List (Caption C)) (i a b pos : Nat) (reason : TimingIssue)
    (bad : scan xs ys i a b = .error (pos,reason)) :
    ∃ j, pos = i + j ∧ timingIssue? xs[j]? ys[j]? = some reason ∧
      ∀ k < j, timingIssue? xs[k]? ys[k]? = none := by
  induction xs generalizing ys i a b with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons y ys => cases bad; exact ⟨0,rfl,rfl,by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil => cases bad; exact ⟨0,rfl,rfl,by simp⟩
    | cons y ys =>
      rw [scan] at bad
      cases h : timingIssue? (some x) (some y) <;> rw [h] at bad
      · obtain ⟨j,eq,fail,earlier⟩ := ih ys (i+1) _ _ bad
        refine ⟨j+1,by omega,fail,?_⟩
        intro k lt
        cases k with
        | zero => exact h
        | succ k => exact earlier k (by omega)
      · cases bad; exact ⟨0,rfl,h,by simp⟩

theorem auditTiming_error {original edited : List (Caption C)} {pos : Nat} {reason : TimingIssue}
    (bad : auditTiming original edited = .error (pos,reason)) :
    timingIssue? original[pos]? edited[pos]? = some reason ∧
    ∀ i < pos, timingIssue? original[i]? edited[i]? = none := by
  obtain ⟨j,eq,hit,prior⟩ := scan_error original edited 0 0 0 pos reason bad
  rw [Nat.zero_add] at eq
  exact eq.symm ▸ And.intro hit prior

end Gamelib.Caption.Panel
