import Gamelib.Time.Schedule.Window

/-! Find the earliest maximum or the first strict excess in a half-open window.
A bound on the score over each subinterval lets the search skip whole ranges. -/

namespace Gamelib.Window

private def scan (score : Nat → Nat) (best : Nat × Nat) (a : Nat) : Nat → Nat × Nat
  | 0 => best
  | n+1 =>
    let v := score a
    scan score (if best.2 < v then (a,v) else best) (a+1) n

private theorem scan_spec (score : Nat → Nat) (best : Nat × Nat)
    (valid : best.2 = score best.1) (a n : Nat) :
    let r := scan score best a n
    r.2 = score r.1 ∧ best.2 ≤ r.2 ∧ ∀ t ∈ List.range' a n, score t ≤ r.2 := by
  induction n generalizing a best with
  | zero => simp [scan, valid]
  | succ n ih =>
    simp only [scan, List.mem_range'_1] at *
    split
    · rename_i higher
      have h := ih (a,score a) rfl (a+1)
      refine ⟨h.1, Nat.le_trans (Nat.le_of_lt higher) h.2.1, ?_⟩
      intro t inside
      by_cases eq : t = a
      · subst t; exact h.2.1
      · exact h.2.2 t (by omega)
    · rename_i lower
      have h := ih best valid (a+1)
      refine ⟨h.1, h.2.1, ?_⟩
      intro t inside
      by_cases eq : t = a
      · subst t; exact Nat.le_trans (Nat.le_of_not_gt lower) h.2.1
      · exact h.2.2 t (by omega)

private theorem scan_split (score : Nat → Nat) (best : Nat × Nat) (a n m : Nat) :
    scan score best a (n+m) = scan score (scan score best a n) (a+n) m := by
  induction n generalizing a best with
  | zero => simp [scan]
  | succ n ih =>
    rw [Nat.succ_add, scan, scan, ih, show a+1+n = a+(n+1) by omega]

private theorem scan_skip (score : Nat → Nat) (best : Nat × Nat) (a n : Nat)
    (safe : ∀ t, a ≤ t → t < a+n → score t ≤ best.2) : scan score best a n = best := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [scan, ite_eq_right (Nat.not_lt.mpr (safe a (Nat.le_refl _) (by omega)))]
    exact ih _ fun t lo hi => safe t (by omega) (by omega)

-- If the scan must beat both initial scores, their timestamps cannot affect ties.
private theorem scan_forget (score : Nat → Nat) (t : Nat) (a n : Nat) (x y : Nat × Nat)
    (lo : a ≤ t) (hi : t < a+n) (hx : x.2 < score t) (hy : y.2 < score t) :
    scan score x a n = scan score y a n := by
  induction n generalizing a x y with
  | zero => omega
  | succ n ih =>
    rw [scan, scan]
    by_cases high : score t ≤ score a
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have lt : a < t := by
      by_cases eq : a = t
      · subst t; exact False.elim (high (Nat.le_refl _))
      · omega
    apply ih (a+1) _ _ lt (by omega)
    · split <;> omega
    · split <;> omega

-- A probe can raise the rejection threshold, but an equal earlier score must still win.
private def seed (score : Nat → Nat) (best : Nat × Nat) (a n : Nat) :=
  let v := max (score (a+n/2)) (score (a+n-1))
  if best.2 < v then (best.1,v-1) else best

private theorem seed_eq (score : Nat → Nat) (best : Nat × Nat) (a n : Nat) (pos : 0 < n) :
    scan score (seed score best a n) a n = scan score best a n := by
  unfold seed
  dsimp only
  split
  · by_cases left : score (a+n-1) ≤ score (a+n/2)
    · exact scan_forget score (a+n/2) a n _ _ (by omega) (by omega) (by simp only; omega) (by omega)
    · exact scan_forget score (a+n-1) a n _ _ (by omega) (by omega) (by simp only; omega) (by omega)
  · rfl

-- Small leaves use the direct scan to avoid computing a bound at every tick.
private def prune (score : Nat → Nat) (cap : Nat → Nat → Nat) (best : Nat × Nat) (a n : Nat) :=
  if n ≤ 8 then scan score best a n
  else if cap a (a+n) ≤ best.2 then best
  else
    let mid := n/2
    let left := prune score cap (seed score best a n) a mid
    prune score cap left (a+mid) (n-mid)
termination_by n
decreasing_by all_goals omega

private theorem prune_eq (score : Nat → Nat) (cap : Nat → Nat → Nat)
    (bound : ∀ a b t, a ≤ t → t < b → score t ≤ cap a b)
    (best : Nat × Nat) (a n : Nat) :
    prune score cap best a n = scan score best a n := by
  rw [prune]
  split
  · rfl
  split
  · rename_i small
    exact (scan_skip score best a n fun t lo hi => Nat.le_trans (bound a _ t lo hi) small).symm
  · dsimp only
    rw [prune_eq score cap bound _ a (n/2), prune_eq score cap bound _ (a+n/2) (n-n/2),
      ← scan_split, Nat.add_sub_of_le (by omega), seed_eq score best a n (by omega)]
termination_by n
decreasing_by all_goals omega

private theorem scan_first (score : Nat → Nat) (best : Nat × Nat) (a n : Nat)
    (before : best.1 < a) (valid : best.2 = score best.1) :
    let r := scan score best a n
    best.1 ≤ r.1 ∧ r.1 < a+n ∧ (r.2 = best.2 → r.1 = best.1) ∧
      ∀ t, a ≤ t → t < a+n → score t = r.2 → r.1 ≤ t := by
  induction n generalizing a best with
  | zero => simp [scan, before]; intros; omega
  | succ n ih =>
    simp only [scan]
    split
    · rename_i higher
      have h := ih (a,score a) (a+1) (Nat.lt_succ_self _) rfl
      have le := (scan_spec score (a,score a) rfl (a+1) n).2.1
      simp only at h le
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro t lo hi hit
      by_cases eq : t = a
      · subst t; have := h.2.2.1 hit.symm; omega
      · exact h.2.2.2 t (by omega) (by omega) hit
    · rename_i lower
      have h := ih best (a+1) (by omega) valid
      have le := (scan_spec score best valid (a+1) n).2.1
      refine ⟨h.1, by omega, h.2.2.1, ?_⟩
      intro t lo hi hit
      by_cases eq : t = a
      · subst t; have := h.2.2.1 (by omega); omega
      · exact h.2.2.2 t (by omega) (by omega) hit

variable (span : Window) (score : Nat → Nat) (cap : Nat → Nat → Nat)
  (bound : ∀ a b t, a ≤ t → t < b → score t ≤ cap a b)

/-- Search `count` ticks from `start`, retaining the incumbent on ties.
A count of zero leaves the incumbent unchanged. -/
def improvePeak (_bound : ∀ a b t, a ≤ t → t < b → score t ≤ cap a b)
    (best : Nat × Nat) (start count : Nat) : Nat × Nat :=
  prune score cap best start count

theorem improvePeak_spec (best : Nat × Nat) (valid : best.2 = score best.1) (start count : Nat) :
    let r := improvePeak score cap bound best start count
    r.2 = score r.1 ∧ best.2 ≤ r.2 ∧ ∀ t ∈ List.range' start count, score t ≤ r.2 := by
  unfold improvePeak
  rw [prune_eq score cap bound]
  exact scan_spec score best valid start count

/-- An incumbent that ties or beats every candidate survives even if its
timestamp is later than the search range. -/
theorem improvePeak_eq_self (best : Nat × Nat) (start count : Nat)
    (safe : ∀ t, start ≤ t → t < start+count → score t ≤ best.2) :
    improvePeak score cap bound best start count = best := by
  unfold improvePeak
  rw [prune_eq score cap bound]
  exact scan_skip score best start count safe

/-- Return the earliest tick attaining the maximum and its score.
The bound must cover every tick in each half-open interval `[a,b)`. -/
def peakBy : Nat × Nat :=
  improvePeak score cap bound (span.start,score span.start)
    (span.start+1) (span.stop-(span.start+1))

theorem peakBy_spec :
    let peak := span.peakBy score cap bound
    span.start ≤ peak.1 ∧ peak.1 < span.stop ∧ peak.2 = score peak.1 ∧
      ∀ t, span.start ≤ t → t < span.stop →
        score t ≤ peak.2 ∧ (score t = peak.2 → peak.1 ≤ t) := by
  let best := (span.start,score span.start)
  let n := span.stop-(span.start+1)
  have stop : span.start+1+n = span.stop := Nat.add_sub_of_le span.ordered
  have info := scan_first score best (span.start+1) n (Nat.lt_succ_self _) rfl
  have spec := scan_spec score best rfl (span.start+1) n
  unfold peakBy improvePeak
  rw [prune_eq score cap bound]
  refine ⟨info.1, by simpa only [stop] using info.2.1, spec.1, ?_⟩
  intro t lo hi
  by_cases start : t = span.start
  · subst t
    exact ⟨spec.2.1, fun hit => Nat.le_of_eq (info.2.2.1 hit.symm)⟩
  · exact ⟨spec.2.2 t (List.mem_range'_1.mpr (by omega)), info.2.2.2 t (by omega) (by omega)⟩

/-- Tightening a valid upper bound preserves both the tick and the score. -/
theorem peakBy_eq (other : Nat → Nat → Nat)
    (valid : ∀ a b t, a ≤ t → t < b → score t ≤ other a b) :
    span.peakBy score cap bound = span.peakBy score other valid := by
  unfold peakBy improvePeak
  rw [prune_eq score cap bound,prune_eq score other valid]

/-- Find the first tick with a score strictly above the limit.
Clipping scores at `limit + 1` makes all excesses tie for first place. -/
def firstAbove (limit : Nat) : Option Nat :=
  let peak := span.peakBy (fun t => min (limit+1) (score t))
    (fun a b => min (limit+1) (cap a b)) (fun a b t lo hi => by have := bound a b t lo hi; omega)
  if limit < peak.2 then some peak.1 else none

theorem firstAbove_spec (limit : Nat) :
    match span.firstAbove score cap bound limit with
    | none => ∀ t, span.start ≤ t → t < span.stop → score t ≤ limit
    | some t => span.start ≤ t ∧ t < span.stop ∧ limit < score t ∧
        ∀ u, span.start ≤ u → u < t → score u ≤ limit := by
  obtain ⟨lo,hi,eq,top⟩ := span.peakBy_spec (fun t => min (limit+1) (score t))
    (fun a b => min (limit+1) (cap a b)) (fun a b t lo hi => by have := bound a b t lo hi; omega)
  unfold firstAbove
  dsimp only
  generalize peakEq : peakBy _ _ _ _ = peak at *
  by_cases high : limit < peak.2
  · rw [ite_eq_left high]
    refine ⟨lo,hi,by omega,?_⟩
    intro u inside early
    have := (top u inside (by omega)).2
    omega
  · rw [ite_eq_right high]
    intro t left right
    have := (top t left right).1
    omega

/-- Any two valid bounds give the same first excess or the same clear result. -/
theorem firstAbove_eq (other : Nat → Nat → Nat)
    (valid : ∀ a b t, a ≤ t → t < b → score t ≤ other a b) (limit : Nat) :
    span.firstAbove score cap bound limit = span.firstAbove score other valid limit := by
  unfold firstAbove
  rw [peakBy_eq span _ _ _ (fun a b => min (limit+1) (other a b))
    (fun a b t lo hi => by have := valid a b t lo hi; omega)]

end Gamelib.Window
