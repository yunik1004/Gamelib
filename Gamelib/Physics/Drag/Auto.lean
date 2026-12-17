import Gamelib.Physics.Drag
import Gamelib.Core.NatRange

namespace Gamelib.Motion

/-- Try orders from zero and return the first accepted order and velocity.
A zero tolerance requires a zero rate or zero elapsed time. -/
def dampAuto (velocity rate elapsed tolerance : Rat) : Option (Nat × Rat) :=
  if 0 ≤ rate ∧ 0 ≤ elapsed ∧ 0 ≤ tolerance ∧ (0 < tolerance ∨ rate = 0 ∨ elapsed = 0) then
    let cap := if rate = 0 ∨ elapsed = 0 then 0 else
      (((max 1 (rate*elapsed).ceil.toNat : Nat) : Rat) / tolerance).ceil.toNat
    NatRange.findSome? (fun n => (damp velocity rate elapsed tolerance n).map (n, ·)) 0 (cap+1)
  else none

private theorem first_order {f : Nat → Option Rat} {n : Nat} {out : Rat}
    (start count : Nat) (h : NatRange.findSome? (fun i => (f i).map (i, ·)) start count = some (n,out)) :
    f n = some out ∧ ∀ m, start ≤ m → m < n → f m = none := by
  induction count generalizing start with
  | zero => simp [NatRange.findSome?] at h
  | succ k ih =>
    rw [NatRange.findSome?] at h
    cases e : f start with
    | some x =>
      simp [e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨e, fun m lo hi => by omega⟩
    | none =>
      simp only [e, Option.map_none] at h
      obtain ⟨ok, earlier⟩ := ih (start+1) h
      exact ⟨ok, fun m lo hi => if eq : m = start then eq.symm ▸ e else earlier m (by omega) hi⟩

/-- The reported velocity matches the fixed-order calculation. Every lower order failed. -/
theorem dampAuto_first {v r t tol out : Rat} {n : Nat}
    (h : dampAuto v r t tol = some (n,out)) :
    damp v r t tol n = some out ∧ ∀ m < n, damp v r t tol m = none := by
  unfold dampAuto at h
  split at h
  · obtain ⟨ok, earlier⟩ := first_order _ _ h
    exact ⟨ok, fun m => earlier m (Nat.zero_le m)⟩
  · contradiction

/-- Automatic selection succeeds for every nonnegative rate and duration at positive
tolerance. Zero tolerance requires zero exposure. -/
theorem dampAuto_isSome (v r t tol : Rat) :
    (dampAuto v r t tol).isSome ↔ 0 ≤ r ∧ 0 ≤ t ∧ 0 ≤ tol ∧ (0 < tol ∨ r = 0 ∨ t = 0) := by
  unfold dampAuto
  split
  · rename_i ok
    refine iff_of_true ?_ ok
    obtain ⟨hr, ht, nonneg, good⟩ := ok
    dsimp only
    rw [← Option.ne_none_iff_isSome, NatRange.findSome_eq, ← List.range_eq_range', ne_eq,
      List.findSome?_eq_none_iff]
    intro miss
    have bad := miss _ (List.mem_range.mpr (Nat.lt_succ_self _))
    simp only [Option.map_eq_none_iff] at bad
    split at bad
    · rename_i zero
      rcases zero with rfl | rfl
      · rw [damp_zero_rate v t tol _ ht nonneg] at bad
        contradiction
      · rw [damp_zero v r tol _ hr nonneg] at bad
        contradiction
    · rename_i nz
      exact Option.ne_none_iff_isSome.mpr (damp_sufficient hr ht (good.resolve_right nz) (Nat.le_refl _)) bad
  · rename_i bad
    simp [bad]

-- Carry the last term and sum across attempts. The proof below connects this
-- recurrence to the fixed-order implementation used by the specification.
private def scan (v tol : Rat) (k : Nat) (y : Rat) (i : Nat) (term total : Rat) :
    Nat → Option (Nat × Rat)
  | 0 => none
  | fuel+1 =>
    let next := term * y / (i+1 : Nat)
    let tail := next / (1 - y / (i+2 : Nat))
    let lo := (1/(total + tail))^k
    let hi := (1/total)^k
    if hi - lo ≤ 2 * tol then some (i, v * ((lo+hi)/2))
    else scan v tol k y (i+1) next (total + next) fuel

private def autoFast (v r t tol : Rat) : Option (Nat × Rat) :=
  if 0 ≤ r ∧ 0 ≤ t ∧ 0 ≤ tol ∧ (0 < tol ∨ r = 0 ∨ t = 0) then
    if r = 0 ∨ t = 0 then some (0,v)
    else
      let k := max 1 (r*t).ceil.toNat
      scan v tol k (r*t/k) 0 1 1 ((k / tol).ceil.toNat + 1)
  else none

private def partialSum (y : Rat) (n : Nat) : Rat × Rat :=
  n.fold (fun j _ state =>
    let next := state.1 * y / (j+1 : Nat)
    (next, state.2 + next)) (1,1)

private theorem scan_eq (v r t tol : Rat) (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ tol)
    (nr : r ≠ 0) (nt : t ≠ 0) (i count : Nat) :
    let k := max 1 (r*t).ceil.toNat
    let y := r*t/k
    let s := partialSum y i
    NatRange.findSome? (fun n => (damp v r t tol n).map (n, ·)) i count =
      scan v tol k y i s.1 s.2 count := by
  let k := max 1 (r*t).ceil.toNat
  let y := r*t/k
  let state := partialSum y
  induction count generalizing i with
  | zero => rfl
  | succ count ih =>
    let next := (state i).1 * y / (i+1 : Nat)
    let tail := next / (1 - y / (i+2 : Nat))
    let lo := (1/((state i).2 + tail))^k
    let hi := (1/(state i).2)^k
    have bounds : dragBounds (r*t) i = some (lo,hi) := by
      unfold dragBounds
      rw [show guard (0 ≤ r*t) = (some () : Option Unit) by simp [guard, Rat.mul_nonneg hr ht]]
      rfl
    dsimp only
    rw [NatRange.findSome?,scan]
    by_cases pass : hi - lo ≤ 2 * tol
    · have ok := (damp_iff v r t tol _ lo hi i nr nt bounds).mpr ⟨hr,ht,hp,pass,rfl⟩
      rw [ok,ite_eq_left pass]
      rfl
    · have fail : damp v r t tol i = none := by simp [damp,hr,ht,hp,nr,nt,guard,bounds,pass,failure]
      rw [fail,ite_eq_right pass]
      exact ih (i+1)

@[csimp] private theorem auto_eq : dampAuto = autoFast := by
  funext v r t tol
  unfold dampAuto autoFast
  split
  · rename_i ok
    obtain ⟨hr,ht,hp,_⟩ := ok
    by_cases zero : r = 0 ∨ t = 0
    · simp [zero,NatRange.findSome?,damp,guard,hr,ht,hp]
    · rw [ite_eq_right zero, ite_eq_right zero]
      exact scan_eq v r t tol hr ht hp (not_or.mp zero).1 (not_or.mp zero).2 0 _
  · rfl

end Gamelib.Motion
