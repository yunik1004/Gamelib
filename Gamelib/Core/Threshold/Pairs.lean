import Gamelib.Core.Threshold.Basic
import Gamelib.Core.Threshold.Changes

namespace Gamelib.Threshold

section Pairs
variable (passes : Nat → Nat → Bool)

private def required (cap x : Nat) :=
  (find? (passes x) cap).getD (cap+1)

private def pairsThrough (maxX maxY : Nat) : List (Nat × Nat) :=
  (changePoints (required passes maxY) maxX).filter (fun p => p.2 ≤ maxY)

variable (mono : ∀ {x y a b}, x ≤ a → y ≤ b → passes x y → passes a b)

include mono in
private theorem required_le (cap x y : Nat) (bound : y ≤ cap) :
    required passes cap x ≤ y ↔ passes x y := by
  have spec := find_spec (passes x) (fun k => passes x k) (fun _ => Iff.rfl)
    (fun h le => mono (Nat.le_refl _) le h) cap
  unfold required
  cases h : find? (passes x) cap <;> rw [h] at spec
  · exact iff_of_false (by simp; omega) (spec y bound)
  · exact ⟨fun le => mono (Nat.le_refl _) le spec.1,spec.2.2 y⟩

include mono in
private theorem required_anti (cap : Nat) {x a : Nat} (le : x ≤ a) :
    required passes cap a ≤ required passes cap x := by
  by_cases bound : required passes cap x ≤ cap
  · exact (required_le passes mono cap a _ bound).mpr
      (mono le (Nat.le_refl _) ((required_le passes mono cap x _ bound).mp (Nat.le_refl _)))
  have upper : required passes cap a ≤ cap+1 := by
    have spec := find_spec (passes a) (fun k => passes a k) (fun _ => Iff.rfl)
      (fun h le => mono (Nat.le_refl _) le h) cap
    unfold required
    cases h : find? (passes a) cap <;> rw [h] at spec
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le spec.2.1
  omega

include mono in
private theorem pairsThrough_spec (maxX maxY : Nat) :
    (pairsThrough passes maxX maxY).Pairwise (fun p q => p.1 < q.1) ∧
    ∀ x y, (x,y) ∈ pairsThrough passes maxX maxY ↔
      x ≤ maxX ∧ y ≤ maxY ∧ passes x y ∧
      ∀ a b, a ≤ x → b ≤ y → passes a b → a = x ∧ b = y := by
  have anti := @required_anti passes mono maxY
  obtain ⟨sorted,mem⟩ := changePoints_spec (required passes maxY) (by
    intro a b k lo hi same
    exact Nat.le_antisymm (anti lo) (same.symm ▸ anti hi)) maxX
  refine ⟨sorted.filter _,?_⟩
  intro x y
  simp only [pairsThrough,List.mem_filter,mem,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx,eq,change⟩,hy⟩
    refine ⟨hx,hy,(required_le passes mono maxY x y hy).mp ?_,?_⟩
    · omega
    intro a b ax by' ok
    have low := (required_le passes mono maxY a b (by omega)).mpr ok
    have rel := anti ax
    by_cases e : a = x
    · exact ⟨e,by omega⟩
    have before := anti (show a ≤ x-1 by omega)
    have after := anti (Nat.sub_le x 1)
    omega
  · rintro ⟨hx,hy,ok,minimal⟩
    have low := (required_le passes mono maxY x y hy).mpr ok
    have eq := (minimal x _ (Nat.le_refl _) low
      ((required_le passes mono maxY x _ (by omega)).mp (Nat.le_refl _))).2
    refine ⟨⟨hx,eq.symm,?_⟩,hy⟩
    by_cases zero : x = 0
    · exact Or.inl zero
    right
    intro same
    have e := (minimal (x-1) y (Nat.sub_le _ _) (Nat.le_refl _)
      ((required_le passes mono maxY _ y hy).mp (by omega))).1
    omega

/-- For an upward-closed test in both coordinates, return every minimal passing
pair within the inclusive bounds. Search the second coordinate by binary search
and skip intervals of the first coordinate with the same minimum. -/
def minimalPairs (maxX maxY : Nat) : List (Nat × Nat) :=
  pairsThrough passes (probeUpper (fun x => passes x 0) maxX) maxY

include mono in
theorem minimalPairs_spec (maxX maxY : Nat) :
    (minimalPairs passes maxX maxY).Pairwise (fun p q => p.1 < q.1) ∧
    ∀ x y, (x,y) ∈ minimalPairs passes maxX maxY ↔
      x ≤ maxX ∧ y ≤ maxY ∧ passes x y ∧
      ∀ a b, a ≤ x → b ≤ y → passes a b → a = x ∧ b = y := by
  obtain ⟨le,bound⟩ := probeUpper_spec (fun x => passes x 0) maxX
  obtain ⟨sorted,mem⟩ := pairsThrough_spec passes mono (probeUpper (fun x => passes x 0) maxX) maxY
  refine ⟨sorted,?_⟩
  intro x y
  rw [minimalPairs,mem]
  constructor
  · exact fun h => ⟨Nat.le_trans h.1 le,h.2⟩
  · intro h
    refine ⟨?_,h.2⟩
    rcases bound with eq|hit
    · exact eq.symm ▸ h.1
    · apply Nat.le_of_not_lt
      intro lt
      exact (Nat.ne_of_lt lt) (h.2.2.2 _ 0 (Nat.le_of_lt lt) (Nat.zero_le _) hit).1

/-- Restrict the second coordinate to [minY, maxY]. Probe at minY first to
avoid testing long horizons when a short one already attains that bound. -/
def minimalPairsFrom (minY maxX maxY : Nat) : List (Nat × Nat) :=
  if minY ≤ maxY then
    (minimalPairs (fun x y => passes x (minY+y)) maxX (maxY-minY)).map
      (fun p => (p.1,minY+p.2))
  else []

include mono in
theorem minimalPairsFrom_spec (minY maxX maxY : Nat) :
    (minimalPairsFrom passes minY maxX maxY).Pairwise (fun p q => p.1 < q.1) ∧
    ∀ x y, (x,y) ∈ minimalPairsFrom passes minY maxX maxY ↔
      x ≤ maxX ∧ minY ≤ y ∧ y ≤ maxY ∧ passes x y ∧
      ∀ a b, a ≤ x → minY ≤ b → b ≤ y → passes a b → a = x ∧ b = y := by
  unfold minimalPairsFrom
  split
  · obtain ⟨order,mem⟩ := minimalPairs_spec (fun x y => passes x (minY+y))
      (fun hx hy => mono hx (Nat.add_le_add_left hy minY)) maxX (maxY-minY)
    refine ⟨List.pairwise_map.mpr order,?_⟩
    intro x y
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩,m,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨ax,by',hit,minimal⟩ := (mem a b).mp m
      refine ⟨ax,by omega,by omega,hit,?_⟩
      intro i j le lo hi ok
      obtain ⟨rfl,e⟩ := minimal i (j-minY) le (by omega) (by rwa [Nat.add_sub_of_le lo])
      exact ⟨rfl,by omega⟩
    · rintro ⟨hx,lo,hi,hit,minimal⟩
      refine ⟨(x,y-minY),(mem _ _).mpr ⟨hx,by omega,by rwa [Nat.add_sub_of_le lo],?_⟩,
        by simp [Nat.add_sub_of_le lo]⟩
      intro a b ax by' ok
      obtain ⟨rfl,e⟩ := minimal a (minY+b) ax (by omega) (by omega) ok
      exact ⟨rfl,by omega⟩
  · refine ⟨by simp,fun x y => ⟨by simp,?_⟩⟩
    rintro ⟨_,lo,hi,_⟩
    omega

end Pairs

end Gamelib.Threshold
