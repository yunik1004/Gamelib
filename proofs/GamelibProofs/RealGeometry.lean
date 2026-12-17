module

public import Mathlib.Analysis.Real.Sqrt

/-! Real coordinates and Euclidean products for the geometry proofs. -/

namespace Gamelib.RealGeometry
noncomputable section

/-- World coordinates in the same units as the rational pose. -/
public abbrev Point := ℝ × ℝ × ℝ

@[expose] public def dotReal (x y : Point) : ℝ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

/-- Squared Euclidean length of an offset in world space. -/
@[expose] public def lengthSq (x : Point) := dotReal x x

end
end Gamelib.RealGeometry
