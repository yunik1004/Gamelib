/-! Eight directions shared by stick input and spatial focus navigation. -/

namespace Gamelib.Analog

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

end Gamelib.Analog
