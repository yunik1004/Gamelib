namespace Gamelib

/-- A decision and its score. A missing choice represents stopping. -/
structure PolicyValue (A : Type) where
  choice : Option A
  value : Rat
  deriving Repr, DecidableEq

end Gamelib
