namespace Gamelib.InputCue

/-- Same-key timing in ticks. Recovery starts at release, gap at key-down. -/
structure Timing where
  hold : Nat := 0
  recovery : Nat := 0
  gap : Nat := 0
  deriving Repr, DecidableEq

def Timing.spacing (r : Timing) := max r.gap (r.hold + r.recovery)

end Gamelib.InputCue
