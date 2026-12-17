namespace Gamelib

structure Input (Agent Control Value : Type) where
  actor : Agent
  control : Control
  value : Value
  deriving Repr, DecidableEq

structure Binding (Context InputType Action : Type) where
  resolve : Context → InputType → Option Action

namespace Binding
variable {C A : Type}

/-- Treat an action sequence as direct game input. -/
def direct : Binding C A A := ⟨fun _ => some⟩

end Binding

end Gamelib
