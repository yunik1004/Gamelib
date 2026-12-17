import Gamelib.Interaction.Controls
import Gamelib.Simulation.Dynamics.Basic

namespace Gamelib

namespace Binding
variable {C K A S E : Type}

/-- Resolve each input in the context of the current game state. -/
def controller (b : Binding C K A) (game : System S A E) (context : S → C) :
    System S K E where
  initial := game.initial
  step s k := (b.resolve (context s) k).bind (game.step s)

theorem direct_controller (game : System S A E) (context : S → C) :
    direct.controller game context = game := rfl

end Binding

end Gamelib
