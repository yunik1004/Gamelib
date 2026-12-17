import Gamelib.Interaction.BufferTuning
import Gamelib.Logic.Bands.Indexed

/-! Fit input buffer settings for recordings with many distinct actions. -/

namespace Gamelib.InputBuffer.Bounds

variable {A L : Type} [DecidableEq A] [Hashable A] (profiles : List (L × Bounds A))

local instance : Hashable (Setting A) where
  hash
    | .capacity => 0
    | .lifetime a => mixHash 1 (hash a)

/-- Group limits by action and cache the nearest permitted lifetimes. Actions
absent from all profiles keep their original lifetimes. Conflicts retain the
setting and recording order of `tune`, including both original labels. -/
def tuneIndexed (times : A → Nat) (size : Nat) :
    Except (Setting A × Band L × Band L) ((A → Nat) × Nat) :=
  let target : Setting A → Nat
    | .capacity => size
    | .lifetime a => times a
  (Band.fitIndexed (constraints profiles) target).map fun values =>
    (fun a => values (.lifetime a),values .capacity)

/-- Indexed fitting preserves the complete result, including the function on
actions with no restrictions. Rewrite with this equality to apply `tune_spec`. -/
@[simp] theorem tuneIndexed_eq (times : A → Nat) (size : Nat) :
    tuneIndexed profiles times size = tune profiles times size := by
  simp only [tuneIndexed, Band.fitIndexed_eq, tune]
  rfl

end Gamelib.InputBuffer.Bounds
