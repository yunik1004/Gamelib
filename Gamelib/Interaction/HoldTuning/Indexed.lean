import Gamelib.Interaction.HoldTuning
import Gamelib.Logic.Bands.Indexed

/-! Fit hold timing across many keys and reuse the selected values. -/

namespace Gamelib.Hold

variable {K Id : Type} [DecidableEq K] [Hashable K] (config : K → Hold)
  (field : Field) (trials : List (Trial K Id))

/-- Use a hash table to fit the nearest delay or repeat period per key.
Keys without trials keep their settings. Disabled repeats stay disabled.
Conflicts follow the same key and trial order as `tune`. -/
def tuneIndexed : Except (K × Band Id × Band Id) (K → Hold) :=
  (Band.fitIndexed (constraints config field trials) (fun k => field.value (config k))).map
    fun values k => field.set (config k) (values k)

/-- Rewrite the indexed result to apply `tune_spec`. -/
@[simp] theorem tuneIndexed_eq : tuneIndexed config field trials = tune config field trials := by
  simp only [tuneIndexed, Band.fitIndexed_eq, tune]

end Gamelib.Hold
