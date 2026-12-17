import Gamelib.Interaction.DoubleTapTuning.Trials
import Gamelib.Logic.Bands.Indexed

/-! Fit double-tap settings for recordings with many distinct keys. -/

namespace Gamelib.DoubleTap

variable {K Id : Type} [DecidableEq K] [Hashable K] (gap : K → Option Nat)
  (trials : List (Trial K Id))

/-- Group trials by key and cache the nearest permitted pairing gaps.
Keys without trials keep their original gaps. If several keys have conflicting
trials, report the pair for the first such key in input order. -/
def tuneIndexed : Except (Trial K Id × Trial K Id) (K → Option Nat) :=
  match Band.fitIndexed (Internal.trialLimits trials) (fun k => latency (gap k)) with
  | .error (_,a,b) => .error (a.output,b.output)
  | .ok values => .ok fun k => gapForLatency (values k)

/-- Indexed fitting preserves the settings and the exact pair of conflicting trials. -/
@[simp] theorem tuneIndexed_eq : tuneIndexed gap trials = tune gap trials := by
  simp only [tuneIndexed, Band.fitIndexed_eq, tune]
  rfl

end Gamelib.DoubleTap
