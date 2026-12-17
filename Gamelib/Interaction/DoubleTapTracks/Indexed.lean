import Gamelib.Interaction.DoubleTapTracks.Fit
import Gamelib.Interaction.DoubleTapTuning.Indexed
import Std.Data.HashSet

/-! Fit simultaneous double-tap tracks with a hash index for key membership and timing. -/

namespace Gamelib.DoubleTap.KeyTrack

variable {K Id : Type} [DecidableEq K] [Hashable K] (config : K → Hold) (gap : K → Option Nat)
  (tracks : List (KeyTrack K Id)) (extra : List (Trial K Id))

private def checkTracks (seen : Std.HashSet K) : List (KeyTrack K Id) → Except (Issue K Id) Unit
  | [] => .ok ()
  | t :: ts =>
    if seen.contains t.key then .error (.duplicate t.key)
    else match Group.recording config gap t.key t.durations t.groups t.start with
    | .error (s,why) => .error (.invalid t.key s why)
    | .ok _ => checkTracks (seen.insert t.key) ts

private theorem checkTracks_eq (keys : List K) (seen : Std.HashSet K)
    (mem : ∀ k, seen.contains k ↔ k ∈ keys) :
    checkTracks config gap seen tracks = (Internal.gather config gap keys tracks).map fun _ => () := by
  induction tracks generalizing keys seen with
  | nil => rfl
  | cons t ts ih =>
    simp only [checkTracks, Internal.gather, mem]
    split
    · rfl
    cases Group.recording config gap t.key t.durations t.groups t.start with
    | error e => cases e; rfl
    | ok raw =>
      dsimp only
      rw [ih (t.key :: keys) _ (by
        intro k
        simp [Std.HashSet.contains_insert, mem]
        rw [eq_comm])]
      cases Internal.gather config gap (t.key :: keys) ts <;> rfl

/-- Fit gaps with a hash index, then check each track without merging timelines.
Trial conflicts take priority. Each track checks for a duplicate key before
checking its strokes, in the same order as `fit`. -/
def fitIndexed : Except (FitIssue K Id) (K → Option Nat) :=
  match tuneIndexed gap (trials tracks ++ extra) with
  | .error (a,b) => .error (.conflict a b)
  | .ok next =>
    match checkTracks config next ∅ tracks with
    | .error issue => .error (.recording issue)
    | .ok _ => .ok next

/-- Indexed fitting preserves both the selected gap function and the first error. -/
@[simp] theorem fitIndexed_eq : fitIndexed config gap tracks extra = fit config gap tracks extra := by
  unfold fitIndexed fit
  rw [tuneIndexed_eq]
  cases eq : tune gap (trials tracks ++ extra) with
  | error e => cases e; rfl
  | ok next =>
    dsimp only
    have spec := tune_spec gap (trials tracks ++ extra)
    rw [eq] at spec
    rw [checkTracks_eq config next tracks [] _ (by simp),
      audit_eq_of_fits config next tracks (fun r m => spec.1 r (List.mem_append_left _ m))]
    unfold combine
    cases Internal.gather config next [] tracks <;> rfl

end Gamelib.DoubleTap.KeyTrack
