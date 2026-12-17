import Gamelib.Time.Spacetime.Order
import Gamelib.Time.Order
import Gamelib.Core.History
import Gamelib.Interaction.DoubleTapTuning

/-! Merge key tracks in stable time order and compare the replay with expected events. -/

namespace Gamelib.DoubleTap

/-- One key's groups on a common clock, with an optional start offset. -/
structure KeyTrack (K Id : Type) where
  key : K
  groups : List (Group Id)
  start : Nat := 0
  durations : Id → Group.Durations := fun _ => ⟨0,0⟩

namespace KeyTrack
variable {K Id : Type}

inductive Issue (K Id : Type) where
  | duplicate (key : K)
  | invalid (key : K) (stroke : Group.Stroke Id) (reason : Group.Issue)
  deriving Repr, DecidableEq

abbrev Raw (K : Type) := Timeline Nat (Hold.Input K)

def trials (tracks : List (KeyTrack K Id)) :=
  tracks.flatMap fun t => Group.trialsFor t.key t.groups

/-- Stable chronological order. Equal timestamps retain track and input order. -/
def chronological (raw : Raw K) := TimeOrder.sort Timed.atTime raw

theorem ordered (raw : Raw K) :
    (chronological raw).Pairwise fun a b => a.atTime ≤ b.atTime :=
  Timed.sort_ordered raw

theorem permutation (raw : Raw K) : (chronological raw).Perm raw :=
  List.mergeSort_perm _ _

theorem preserves_order {part raw : Raw K} (sub : part.Sublist raw)
    (sorted : part.Pairwise fun a b => a.atTime ≤ b.atTime) :
    part.Sublist (chronological raw) := by
  apply List.sublist_mergeSort _ _ _ sub
  · simp; intros; omega
  · simp; intros; omega
  · simpa using sorted

variable [DecidableEq K] (config : K → Hold) (gap : K → Option Nat)

namespace Internal

def gather (seen : List K) : List (KeyTrack K Id) → Except (Issue K Id) (Raw K)
  | [] => .ok []
  | t :: ts =>
    if t.key ∈ seen then .error (.duplicate t.key)
    else match Group.recording config gap t.key t.durations t.groups t.start with
    | .error (s,why) => .error (.invalid t.key s why)
    | .ok raw => (gather (t.key :: seen) ts).map (raw ++ ·)

private def gatherRev (seen : List K) (rev : Raw K) :
    List (KeyTrack K Id) → Except (Issue K Id) (Raw K)
  | [] => .ok rev.reverse
  | t :: ts =>
    if t.key ∈ seen then .error (.duplicate t.key)
    else match Group.recording config gap t.key t.durations t.groups t.start with
    | .error (s,why) => .error (.invalid t.key s why)
    | .ok raw => gatherRev (t.key :: seen) (raw.reverseAux rev) ts

private theorem gatherRev_eq (seen : List K) (rev : Raw K) (ts : List (KeyTrack K Id)) :
    gatherRev config gap seen rev ts = (gather config gap seen ts).map (rev.reverse ++ ·) := by
  induction ts generalizing seen rev with
  | nil => simp [gatherRev,gather,Except.map]
  | cons t ts ih =>
    rw [gatherRev,gather]
    split
    · rfl
    split
    · rfl
    rw [ih]
    cases gather config gap (t.key :: seen) ts <;> simp [Except.map,List.reverseAux_eq]

private def gatherTR (seen : List K) (ts : List (KeyTrack K Id)) :=
  gatherRev config gap seen [] ts

@[csimp] private theorem gather_eq : @gather = @gatherTR := by
  funext K Id dec cfg gaps seen ts
  rw [gatherTR,gatherRev_eq]
  cases gather cfg gaps seen ts <;> rfl

end Internal

open KeyTrack.Internal (gather)

variable (tracks : List (KeyTrack K Id))

/-- Validate tracks in declaration order and keep each track's final tick. -/
def combine := (gather config gap [] tracks).map chronological

theorem combine_ordered {raw : Raw K} (ok : combine config gap tracks = .ok raw) :
    raw.Pairwise fun a b => a.atTime ≤ b.atTime := by
  unfold combine at ok
  cases h : gather config gap [] tracks <;> rw [h] at ok <;> cases ok
  exact ordered _

/-- Replay all keys together. A validated recording always has a result. -/
def play : Except (Issue K Id) (Change (State K) (Output K)) :=
  match h : combine config gap tracks with
  | .error e => .error e
  | .ok raw => .ok (((system config gap).replay raw).get
      (replay_ordered config gap raw (combine_ordered config gap tracks h)))

theorem play_spec {out : Change (State K) (Output K)} :
    play config gap tracks = .ok out ↔
      ∃ raw, combine config gap tracks = .ok raw ∧ (system config gap).replay raw = some out := by
  unfold play
  split
  · simp_all
  · rename_i raw h
    have valid := replay_ordered config gap raw (combine_ordered config gap tracks h)
    simp [h]
    constructor
    · intro eq
      exact (Option.some_get valid).symm.trans (congrArg some eq)
    · intro eq
      exact Option.some.inj ((Option.some_get valid).trans eq)

/-- Compare the complete event stream, including order within each tick. -/
def compare (expected : List (Output K)) :=
  (play config gap tracks).map fun out => TraceDiff.find expected out.signals

theorem compare_iff (expected : List (Output K)) :
    compare config gap tracks expected = .ok none ↔
      ∃ raw out, combine config gap tracks = .ok raw ∧
        (system config gap).replay raw = some out ∧ out.signals = expected := by
  have eq : (∃ raw out, combine config gap tracks = .ok raw ∧
        (system config gap).replay raw = some out ∧ out.signals = expected) ↔
      ∃ out, play config gap tracks = .ok out ∧ out.signals = expected := by
    simp only [play_spec]
    constructor
    · rintro ⟨raw,out,h,r,e⟩
      exact ⟨out,⟨raw,h,r⟩,e⟩
    · rintro ⟨out,⟨raw,h,r⟩,e⟩
      exact ⟨raw,out,h,r,e⟩
  rw [eq]
  unfold compare
  cases play config gap tracks <;> simp [Except.map,TraceDiff.find_none_iff]
  exact eq_comm

/-- Compare each key to its own forecast. Ignore ordering between different
keys at the same tick. Report the first failing track in declaration order. -/
def audit :=
  (play config gap tracks).map fun out =>
    tracks.findSome? fun t =>
      let expected := Group.forecast t.key (latency (gap t.key)) t.start t.groups
      let actual := out.signals.filter fun e => e.event.1 == t.key
      (TraceDiff.find expected.signals actual).map (t.key,·)

theorem audit_iff :
    audit config gap tracks = .ok none ↔
      ∃ out, play config gap tracks = .ok out ∧
        ∀ t ∈ tracks, (Group.forecast t.key (latency (gap t.key)) t.start t.groups).signals =
          out.signals.filter fun e => e.event.1 == t.key := by
  unfold audit
  cases play config gap tracks <;>
    simp [Except.map,List.findSome?_eq_none_iff,TraceDiff.find_none_iff]

private theorem gather_iff (seen : List K) :
    (∃ raw, gather config gap seen tracks = .ok raw) ↔
      (tracks.map KeyTrack.key).Nodup ∧
      ∀ t ∈ tracks, t.key ∉ seen ∧
        ∃ xs, Group.recording config gap t.key t.durations t.groups t.start = .ok xs := by
  induction tracks generalizing seen with
  | nil => simp [gather]
  | cons t ts ih =>
    rw [gather]
    by_cases dup : t.key ∈ seen
    · simp [dup]
    rw [ite_eq_right dup]
    cases rec : Group.recording config gap t.key t.durations t.groups t.start with
    | error err => cases err; simp [rec]
    | ok xs =>
      have next := ih (t.key :: seen)
      cases h : gather config gap (t.key :: seen) ts <;> rw [h] at next <;>
        simp [Except.map,rec,dup,List.mem_map] at next ⊢ <;> grind

/-- A joint replay exists exactly when keys are distinct and every track
can produce its own input recording. -/
theorem combine_iff :
    (∃ raw, combine config gap tracks = .ok raw) ↔
      (tracks.map KeyTrack.key).Nodup ∧
      ∀ t ∈ tracks, ∃ xs, Group.recording config gap t.key t.durations t.groups t.start = .ok xs := by
  have spec := gather_iff config gap tracks []
  unfold combine
  cases h : gather config gap [] tracks <;> rw [h] at spec <;> simpa [Except.map] using spec

end KeyTrack
end Gamelib.DoubleTap
