import Gamelib.Time.Schedule.Booking
import Gamelib.Core.BudgetIndex

/-! Identify voice requests and query recorded playback frames. -/

namespace Gamelib

/-- A pool of interchangeable voices. Higher scores take precedence. -/
structure VoicePool (Task : Type) where
  limit : Nat
  priority : Task → Nat

namespace VoicePool

/-- A repeated clip gets a new identity at each zero-based booking index. -/
structure Voice (T : Type) where
  index : Nat
  task : T
  slot : Window
  deriving Repr, DecidableEq

-- Keep classical voice membership in existing playback proofs when Classical is open.
attribute [instance 1] instDecidableEqVoice

structure Frame (T : Type) where
  tick : Nat
  playing : List (Voice T)
  lost : List (Voice T)
  deriving Repr, DecidableEq

variable {I T : Type}

def Frame.started (f : Frame T) := f.playing.filter fun v => v.slot.start == f.tick
def Frame.rejected (f : Frame T) := f.lost.filter fun v => v.slot.start == f.tick
def Frame.interrupted (f : Frame T) := f.lost.filter fun v => v.slot.start < f.tick

variable [DecidableEq I] (bus : I) (bookings : List (Booking I T))

def requests : List (Voice T) :=
  (bookings.zipIdx.filter fun x => x.1.owner == bus).map fun (b,i) => ⟨i,b.task,b.slot⟩

theorem requests_nodup : (requests bus bookings).Nodup := by
  have nd : (bookings.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  rw [List.Nodup,List.pairwise_map] at nd
  unfold requests
  rw [List.Nodup,List.pairwise_map]
  exact (nd.filter _).imp fun h eq => h (congrArg Voice.index eq)

/-- Query a previously computed trace after starts and expirations at the given tick. -/
def snapshot (trace : List (Frame T)) (tick : Nat) :=
  let f := trace.findRev? fun x => x.tick ≤ tick
  (f.map Frame.playing).getD [] |>.filter fun v => v.slot.active tick

/-- Cache a trace for repeated queries in any tick order. -/
structure PlaybackIndex (T : Type) where
  private mk ::
  private frames : BudgetIndex (Frame T)

/-- Give later list entries precedence, including when several frames share a tick. -/
def indexTrace (trace : List (Frame T)) : PlaybackIndex T :=
  ⟨BudgetIndex.inOrder Frame.tick trace.reverse⟩

/-- Last recorded frame at or before the query tick, in input order. -/
def PlaybackIndex.frameAt (idx : PlaybackIndex T) (tick : Nat) :=
  idx.frames.lookup tick

/-- Remove voices that have expired since the selected frame. -/
def PlaybackIndex.snapshot (idx : PlaybackIndex T) (tick : Nat) :=
  ((idx.frameAt tick).map Frame.playing).getD [] |>.filter fun v => v.slot.active tick

@[simp] theorem indexTrace_frameAt (trace : List (Frame T)) (tick : Nat) :
    (indexTrace trace).frameAt tick = trace.findRev? (fun x => x.tick ≤ tick) := by
  simp [PlaybackIndex.frameAt,indexTrace,BudgetIndex.lookup_inOrder,List.findRev?_eq_find?_reverse]

@[simp] theorem indexTrace_snapshot (trace : List (Frame T)) (tick : Nat) :
    (indexTrace trace).snapshot tick = snapshot trace tick := by
  simp [PlaybackIndex.snapshot,snapshot]

end VoicePool
end Gamelib
