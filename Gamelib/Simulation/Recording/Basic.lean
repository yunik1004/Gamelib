import Gamelib.Simulation.Clock
import Gamelib.Simulation.Dynamics.Basic
import Gamelib.Time.SnapshotLog.Index
import Gamelib.Time.Spacetime.Basic

/-! Record game inputs, seek by tick and branch from earlier frames. -/

namespace Gamelib.System
variable {S A E : Type}

/-- State after the inputs at a tick. Earlier frames share the input and signal lists. -/
structure Frame (S A E : Type) where
  tick : Nat
  state : S
  count : Nat
  private revInputs : Timeline Nat A
  private revSignals : Timeline Nat E

def Frame.inputs (f : Frame S A E) := f.revInputs.reverse
def Frame.signals (f : Frame S A E) := f.revSignals.reverse

/-- Input signals emitted at the frame's own tick, in action order. -/
def Frame.currentSignals (f : Frame S A E) : List E :=
  (f.revSignals.takeWhile (·.atTime == f.tick)).reverse.map Timed.event

/-- Project a stored frame forward without applying additional inputs. -/
def Frame.stateAt (f : Frame S A E) (clock : Clock S) (tick : Nat) :=
  clock.advance f.state (tick - f.tick)

private theorem Frame.stateAt_idle (f : Frame S A E) (t : Nat) :
    f.stateAt .idle t = f.state := rfl

/-- Left inputs switch clocks without changing game state or emitting signals.
Right inputs use the game rules under the current mode, even while paused. -/
def withModes {M : Type} (game : System S A E) (initial : M) :
    System (M × S) (M ⊕ A) E where
  initial := (initial,game.initial)
  step x input := match input with
    | .inl mode => some ⟨(mode,x.2),[]⟩
    | .inr a => (game.step x.2 a).map fun c => ⟨(x.1,c.state),c.signals⟩

/-- A recording belongs to the system whose rules produced its states. -/
structure Recording (game : System S A E) (clock : Clock S := .idle) where
  private mk ::
  private log : SnapshotLog (Frame.tick (S := S) (A := A) (E := E))

def recording (game : System S A E) : Recording game :=
  ⟨.start ⟨0,game.initial,0,[],[]⟩⟩

def clockedRecording (game : System S A E) (clock : Clock S) : Recording game clock :=
  ⟨.start ⟨0,game.initial,0,[],[]⟩⟩

namespace Recording
variable {game : System S A E} {clock : Clock S} (r : Recording game clock)

inductive Failure where
  | rewind (previous : Nat)
  | rejected
  deriving Repr, DecidableEq

structure Stop (A : Type) where
  index : Nat
  input : Timed Nat A
  reason : Failure
  deriving Repr, DecidableEq

/-- Stored frames in the order used for timestamp queries. -/
def snapshots := r.log

def latest := r.log.latest
def frame? (tick : Nat) := r.snapshots.snapshot? tick
def index := r.snapshots.index

/-- Keep the final frame at the cut and discard later inputs. -/
def fork? (tick : Nat) : Option (Recording game clock) :=
  (r.log.fork? tick).map Recording.mk

theorem fork_frame {branch : Recording game clock} {cut : Nat} (ok : r.fork? cut = some branch)
    (tick : Nat) :
    branch.frame? tick = r.frame? (min cut tick) := by
  obtain ⟨log,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact r.log.fork_snapshot h tick

/-- Apply elapsed time after the last input through this tick. -/
def state? (tick : Nat) : Option S :=
  (r.frame? tick).map fun f => f.stateAt clock tick

/-- A frame index tied to its source recording. Keep this value across queries. -/
structure Reader (source : Recording game clock) where
  private mk ::
  index : SnapshotLog.Index (Frame.tick (S := S) (A := A) (E := E))
  index_eq : index = source.index

/-- Build the frame index once for repeated seeks, forks and signal queries. -/
@[noinline] def prepare : Reader r := ⟨r.index,rfl⟩

namespace Reader
variable {r : Recording game clock} (reader : Reader r)

def frame? (tick : Nat) := reader.index.snapshot? tick

def state? (tick : Nat) :=
  (reader.frame? tick).map fun f => f.stateAt clock tick

/-- Keep the last frame through the cut, including all inputs at that tick. -/
def fork? (tick : Nat) : Option (Recording game clock) :=
  (reader.index.fork? tick).map Recording.mk

/-- Branch with a ready-to-use index. The recording and reader both stop
at the last frame through the cut, including all inputs at that tick. -/
def forkIndexed? (cut : Nat) : Option (Σ branch : Recording game clock, Reader branch) :=
  (reader.index.forkIndexed? cut).map fun idx =>
    let branch : Recording game clock := ⟨idx.toLog⟩
    let prepared : Reader branch := ⟨idx,by exact idx.reindex.symm⟩
    ⟨branch,prepared⟩

theorem forkIndexed_eq (cut : Nat) :
    reader.forkIndexed? cut = (r.fork? cut).map (fun branch => ⟨branch,branch.prepare⟩) := by
  rw [forkIndexed?,reader.index_eq,Recording.index,SnapshotLog.index_forkIndexed,Recording.fork?]
  unfold snapshots
  cases r.log.fork? cut <;> rfl

theorem frame_eq (tick : Nat) : reader.frame? tick = r.frame? tick := by
  rw [frame?,reader.index_eq,Recording.index,SnapshotLog.index_snapshot]
  rfl

theorem state_eq (tick : Nat) : reader.state? tick = r.state? tick := by
  rw [state?,reader.frame_eq]
  rfl

theorem fork_eq (tick : Nat) : reader.fork? tick = r.fork? tick := by
  rw [fork?,reader.index_eq,Recording.index,SnapshotLog.index_fork]
  rfl

end Reader

/-- Query an indexed state. Keep `r.prepare` to share the index across calls. -/
def stateReader : Nat → Option S :=
  r.prepare.state?

theorem stateReader_eq (tick : Nat) : r.stateReader tick = r.state? tick := by
  exact r.prepare.state_eq tick

theorem fork_state {branch : Recording game clock} {cut : Nat} (ok : r.fork? cut = some branch)
    (tick : Nat) :
    branch.state? tick = (r.frame? (min cut tick)).map (fun f => f.stateAt clock tick) := by
  rw [state?,r.fork_frame ok]

theorem state_after {a b : Nat} (ha : r.latest.tick ≤ a) (hab : a ≤ b) :
    r.state? b = (r.state? a).map (fun s => clock.advance s (b-a)) := by
  have last (t : Nat) (h : r.latest.tick ≤ t) : r.frame? t = some r.latest := by
    unfold latest at h
    simp [frame?,snapshots,SnapshotLog.snapshot?,latest,h]
  rw [state?,state?,last a ha,last b (Nat.le_trans ha hab)]
  simp only [Option.map_some,Frame.stateAt,clock.add]
  rw [show a - r.latest.tick + (b-a) = b - r.latest.tick by omega]

private def commit (input : Timed Nat A) (c : Change S E)
    (h : r.latest.tick ≤ input.atTime) : Recording game clock :=
  let next : Frame S A E := ⟨input.atTime,c.state,r.latest.count+1,input :: r.latest.revInputs,
    c.signals.foldl (fun xs e => ⟨input.atTime,e⟩ :: xs) r.latest.revSignals⟩
  ⟨(r.log.push? next).get ((r.log.push_valid next).mpr h)⟩

private theorem commit_latest (input : Timed Nat A) (c : Change S E)
    (h : r.latest.tick ≤ input.atTime) :
    (r.commit input c h).latest =
      ⟨input.atTime,c.state,r.latest.count+1,input :: r.latest.revInputs,
        c.signals.foldl (fun xs e => ⟨input.atTime,e⟩ :: xs) r.latest.revSignals⟩ := by
  unfold latest commit
  simp only [SnapshotLog.push?]
  split <;> (try split) <;> first | rfl | unfold latest at h; omega

/-- Input order breaks ties. Failure positions count all earlier accepted inputs,
including those in previous chunks. Time checks precede the game rule. -/
def resume (r : Recording game clock) : Timeline Nat A → Except (Stop A) (Recording game clock)
  | [] => .ok r
  | x :: xs =>
    if h : r.latest.tick ≤ x.atTime then
      match game.step (r.latest.stateAt clock x.atTime) x.event with
      | none => .error ⟨r.latest.count,x,.rejected⟩
      | some c => resume (r.commit x c h) xs
    else .error ⟨r.latest.count,x,.rewind r.latest.tick⟩

/-- Store a transition already checked by the caller without running it again. -/
def accept (x : Timed Nat A) (c : Change S E) (time : r.latest.tick ≤ x.atTime)
    (_step : game.step (r.latest.stateAt clock x.atTime) x.event = some c) :=
  r.commit x c time

theorem resume_accept (x : Timed Nat A) (xs : Timeline Nat A) (c : Change S E)
    (time : r.latest.tick ≤ x.atTime)
    (step : game.step (r.latest.stateAt clock x.atTime) x.event = some c) :
    r.resume (x :: xs) = (r.accept x c time step).resume xs := by
  rw [resume,dite_eq_left time,step]
  rfl

/-- An input at a valid timestamp sees the state after the elapsed delay. -/
theorem resume_one (input : Timed Nat A) (h : r.latest.tick ≤ input.atTime) :
    ((r.resume [input]).toOption.map fun next => (next.latest.tick,next.latest.state)) =
      (game.step (r.latest.stateAt clock input.atTime) input.event).map
        fun c => (input.atTime,c.state) := by
  rw [resume,dite_eq_left h]
  cases game.step (r.latest.stateAt clock input.atTime) input.event with
  | none => rfl
  | some c => simp [resume,Except.toOption,commit_latest]

/-- Switching at t charges the entire preceding gap to the old mode. -/
theorem switch_state {M : Type} {initial : M} {choose : M → Clock S}
    (history : Recording (game.withModes initial) (.byMode choose))
    (t : Nat) (mode : M) (h : history.latest.tick ≤ t) :
    ((history.resume [⟨t,.inl mode⟩]).toOption.map fun next =>
      (next.latest.tick,next.latest.state)) =
      some (t,mode,(choose history.latest.state.1).advance history.latest.state.2
        (t-history.latest.tick)) :=
  history.resume_one ⟨t,.inl mode⟩ h

theorem resume_append (xs ys : Timeline Nat A) :
    r.resume (xs ++ ys) = (r.resume xs).bind (fun next => next.resume ys) := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,resume,resume]
    split
    · split
      · rfl
      exact ih _
    rfl

namespace Reader
variable {r : Recording game clock} (reader : Reader r)

private theorem push_latest {next : Recording game clock} {x : Timed Nat A}
    (ok : r.resume [x] = .ok next) :
    reader.index.push? next.latest = some next.index := by
  rw [reader.index_eq,Recording.index,SnapshotLog.index_push]
  rw [Recording.resume] at ok
  split at ok
  · split at ok
    · contradiction
    rename_i c _
    rw [Recording.resume] at ok
    cases ok
    rw [commit_latest]
    exact congrArg (Option.map SnapshotLog.index) (Option.some_get _).symm
  contradiction

/-- Extend an existing index after a successful single input. An input at the
current tick replaces that frame and retains its earlier inputs and signals. -/
def advance {next : Recording game clock} {x : Timed Nat A}
    (ok : r.resume [x] = .ok next) : Reader next :=
  let idx := reader.index.push? next.latest
  have valid : idx.isSome := by rw [show idx = _ from reader.push_latest ok]; rfl
  ⟨idx.get valid,by
    apply Option.some.inj
    exact (Option.some_get valid).trans (reader.push_latest ok)⟩

theorem advance_eq {next : Recording game clock} {x : Timed Nat A}
    (ok : r.resume [x] = .ok next) : reader.advance ok = next.prepare := by
  obtain ⟨idx,eq⟩ := reader.advance ok
  subst idx
  rfl

/-- Resume from the indexed recording and return the updated recording with
its reader. A rejected input or rewind reports the same stop as ordinary replay. -/
def resume {r : Recording game clock} (reader : Reader r) :
    Timeline Nat A → Except (Stop A) (Σ next : Recording game clock, Reader next)
  | [] => .ok ⟨r,reader⟩
  | x :: xs =>
    match h : r.resume [x] with
    | .error stop => .error stop
    | .ok _ => (reader.advance h).resume xs

/-- Incremental indexing agrees with rebuilding the index after the entire batch. -/
theorem resume_eq (xs : Timeline Nat A) :
    reader.resume xs = (r.resume xs).map (fun next => ⟨next,next.prepare⟩) := by
  induction xs generalizing r with
  | nil =>
    obtain ⟨idx,eq⟩ := reader
    subst idx
    rfl
  | cons x xs ih =>
    rw [resume,show x :: xs = [x] ++ xs from rfl,Recording.resume_append]
    split
    · rename_i stop h
      rw [h]
      rfl
    · rename_i next h
      rw [ih,h]
      rfl

theorem resume_append (xs ys : Timeline Nat A) :
    reader.resume (xs ++ ys) =
      (reader.resume xs).bind (fun result => result.2.resume ys) := by
  rw [reader.resume_eq,reader.resume_eq,Recording.resume_append]
  cases r.resume xs with
  | error => rfl
  | ok next => exact (next.prepare.resume_eq ys).symm

end Reader

private theorem commit_before (x : Timed Nat A) (c : Change S E) (h : r.latest.tick ≤ x.atTime)
    {t : Nat} (early : t < x.atTime) :
    (r.commit x c h).frame? t = r.frame? t := by
  let next : Frame S A E := ⟨x.atTime,c.state,r.latest.count+1,x :: r.latest.revInputs,
    c.signals.foldl (fun xs e => ⟨x.atTime,e⟩ :: xs) r.latest.revSignals⟩
  have eq : r.log.push? next = some (r.commit x c h).log := (Option.some_get _).symm
  exact (r.log.snapshot_push eq t).trans (ite_eq_right (Nat.not_le.mpr early))

private theorem resume_before {finished : Recording game clock} {xs : Timeline Nat A}
    (ok : r.resume xs = .ok finished) {t : Nat} (early : t < r.latest.tick) :
    finished.frame? t = r.frame? t := by
  induction xs generalizing r with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [resume] at ok
    split at ok
    · rename_i h
      split at ok
      · contradiction
      rename_i c _
      have before := Nat.lt_of_lt_of_le early h
      exact (ih _ ok (by rw [commit_latest]; exact before)).trans (r.commit_before x c h before)
    contradiction

/-- Seeking gives the same frame as replaying exactly the inputs through that tick. -/
theorem resume_frame {finished : Recording game clock} {xs : Timeline Nat A}
    (ok : r.resume xs = .ok finished) (t : Nat) (after : r.latest.tick ≤ t) :
    finished.frame? t =
      (r.resume (xs.takeWhile fun x => x.atTime ≤ t)).toOption.map latest := by
  have last (p : Recording game clock) (h : p.latest.tick ≤ t) : p.frame? t = some p.latest := by
    unfold latest at h
    simp [frame?,snapshots,SnapshotLog.snapshot?,latest,h]
  induction xs generalizing r with
  | nil => cases ok; exact last _ after
  | cons x xs ih =>
    rw [resume] at ok
    split at ok
    · rename_i h
      split at ok
      · contradiction
      rename_i c step
      by_cases live : x.atTime ≤ t
      · rw [List.takeWhile_cons_of_pos (by simpa using live),resume,dite_eq_left h,step]
        exact ih _ ok (by rw [commit_latest]; exact live)
      · have before := Nat.lt_of_not_ge live
        rw [List.takeWhile_cons_of_neg (by simpa using live)]
        exact ((resume_before _ ok (by rw [commit_latest]; exact before)).trans
          (r.commit_before x c h before)).trans (last r after)
    contradiction

/-- Replay the prefix through the query tick, then run one silent step per idle tick. -/
theorem resume_state {finished : Recording game clock} {xs : Timeline Nat A}
    (ok : r.resume xs = .ok finished) (t : Nat) (after : r.latest.tick ≤ t) :
    finished.state? t =
      (r.resume (xs.takeWhile fun x => x.atTime ≤ t)).toOption.map fun p =>
        Nat.repeat (fun s => clock.advance s 1) (t-p.latest.tick) p.latest.state := by
  rw [state?,r.resume_frame ok t after,Option.map_map]
  apply congrArg (fun f => Option.map f _)
  funext p
  exact clock.advance_ticks _ _

/-- Forget timestamps on signals to compare the recording with ordinary replay. -/
def summary :=
  (r.latest.state,r.latest.count,r.latest.inputs,r.latest.signals.map Timed.event)

def ordered (start : Nat) (xs : Timeline Nat A) :=
  (start :: xs.map Timed.atTime).Pairwise (· ≤ ·)

/-- Successful batches preserve every input, including ties, under any clock. -/
theorem resume_history {xs : Timeline Nat A} {next : Recording game clock}
    (ok : r.resume xs = .ok next) :
    next.latest.count = r.latest.count + xs.length ∧
    next.latest.inputs = r.latest.inputs ++ xs ∧ ordered r.latest.tick xs := by
  induction xs generalizing r with
  | nil => cases ok; simp [ordered]
  | cons x xs ih =>
    rw [resume] at ok
    split at ok
    · rename_i time
      split at ok
      · contradiction
      obtain ⟨count,inputs,order⟩ := ih _ ok
      rw [commit_latest] at count inputs order
      refine ⟨?_,?_,?_⟩
      · simp [count,Nat.add_assoc,Nat.add_comm 1]
      · simpa [Frame.inputs] using inputs
      · unfold ordered at order ⊢
        rw [List.map_cons,List.pairwise_cons]
        refine ⟨?_,order⟩
        intro t mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact time
        exact Nat.le_trans time ((List.pairwise_cons.mp order).1 t tail)
    contradiction

/-- A stop identifies the first failing input after a successful prefix.
Its zero-based index includes all inputs accepted in earlier batches. -/
theorem resume_error_iff (xs : Timeline Nat A) (stop : Stop A) :
    r.resume xs = .error stop ↔
      ∃ taken rest prior, xs = taken ++ stop.input :: rest ∧
        r.resume taken = .ok prior ∧ prior.resume [stop.input] = .error stop ∧
        stop.index = r.latest.count + taken.length := by
  constructor
  · intro failed
    induction xs generalizing r with
    | nil => contradiction
    | cons x xs ih =>
      rw [resume] at failed
      split at failed
      · rename_i time
        split at failed
        · rename_i rejected
          cases failed
          refine ⟨[],xs,r,rfl,rfl,?_,rfl⟩
          rw [resume,dite_eq_left time,rejected]
        rename_i c step
        obtain ⟨taken,rest,prior,eq,ok,bad,pos⟩ := ih _ failed
        refine ⟨x :: taken,rest,prior,by rw [eq,List.cons_append],?_,bad,?_⟩
        · rw [resume,dite_eq_left time,step]
          exact ok
        rw [commit_latest] at pos
        simpa [Nat.add_assoc,Nat.add_comm 1] using pos
      · rename_i rewind
        cases failed
        refine ⟨[],xs,r,rfl,rfl,?_,rfl⟩
        rw [resume,dite_eq_right rewind]
  · rintro ⟨taken,rest,prior,rfl,ok,bad,_⟩
    rw [resume_append,ok]
    change prior.resume ([stop.input] ++ rest) = _
    rw [resume_append,bad]
    rfl

/-- Subtract the starting count to locate the failed input in this batch. -/
theorem resume_error_input {xs : Timeline Nat A} {stop : Stop A}
    (failed : r.resume xs = .error stop) :
    xs[stop.index - r.latest.count]? = some stop.input := by
  obtain ⟨taken,rest,_,rfl,_,_,pos⟩ := (r.resume_error_iff xs stop).mp failed
  rw [pos,Nat.add_sub_cancel_left,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem Reader.resume_error_iff {r : Recording game clock} (reader : Reader r)
    (xs : Timeline Nat A) (stop : Stop A) :
    reader.resume xs = .error stop ↔ r.resume xs = .error stop := by
  rw [reader.resume_eq]
  cases r.resume xs <;> simp [Except.map]

/-- For chronological inputs, recording succeeds exactly when ordinary replay
succeeds and preserves the state, full input history and signal order. -/
theorem resume_spec (r : Recording game) (xs : Timeline Nat A) (times : ordered r.latest.tick xs) :
    (r.resume xs).toOption.map summary =
      (game.runFrom r.latest.state (xs.map Timed.event)).map fun c =>
        (c.state,r.latest.count + xs.length,r.latest.inputs ++ xs,
          r.latest.signals.map Timed.event ++ c.signals) := by
  induction xs generalizing r with
  | nil => simp [resume,runFrom,summary,Except.toOption]
  | cons x xs ih =>
    unfold ordered at times
    rw [List.map_cons,List.pairwise_cons] at times
    have h := times.1 x.atTime (by simp)
    rw [resume,dite_eq_left h,List.map_cons,runFrom]
    simp only [Frame.stateAt_idle]
    cases step : game.step r.latest.state x.event with
    | none => rfl
    | some c =>
      have tail := ih (r.commit x c h) (by rw [commit_latest]; exact times.2)
      rw [tail]
      simp only [commit_latest]
      cases result : game.runFrom c.state (xs.map Timed.event) <;>
        simp [result,Frame.inputs,Frame.signals,List.map_map,Function.comp_def,
          Nat.add_assoc,Nat.add_comm 1]

end Recording

theorem recording_replay (game : System S A E) (xs : Timeline Nat A)
    (times : Recording.ordered 0 xs) :
    (game.recording.resume xs).toOption.map Recording.summary =
      (game.replay (xs.map Timed.event)).map fun c => (c.state,xs.length,xs,c.signals) := by
  rw [game.recording.resume_spec xs times]
  simp [replay,recording,Recording.latest,SnapshotLog.start,Frame.inputs,Frame.signals]

end Gamelib.System
