import Gamelib.Simulation.Dynamics
import Gamelib.Time.SnapshotLog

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

/-- Silent state evolution between inputs. Splitting a delay preserves its result. -/
structure Clock (S : Type) where
  advance : S → Nat → S
  zero : ∀ s, advance s 0 = s
  add : ∀ s a b, advance (advance s a) b = advance s (a+b)

namespace Clock

def idle : Clock S := ⟨fun s _ => s,fun _ => rfl,fun _ _ _ => rfl⟩

/-- A mode remains fixed between inputs. Use it to select a rate, a pause
state or any other clock over the same state type. -/
def byMode {M : Type} (choose : M → Clock S) : Clock (M × S) where
  advance x d := (x.1,(choose x.1).advance x.2 d)
  zero x := by simp [(choose x.1).zero]
  add x a b := by simp [(choose x.1).add]

/-- True freezes the state until an input changes the flag. -/
def pausable (clock : Clock S) := byMode (fun paused : Bool => if paused then idle else clock)

/-- Derive a clock from one tick of state evolution. -/
def byTick (step : S → S) : Clock S where
  advance s n := Nat.repeat step n s
  zero _ := rfl
  add s a b := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg step ih

/-- A direct jump agrees with executing its one-tick rule repeatedly. -/
theorem advance_ticks (clock : Clock S) (s : S) (n : Nat) :
    clock.advance s n = Nat.repeat (fun x => clock.advance x 1) n s := by
  induction n with
  | zero => exact clock.zero s
  | succ n ih =>
    rw [← clock.add s n 1,ih]
    rfl

theorem byTick_eq (clock : Clock S) :
    byTick (fun x => clock.advance x 1) = clock := by
  have eq : (fun s n => Nat.repeat (fun x => clock.advance x 1) n s) = clock.advance :=
    funext fun s => funext fun n => (clock.advance_ticks s n).symm
  unfold byTick
  congr

end Clock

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

def latest := r.log.latest
def frame? (tick : Nat) := r.log.snapshot? tick
def index := r.log.index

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

/-- Share one index across repeated state queries. -/
def stateReader : Nat → Option S :=
  let idx := r.index
  fun tick => (idx.snapshot? tick).map fun f => f.stateAt clock tick

theorem stateReader_eq (tick : Nat) : r.stateReader tick = r.state? tick := by
  simp only [stateReader,index,SnapshotLog.index_snapshot,state?,frame?]

theorem fork_state {branch : Recording game clock} {cut : Nat} (ok : r.fork? cut = some branch)
    (tick : Nat) :
    branch.state? tick = (r.frame? (min cut tick)).map (fun f => f.stateAt clock tick) := by
  rw [state?,r.fork_frame ok]

theorem state_after {a b : Nat} (ha : r.latest.tick ≤ a) (hab : a ≤ b) :
    r.state? b = (r.state? a).map (fun s => clock.advance s (b-a)) := by
  have last (t : Nat) (h : r.latest.tick ≤ t) : r.frame? t = some r.latest := by
    unfold latest at h
    simp [frame?,SnapshotLog.snapshot?,latest,h]
  rw [state?,state?,last a ha,last b (Nat.le_trans ha hab)]
  simp only [Option.map_some,Frame.stateAt,clock.add]
  rw [show a - r.latest.tick + (b-a) = b - r.latest.tick by omega]

variable {F : Type} (observe : Nat → S → S → List F)

private def previous (t : Nat) : Option S :=
  if t = 0 then none else r.state? (t-1)

private def nextState (clock : Clock S) (t : Nat) (before : Option S)
    (frame : Option (Frame S A E)) :=
  match frame with
  | some f => if f.tick = t then some f.state else before.map (fun s => clock.advance s 1)
  | none => none

private theorem nextState_eq (t : Nat) :
    nextState clock t (r.previous t) (r.frame? t) = r.state? t := by
  unfold state? frame?
  cases t with
  | zero =>
    cases h : r.log.snapshot? 0 with
    | none => rfl
    | some f =>
      have eq := Nat.eq_zero_of_le_zero (r.log.snapshot_le h)
      simp [nextState,eq,Frame.stateAt,clock.zero]
  | succ t =>
    simp only [previous,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,state?,frame?]
    rcases r.log.snapshot_succ t with same|⟨f,hit,eq⟩
    · rw [same]
      cases h : r.log.snapshot? t with
      | none => rfl
      | some f =>
        have le := r.log.snapshot_le h
        simp [nextState,show f.tick ≠ t+1 by omega,Frame.stateAt,clock.add,
          show t+1-f.tick = t-f.tick+1 by omega]
    · rw [hit]
      simp [nextState,eq,Frame.stateAt,clock.zero]

private def emit (clock : Clock S) (t : Nat) (before : Option S)
    (frame : Option (Frame S A E)) : Timeline Nat (F ⊕ E) :=
  let time := match before with
    | none => []
    | some s => (observe t s (clock.advance s 1)).map Sum.inl
  let inputs := match frame with
    | none => []
    | some f => if f.tick = t then
        (f.revSignals.takeWhile (·.atTime == t)).reverse.map (fun e => Sum.inr e.event)
      else []
  (time ++ inputs).map (Timed.mk t)

/-- Clock signals on entry to a tick precede all action signals at that tick.
There is no clock transition into tick zero. -/
def signalsAt (t : Nat) := emit observe clock t (r.previous t) (r.frame? t)

private def collect (clock : Clock S) (lookup : Nat → Option (Frame S A E)) :
    Nat → Option S → Timeline Nat (F ⊕ E) → Nat → Timeline Nat (F ⊕ E)
  | _, _, acc, 0 => acc.reverse
  | t, before, acc, n+1 =>
    let frame := lookup t
    let batch := emit observe clock t before frame
    collect clock lookup (t+1) (nextState clock t before frame) (batch.reverse ++ acc) n

/-- Reuse the frame index across half-open queries. Advance once per tick
after seeking to the initial state. -/
def signalReader : Nat → Nat → Timeline Nat (F ⊕ E) :=
  let idx := r.index
  fun a b =>
    if b ≤ a then [] else
    let before := if a = 0 then none else
      (idx.snapshot? (a-1)).map (fun f => f.stateAt clock (a-1))
    collect observe clock idx.snapshot? a before [] (b-a)

theorem signalReader_eq (a b : Nat) :
    r.signalReader observe a b = (List.range' a (b-a)).flatMap (r.signalsAt observe) := by
  have aux (n t : Nat) (acc : Timeline Nat (F ⊕ E)) :
      collect observe clock r.index.snapshot? t (r.previous t) acc n =
        acc.reverse ++ (List.range' t n).flatMap (r.signalsAt observe) := by
    induction n generalizing t acc with
    | zero => simp [collect]
    | succ n ih =>
      have after : nextState clock t (r.previous t) (r.index.snapshot? t) = r.previous (t+1) := by
        rw [index,SnapshotLog.index_snapshot]
        simpa [previous,frame?] using r.nextState_eq t
      rw [collect]
      rw [after,ih,List.range'_succ,List.flatMap_cons]
      simp [signalsAt,index,SnapshotLog.index_snapshot,frame?]
  unfold signalReader
  dsimp only
  split
  · simp [show b-a = 0 by omega]
  have start := aux (b-a) a []
  simpa only [previous,index,SnapshotLog.index_snapshot,state?,frame?,List.reverse_nil,
    List.nil_append] using start

theorem signalReader_append (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    r.signalReader observe a b ++ r.signalReader observe b c = r.signalReader observe a c := by
  rw [signalReader_eq,signalReader_eq,signalReader_eq,← List.flatMap_append]
  have split := List.range'_append_1 (s := a) (m := b-a) (n := c-b)
  rw [show a+(b-a) = b by omega,show b-a+(c-b) = c-a by omega] at split
  rw [split]

theorem signalReader_ordered (a b : Nat) :
    (r.signalReader observe a b).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
  rw [signalReader_eq,List.pairwise_flatMap]
  constructor
  · intro t _
    unfold signalsAt emit
    rw [List.pairwise_map]
    exact List.pairwise_of_forall_mem_list fun _ _ _ _ => Nat.le_refl _
  apply (List.pairwise_lt_range' ..).imp
  intro i j lt x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact Nat.le_of_lt lt

theorem signalsAt_time (t : Nat) :
    (r.signalsAt observe (t+1)).filterMap (fun x => x.event.getLeft?) =
      match r.state? t with
      | none => []
      | some s => observe (t+1) s (clock.advance s 1) := by
  simp only [signalsAt,emit,previous,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  cases r.state? t <;> cases r.frame? (t+1) <;>
    simp [List.filterMap_map,Function.comp_def,Sum.getLeft?] <;>
    grind

theorem fork_signals {branch : Recording game clock} {cut : Nat}
    (ok : r.fork? cut = some branch) (a b : Nat) (past : b ≤ cut+1) :
    branch.signalReader observe a b = r.signalReader observe a b := by
  rw [signalReader_eq,signalReader_eq]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t mem
  simp [List.mem_range'] at mem
  have le : t ≤ cut := by omega
  simp only [signalsAt,previous,r.fork_frame ok,Nat.min_eq_right le,
    Nat.min_eq_right (show t-1 ≤ cut by omega),state?]

/-- A lower bound on the next observable clock transition in the absence of
inputs. Returning none certifies silence for the rest of the idle interval. -/
structure Forecast (clock : Clock S) (observe : Nat → S → S → List F) where
  next : Nat → S → Option Nat
  quiet : ∀ t s d, (next t s).all (t+d+1 < ·) →
    observe (t+d+1) (clock.advance s d) (clock.advance (clock.advance s d) 1) = []

private def jumpRead {B : Type} (batch : Nat → List B) (next : Nat → Option Nat)
    (a b : Nat) (acc : List B) : List B :=
  let t := max a ((next a).getD b)
  if t < b then jumpRead batch next (t+1) b ((batch t).reverse ++ acc)
  else acc.reverse
termination_by b-a
decreasing_by omega

private theorem jumpRead_eq {B : Type} (batch : Nat → List B) (next : Nat → Option Nat)
    (safe : ∀ a t, a ≤ t → (next a).all (t < ·) → batch t = [])
    (a b : Nat) (acc : List B) :
    jumpRead batch next a b acc = acc.reverse ++ (List.range' a (b-a)).flatMap batch := by
  let t := max a ((next a).getD b)
  have silent (k : Nat) (le : k ≤ t) :
      (List.range' a (k-a)).flatMap batch = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i mem
    simp [List.mem_range'] at mem
    apply safe a i (by omega)
    unfold t at le
    cases eq : next a <;> simp [eq] at le ⊢ <;> omega
  rw [jumpRead]
  by_cases hit : t < b
  · have start : a ≤ t := Nat.le_max_left _ _
    have parts := List.range'_append_1 (s := a) (m := t-a) (n := b-t)
    rw [show a+(t-a) = t by omega,show t-a+(b-t) = b-a by omega] at parts
    rw [ite_eq_left hit,jumpRead_eq batch next safe,← parts,List.flatMap_append,
      silent t (Nat.le_refl _),show b-t = b-(t+1)+1 by omega,List.range'_succ]
    simp [t]
  rw [ite_eq_right hit,silent b (by omega),List.append_nil]
termination_by b-a
decreasing_by unfold t at hit; omega

private def frameBatch (clock : Clock S) (lookup : Nat → Option (Frame S A E))
    (f : Frame S A E) (t : Nat) :=
  let before := if t = 0 then none else
    if f.tick < t then some (f.stateAt clock (t-1))
    else (lookup (t-1)).map (fun p => p.stateAt clock (t-1))
  emit observe clock t before (some f)

private def predicted (plan : Forecast clock observe) (f : Frame S A E) (t : Nat) :=
  if f.tick < t then plan.next (t-1) (f.stateAt clock (t-1)) else some t

variable (plan : Forecast clock observe)

private theorem predicted_safe (lookup : Nat → Option (Frame S A E)) (f : Frame S A E)
    (a t : Nat) (le : a ≤ t) (skip : (predicted observe plan f a).all (t < ·)) :
    frameBatch observe clock lookup f t = [] := by
  unfold predicted at skip
  split at skip
  · rename_i past
    have eq : a-1+(t-a)+1 = t := by omega
    have quiet := plan.quiet (a-1) (f.stateAt clock (a-1)) (t-a) (by rwa [eq])
    rw [eq,Frame.stateAt,clock.add,show a-1-f.tick+(t-a) = t-1-f.tick by omega] at quiet
    simp [frameBatch,emit,show t ≠ 0 by omega,show f.tick < t by omega,
      show f.tick ≠ t by omega,Frame.stateAt,quiet]
  simp at skip
  omega

private theorem frameBatch_eq (t : Nat) :
    ((r.frame? t).map (fun f => frameBatch observe clock r.index.snapshot? f t)).getD [] =
      r.signalsAt observe t := by
  simp only [signalsAt,frameBatch,index,SnapshotLog.index_snapshot,previous,state?,frame?]
  cases t with
  | zero => cases r.log.snapshot? 0 <;> rfl
  | succ t =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rcases r.log.snapshot_succ t with same|⟨f,hit,eq⟩
    · rw [same]
      cases r.log.snapshot? t <;> simp [emit]
    · simp [hit,eq]

/-- Jump to possible signals, restarting the forecast at every recorded input tick. -/
def sparseReader : Nat → Nat → Timeline Nat (F ⊕ E) :=
  let idx := r.index
  idx.events fun f a b => jumpRead (frameBatch observe clock idx.snapshot? f)
    (predicted observe plan f) a b []

theorem sparseReader_eq (a b : Nat) :
    r.sparseReader observe plan a b = r.signalReader observe a b := by
  let batch := frameBatch observe clock r.index.snapshot?
  let read := fun f i j => jumpRead (batch f) (predicted observe plan f) i j []
  change r.log.index.events read a b = _
  rw [SnapshotLog.index_events,r.log.events_flatMap read a b batch (by
    intro f i j
    exact (jumpRead_eq _ _ (predicted_safe observe plan r.index.snapshot? f) i j []).trans
      (List.nil_append _)),signalReader_eq]
  exact congrArg (fun g => (List.range' a (b-a)).flatMap g) (funext (r.frameBatch_eq observe))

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
    simp [frame?,SnapshotLog.snapshot?,latest,h]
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
