import Gamelib.Simulation.Recording.Basic
import Gamelib.Time.SnapshotLog

/-! Read clock and action signals in half-open tick ranges. -/

namespace Gamelib.System
variable {S A E : Type}

namespace Recording
variable {game : System S A E} {clock : Clock S} (r : Recording game clock)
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
    cases h : r.snapshots.snapshot? 0 with
    | none => rfl
    | some f =>
      have eq := Nat.eq_zero_of_le_zero (r.snapshots.snapshot_le h)
      simp [nextState,eq,Frame.stateAt,clock.zero]
  | succ t =>
    simp only [previous,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,state?,frame?]
    rcases r.snapshots.snapshot_succ t with same|⟨f,hit,eq⟩
    · rw [same]
      cases h : r.snapshots.snapshot? t with
      | none => rfl
      | some f =>
        have le := r.snapshots.snapshot_le h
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
        f.currentSignals.map Sum.inr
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

/-- Seek to the starting state and advance once per tick in the half-open range. -/
def Reader.signals {source : Recording game clock} (reader : Reader source)
    (observe : Nat → S → S → List F) : Nat → Nat → Timeline Nat (F ⊕ E) :=
  let idx := reader.index
  fun a b =>
    if b ≤ a then [] else
    let before := if a = 0 then none else
      (idx.snapshot? (a-1)).map (fun f => f.stateAt clock (a-1))
    collect observe clock idx.snapshot? a before [] (b-a)

/-- Read one half-open range. For repeated queries use `r.prepare` and `Reader.signals`. -/
def signalReader : Nat → Nat → Timeline Nat (F ⊕ E) :=
  r.prepare.signals observe

theorem Reader.signals_eq {source : Recording game clock} (reader : Reader source)
    (observe : Nat → S → S → List F) (a b : Nat) :
    reader.signals observe a b = source.signalReader observe a b := by
  simp only [Reader.signals,reader.index_eq,signalReader,prepare]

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
  unfold signalReader Reader.signals prepare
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
  | zero => cases r.snapshots.snapshot? 0 <;> rfl
  | succ t =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rcases r.snapshots.snapshot_succ t with same|⟨f,hit,eq⟩
    · rw [same]
      cases r.snapshots.snapshot? t <;> simp [emit]
    · simp [hit,eq]

/-- Jump to possible signals, restarting the forecast at every recorded input tick. -/
def Reader.sparseSignals {source : Recording game clock} (reader : Reader source)
    (observe : Nat → S → S → List F) (plan : Forecast clock observe) :
    Nat → Nat → Timeline Nat (F ⊕ E) :=
  let idx := reader.index
  idx.events fun f a b => jumpRead (frameBatch observe clock idx.snapshot? f)
    (predicted observe plan f) a b []

/-- Read one forecast range. Use `Reader.sparseSignals` to reuse an index. -/
def sparseReader : Nat → Nat → Timeline Nat (F ⊕ E) :=
  r.prepare.sparseSignals observe plan

theorem Reader.sparseSignals_eq {source : Recording game clock} (reader : Reader source)
    (observe : Nat → S → S → List F) (plan : Forecast clock observe) (a b : Nat) :
    reader.sparseSignals observe plan a b = source.sparseReader observe plan a b := by
  simp only [Reader.sparseSignals,reader.index_eq,sparseReader,prepare]

theorem sparseReader_eq (a b : Nat) :
    r.sparseReader observe plan a b = r.signalReader observe a b := by
  let batch := frameBatch observe clock r.index.snapshot?
  let read := fun f i j => jumpRead (batch f) (predicted observe plan f) i j []
  change r.snapshots.index.events read a b = _
  rw [SnapshotLog.index_events,r.snapshots.events_flatMap read a b batch (by
    intro f i j
    exact (jumpRead_eq _ _ (predicted_safe observe plan r.index.snapshot? f) i j []).trans
      (List.nil_append _)),signalReader_eq]
  exact congrArg (fun g => (List.range' a (b-a)).flatMap g) (funext (r.frameBatch_eq observe))

end Recording
end Gamelib.System
