import Gamelib.Core.Foundation.Sum

namespace Gamelib

structure Track (Channel AssetId : Type) where
  channel : Channel
  asset : AssetId
  deriving Repr, DecidableEq

inductive Playback (C I : Type) where
  | start (track : Track C I)
  | stop (track : Track C I)
  | once (track : Track C I)
  deriving Repr, DecidableEq

inductive PlaybackIssue (C I : Type) where
  | duplicateInitial
  | duplicateTarget
  | alreadyActive (index : Nat) (track : Track C I)
  | inactive (index : Nat) (track : Track C I)
  | mismatch (missing unexpected : List (Track C I))
  deriving Repr, DecidableEq

namespace Playback
variable {C I : Type} [DecidableEq C] [DecidableEq I]

private def runFrom (active : List (Track C I)) (index : Nat) :
    List (Playback C I) → Except (PlaybackIssue C I) (List (Track C I))
  | [] => .ok active
  | .once _ :: rest => runFrom active (index+1) rest
  | .start x :: rest =>
    if x ∈ active then .error (.alreadyActive index x)
    else runFrom (x :: active) (index+1) rest
  | .stop x :: rest =>
    if x ∈ active then runFrom (active.erase x) (index+1) rest
    else .error (.inactive index x)

/-- Report the first invalid command at a one-based index. New tracks go to the front. -/
def run (initial : List (Track C I)) (events : List (Playback C I)) :=
  if initial.Nodup then runFrom initial 1 events else .error .duplicateInitial

/-- Check a playback log against the requested persistent tracks, ignoring their order. -/
def audit (initial target : List (Track C I)) (events : List (Playback C I)) :
    Option (PlaybackIssue C I) :=
  match run initial events with
  | .error e => some e
  | .ok final =>
    if target.Nodup then
      let missing := target.filter (!final.contains ·)
      let extra := final.filter (!target.contains ·)
      if missing.isEmpty && extra.isEmpty then none else some (.mismatch missing extra)
    else some .duplicateTarget

private theorem unique {active final : List (Track C I)} {i : Nat} {events : List (Playback C I)}
    (nd : active.Nodup) (hit : runFrom active i events = .ok final) : final.Nodup := by
  induction events generalizing active i with
  | nil => simp [runFrom] at hit; exact hit ▸ nd
  | cons e rest ih =>
    cases e with
    | once x => exact ih nd (i := i+1) hit
    | start x =>
      simp only [runFrom] at hit
      split at hit
      · contradiction
      · exact ih (List.nodup_cons.mpr ⟨by assumption,nd⟩) hit
    | stop x =>
      simp only [runFrom] at hit
      split at hit
      · exact ih (nd.erase x) hit
      · contradiction

theorem audit_iff (initial target : List (Track C I)) (events : List (Playback C I)) :
    audit initial target events = none ↔
      ∃ final, run initial events = .ok final ∧ final.Perm target := by
  unfold audit
  cases h : run initial events with
  | error e => simp
  | ok final =>
    unfold run at h
    split at h
    · have nd := unique (by assumption) h
      by_cases tn : target.Nodup
      · simp [tn, List.perm_ext_iff_of_nodup nd tn, List.filter_eq_nil_iff]
        grind
      · have bad : ¬ final.Perm target := fun eq => tn (eq.nodup_iff.mp nd)
        simp [tn,bad]
    · contradiction

private theorem append_ok {active mid final : List (Track C I)} {xs ys : List (Playback C I)}
    (i : Nat) (left : runFrom active i xs = .ok mid)
    (right : ∀ i, runFrom mid i ys = .ok final) :
    runFrom active i (xs ++ ys) = .ok final := by
  induction xs generalizing active i with
  | nil =>
    have eq := left
    simp [runFrom] at eq
    exact eq.symm ▸ right i
  | cons e rest ih =>
    cases e with
    | once x => exact ih (i+1) left
    | start x =>
      by_cases h : x ∈ active
      · simp [runFrom,h] at left
      · simp only [runFrom,h,ite_false,List.cons_append] at left ⊢
        exact ih (i+1) left
    | stop x =>
      by_cases h : x ∈ active
      · simp only [runFrom,h,ite_true,List.cons_append] at left ⊢
        exact ih (i+1) left
      · simp [runFrom,h] at left

private theorem stops (active xs : List (Track C I)) (nd : active.Nodup)
    (uniq : xs.Nodup) (sub : xs ⊆ active) :
    ∃ final, (∀ i, runFrom active i (xs.map stop) = .ok final) ∧ final.Nodup ∧
      ∀ x, x ∈ final ↔ x ∈ active ∧ x ∉ xs := by
  induction xs generalizing active with
  | nil => exact ⟨active,fun _ => rfl,nd,by simp⟩
  | cons a rest ih =>
    have present := sub (List.mem_cons_self (a := a) (l := rest))
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
    have remaining : rest ⊆ active.erase a := by
      intro x hx
      exact nd.mem_erase_iff.mpr ⟨by grind,sub (List.mem_cons_of_mem a hx)⟩
    obtain ⟨final,hit,ok,mem⟩ := ih _ (nd.erase a) tail remaining
    refine ⟨final,by simp [runFrom,present,hit],ok,?_⟩
    intro x
    rw [mem,nd.mem_erase_iff,List.mem_cons]
    grind

private theorem starts (active xs : List (Track C I)) (nd : active.Nodup)
    (uniq : xs.Nodup) (fresh : ∀ x ∈ xs, x ∉ active) :
    ∃ final, (∀ i, runFrom active i (xs.map start) = .ok final) ∧ final.Nodup ∧
      ∀ x, x ∈ final ↔ x ∈ active ∨ x ∈ xs := by
  induction xs generalizing active with
  | nil => exact ⟨active,fun _ => rfl,nd,by simp⟩
  | cons a rest ih =>
    have absent := fresh a (by simp)
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp uniq
    obtain ⟨final,hit,ok,mem⟩ := ih _ (List.nodup_cons.mpr ⟨absent,nd⟩) tail (by grind)
    refine ⟨final,by simp [runFrom,absent,hit],ok,?_⟩
    intro x
    rw [mem,List.mem_cons,List.mem_cons]
    grind

private theorem cues (active xs : List (Track C I)) (i : Nat) :
    runFrom active i (xs.map once) = .ok active := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ _ ih => exact ih (i+1)

/-- The first command reaching the maximum load. Index zero is the initial state. -/
structure Peak where
  index : Nat
  load : Nat
  deriving Repr, DecidableEq

private structure Meter where
  index : Nat
  persistent : Nat
  best : Peak

variable (cost : Track C I → Nat)

private def advance (m : Meter) (e : Playback C I) : Meter :=
  let live := match e with
    | .start x => cost x + m.persistent
    | .stop x => m.persistent - cost x
    | .once _ => m.persistent
  let demand := match e with
    | .once x => cost x + live
    | _ => live
  ⟨m.index+1, live, if m.best.load < demand then ⟨m.index+1,demand⟩ else m.best⟩

private def measure (initial : List (Track C I)) (events : List (Playback C I)) :=
  let base := sumBy cost initial
  events.foldl (advance cost) ⟨0,base,⟨0,base⟩⟩

/-- Validate the entire log, then find the earliest peak. Count each cue only at its own command. -/
def peak (initial : List (Track C I)) (events : List (Playback C I)) :
    Except (PlaybackIssue C I) Peak :=
  match run initial events with
  | .error e => .error e
  | .ok _ => .ok (measure cost initial events).best

/-- The cost of persistent tracks after a prefix plus its last cue, if any. -/
def demand (active : List (Track C I)) (last : Option (Playback C I)) : Nat :=
  match last with
  | some (.once x) => cost x + sumBy cost active
  | _ => sumBy cost active

/-- Every prefix replays successfully. The peak is attained and all earlier loads are smaller. -/
def PeakSpec (initial : List (Track C I)) (events : List (Playback C I)) (p : Peak) : Prop :=
  p.index ≤ events.length ∧ ∀ n ≤ events.length,
    ∃ active, run initial (events.take n) = .ok active ∧
      let value := demand cost active (events.take n).getLast?
      value ≤ p.load ∧ (n = p.index → value = p.load) ∧ (n < p.index → value < p.load)

private def Next (active : List (Track C I)) (e : Playback C I) (final : List (Track C I)) : Prop :=
  match e with
  | .once _ => final = active
  | .start x => final = x :: active
  | .stop x => x ∈ active ∧ final = active.erase x

private theorem splitLast {events : List (Playback C I)} {e : Playback C I}
    {initial final : List (Track C I)} {i : Nat}
    (hit : runFrom initial i (events ++ [e]) = .ok final) :
    ∃ active, runFrom initial i events = .ok active ∧ Next active e final := by
  induction events generalizing initial i with
  | nil =>
    refine ⟨initial,rfl,?_⟩
    cases e <;> simp [runFrom,Next] at hit ⊢ <;> grind
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,runFrom] at hit ⊢
    · split at hit
      · contradiction
      · rw [ite_eq_right (by assumption)]
        exact ih hit
    · split at hit
      · rw [ite_eq_left (by assumption)]
        exact ih hit
      · contradiction
    · exact ih hit

private theorem step_measure {initial active final : List (Track C I)} {events : List (Playback C I)}
    {e : Playback C I} (step : Next active e final)
    (len : (measure cost initial events).index = events.length)
    (live : (measure cost initial events).persistent = (active.map cost).sum) :
    measure cost initial (events ++ [e]) =
      let old := (measure cost initial events).best
      let value := demand cost final (some e)
      ⟨events.length+1,(final.map cost).sum,
        if old.load < value then ⟨events.length+1,value⟩ else old⟩ := by
  have eq : measure cost initial (events ++ [e]) = advance cost (measure cost initial events) e := by
    simp [measure,List.foldl_append]
  rw [eq]
  cases e with
  | once x | start x => simp [Next] at step; simp [advance,len,live,step,demand]
  | stop x =>
    obtain ⟨mem,rfl⟩ := step
    have sum := ((List.perm_cons_erase mem).map cost).sum_nat
    simp only [List.map_cons,List.sum_cons] at sum
    simp [advance,len,live,sum,demand]
    rfl

private theorem extend_peak {initial final : List (Track C I)} {events : List (Playback C I)}
    {e : Playback C I} {old : Peak} (prev : PeakSpec cost initial events old)
    (hit : run initial (events ++ [e]) = .ok final) :
    PeakSpec cost initial (events ++ [e])
      (if old.load < demand cost final (some e) then
        ⟨events.length+1,demand cost final (some e)⟩ else old) := by
  obtain ⟨bound,all⟩ := prev
  simp only [PeakSpec,List.length_append,List.length_singleton]
  constructor
  · split <;> simp [Nat.le_succ_of_le bound]
  intro n hn
  by_cases before : n ≤ events.length
  · rw [List.take_append_of_le_length before]
    obtain ⟨active,ok,le,eq,lt⟩ := all n before
    refine ⟨active,ok,?_⟩
    split
    · simp only
      omega
    · exact ⟨le,eq,lt⟩
  · have last : n = (events ++ [e]).length := by simp; omega
    rw [last,List.take_length]
    refine ⟨final,hit,?_⟩
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,List.length_append,
      List.length_singleton]
    split
    · simp
    · omega

private theorem measure_spec {initial final : List (Track C I)} {events : List (Playback C I)}
    (hit : run initial events = .ok final) :
    (measure cost initial events).index = events.length ∧
    (measure cost initial events).persistent = (final.map cost).sum ∧
    PeakSpec cost initial events (measure cost initial events).best := by
  rw [← List.reverse_reverse events] at hit ⊢
  generalize events.reverse = xs at hit ⊢
  induction xs generalizing final with
  | nil =>
    simp only [List.reverse_nil] at hit ⊢
    unfold run at hit
    split at hit
    · rename_i nd
      simp [runFrom] at hit
      subst final
      simp [measure,PeakSpec,run,nd,runFrom,demand]
    · contradiction
  | cons e rest ih =>
    rw [List.reverse_cons] at hit ⊢
    have ok := hit
    unfold run at ok
    split at ok
    · rename_i nd
      obtain ⟨active,left,step⟩ := splitLast ok
      obtain ⟨len,live,prev⟩ := ih (final := active) (by simp [run,nd,left])
      rw [step_measure cost step len live]
      exact ⟨by simp,rfl,extend_peak cost prev hit⟩
    · contradiction

theorem peak_sound {initial : List (Track C I)} {events : List (Playback C I)} {p : Peak}
    (hit : peak cost initial events = .ok p) : PeakSpec cost initial events p := by
  unfold peak at hit
  split at hit
  · contradiction
  · rename_i final ok
    cases hit
    exact (measure_spec cost ok).2.2

/-- A budget covers the peak exactly when it covers every prefix of the log. -/
theorem peak_le_iff {initial : List (Track C I)} {events : List (Playback C I)} {p : Peak}
    (hit : peak cost initial events = .ok p) (limit : Nat) :
    p.load ≤ limit ↔ ∀ n ≤ events.length, ∀ active, run initial (events.take n) = .ok active →
      demand cost active (events.take n).getLast? ≤ limit := by
  obtain ⟨bound,all⟩ := peak_sound cost hit
  constructor
  · intro le n hn active ok
    obtain ⟨found,eq,below,_⟩ := all n hn
    rw [ok] at eq
    cases eq
    exact Nat.le_trans below le
  · intro le
    obtain ⟨active,ok,_,eq,_⟩ := all p.index bound
    rw [← eq rfl]
    exact le _ bound _ ok

/-- A broken log takes priority over every numeric measurement in a maximum search. -/
inductive Load where
  | valid (amount : Nat)
  | invalid
  deriving Repr, DecidableEq, Hashable

private def Load.within : Load → Load → Bool
  | .valid a, .valid b => decide (a ≤ b)
  | .invalid, .valid _ => false
  | _, .invalid => true

instance : LE Load := ⟨fun a b => a.within b = true⟩
instance : DecidableLE Load := fun a b => inferInstanceAs (Decidable (a.within b = true))

/-- Score a complete transition. Check both endpoints before reporting a numeric peak. -/
def load (initial target : List (Track C I)) (events : List (Playback C I)) : Load :=
  match audit initial target events with
  | some _ => .invalid
  | none => .valid (measure cost initial events).best.load

theorem load_le_iff (initial target : List (Track C I)) (events : List (Playback C I))
    (limit : Nat) :
    load cost initial target events ≤ .valid limit ↔
      audit initial target events = none ∧
      ∀ n ≤ events.length, ∀ active, run initial (events.take n) = .ok active →
        demand cost active (events.take n).getLast? ≤ limit := by
  change Load.within _ _ = true ↔ _
  cases h : audit initial target events with
  | some issue => simp [load,h,Load.within]
  | none =>
    obtain ⟨final,hit,_⟩ := (audit_iff _ _ _).mp h
    have found : peak cost initial events = .ok (measure cost initial events).best := by
      simp [peak,hit]
    simp [load,h,Load.within,peak_le_iff cost found]

/-- Persistent tracks and the command at the earliest peak. A cue appears only in command. -/
structure Snapshot (C I : Type) where
  peak : Peak
  active : List (Track C I)
  command : Option (Playback C I)
  deriving Repr, DecidableEq

/-- Recover the tracks contributing to a transition score or the error that invalidated it. -/
def explain (initial target : List (Track C I)) (events : List (Playback C I)) :
    Except (PlaybackIssue C I) (Snapshot C I) :=
  match audit initial target events with
  | some issue => .error issue
  | none =>
    let best := (measure cost initial events).best
    let part := events.take best.index
    match run initial part with
    | .error issue => .error issue
    | .ok active => .ok ⟨best,active,part.getLast?⟩

def summary : Except (PlaybackIssue C I) (Snapshot C I) → Load
  | .error _ => .invalid
  | .ok snap => .valid snap.peak.load

theorem explain_sound (initial target : List (Track C I)) (events : List (Playback C I)) :
    match explain cost initial target events with
    | .error issue => audit initial target events = some issue
    | .ok snap =>
      let part := events.take snap.peak.index
      audit initial target events = none ∧ peak cost initial events = .ok snap.peak ∧
      run initial part = .ok snap.active ∧ part.getLast? = snap.command ∧
      demand cost snap.active snap.command = snap.peak.load := by
  unfold explain
  cases h : audit initial target events with
  | some issue => rfl
  | none =>
    obtain ⟨final,hit,_⟩ := (audit_iff _ _ _).mp h
    have found : peak cost initial events = .ok (measure cost initial events).best := by
      simp [peak,hit]
    obtain ⟨bound,all⟩ := peak_sound cost found
    obtain ⟨active,ok,_,eq,_⟩ := all _ bound
    simp only [ok]
    simp [found,eq rfl]

theorem explain_load (initial target : List (Track C I)) (events : List (Playback C I)) :
    summary (explain cost initial target events) = load cost initial target events := by
  have spec := explain_sound cost initial target events
  cases h : explain cost initial target events with
  | error issue =>
    rw [h] at spec
    change audit initial target events = some issue at spec
    simp [summary,load,spec]
  | ok snap =>
    rw [h] at spec
    obtain ⟨clean,found,_⟩ := spec
    obtain ⟨final,hit,_⟩ := (audit_iff _ _ _).mp clean
    simp [peak,hit] at found
    simp [summary,load,clean,found]

private theorem reindex {active final : List (Track C I)} {events : List (Playback C I)}
    {i : Nat} (hit : runFrom active i events = .ok final) (j : Nat) :
    runFrom active j events = .ok final := by
  induction events generalizing active i j with
  | nil => exact hit
  | cons event rest ih =>
    cases event with
    | once _ => exact ih (i := i+1) hit (j+1)
    | start x | stop x =>
      simp only [runFrom] at hit ⊢
      split at hit <;> first | contradiction | simp only [*,ite_true,ite_false]; exact ih hit _

/-- Two valid logs can be concatenated when the first leaves the second's starting tracks. -/
theorem run_append {active mid final : List (Track C I)} {xs ys : List (Playback C I)}
    (left : run active xs = .ok mid) (right : run mid ys = .ok final) :
    run active (xs ++ ys) = .ok final := by
  unfold run at *
  split at left
  · split at right
    · rw [ite_eq_left (by assumption)]
      exact append_ok 1 left (reindex right)
    · contradiction
  · contradiction

theorem run_nodup {active final : List (Track C I)} {events : List (Playback C I)}
    (hit : run active events = .ok final) : final.Nodup := by
  unfold run at hit
  split at hit
  · exact unique (by assumption) hit
  · contradiction

/-- Stop removed tracks in source order, start new tracks in target order, then play cues. -/
def transition (before after shots : List (Track C I)) : List (Playback C I) :=
  (before.filter (!after.contains ·)).map stop ++
    (after.filter (!before.contains ·)).map start ++ shots.map once

/-- The active tracks can start in any permutation of the declared source. -/
theorem run_transition {active src dst : List (Track C I)} (shots : List (Track C I))
    (same : active.Perm src) (before : src.Nodup) (after : dst.Nodup) :
    ∃ final, run active (transition src dst shots) = .ok final ∧ final.Perm dst := by
  let obsolete := src.filter (!dst.contains ·)
  let added := dst.filter (!src.contains ·)
  have sub : obsolete ⊆ active := fun _ h => same.mem_iff.mpr (List.mem_filter.mp h).1
  obtain ⟨mid,left,nd,mem⟩ := stops active obsolete (same.nodup_iff.mpr before)
    (before.sublist List.filter_sublist) sub
  have fresh : ∀ x ∈ added, x ∉ mid := by
    simp [added,mem,same.mem_iff]
    grind
  obtain ⟨final,right,ok,done⟩ := starts mid added nd
    (after.sublist List.filter_sublist) fresh
  refine ⟨final,?_,?_⟩
  · unfold run
    rw [ite_eq_left (same.nodup_iff.mpr before)]
    exact append_ok 1 (append_ok 1 (left 1) right) (cues final shots)
  rw [List.perm_ext_iff_of_nodup ok after]
  intro x
  simp [done,mem,obsolete,added,same.mem_iff]
  grind

end Playback
end Gamelib
