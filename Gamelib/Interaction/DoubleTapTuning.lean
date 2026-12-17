import Gamelib.Interaction.DoubleTap.Replay
import Gamelib.Interaction.DoubleTapTuning.Trials

/-! Translate timed tap groups into trials and forecast their replay. -/

namespace Gamelib.DoubleTap

variable {K Id : Type}

/-- A single release or a pair on one key. Measure the first delay from
the preceding group's last release, or from the start of the recording. -/
structure Group (Id : Type) where
  id : Id
  delay : Nat
  second : Option Nat := none
  deriving Repr, DecidableEq

namespace Group

def kind (x : Group Id) : Gesture :=
  if x.second.isSome then .double else .single

/-- Convert a grouping to independent constraints. A double consumes its
second release, so the next group's delay imposes no limit on that double. -/
def trialsFor (k : K) : List (Group Id) → List (Trial K Id)
  | [] => []
  | x :: xs =>
    match x.second with
    | some d => ⟨x.id,k,.pair d⟩ :: trialsFor k xs
    | none =>
      match xs with
      | [] => []
      | y :: ys => ⟨x.id,k,.separate y.delay⟩ :: trialsFor k (y :: ys)

private def trialsLoop (key : K) (acc : List (Trial K Id)) :
    List (Group Id) → List (Trial K Id)
  | [] => acc.reverse
  | x :: xs =>
    match x.second with
    | some d => trialsLoop key (⟨x.id,key,.pair d⟩ :: acc) xs
    | none =>
      match xs with
      | [] => acc.reverse
      | y :: ys => trialsLoop key (⟨x.id,key,.separate y.delay⟩ :: acc) (y :: ys)

private theorem trialsLoop_eq (key : K) (acc : List (Trial K Id)) (groups : List (Group Id)) :
    trialsLoop key acc groups = acc.reverse ++ trialsFor key groups := by
  induction groups generalizing acc with
  | nil => simp [trialsLoop,trialsFor]
  | cons x xs ih =>
    cases xs <;> cases h : x.second <;>
      simp [trialsLoop,trialsFor,h,ih]

private def trialsFast (key : K) (groups : List (Group Id)) := trialsLoop key [] groups

@[csimp] private theorem trialsFor_eq : @trialsFor = @trialsFast := by
  funext K Id key groups
  simp [trialsFast,trialsLoop_eq]

/-- Generate raw input and flush the final single at its deadline. -/
def inputs (k : K) (wait : Nat) (a : Nat) : List (Group Id) → Timeline Nat (Hold.Input K)
  | [] => [⟨a+wait,.tick⟩]
  | x :: xs =>
    let t := a+x.delay
    tap k t ++ match x.second with
    | none => inputs k wait t xs
    | some d => tap k (t+d) ++ inputs k wait (t+d) xs

private def inputsLoop (k : K) (wait a : Nat) (acc : Timeline Nat (Hold.Input K)) :
    List (Group Id) → Timeline Nat (Hold.Input K)
  | [] => acc.reverseAux [⟨a+wait,.tick⟩]
  | x :: xs =>
    let t := a+x.delay
    let acc := (tap k t).reverseAux acc
    match x.second with
    | none => inputsLoop k wait t acc xs
    | some d => inputsLoop k wait (t+d) ((tap k (t+d)).reverseAux acc) xs

private theorem inputsLoop_eq (k : K) (wait a : Nat) (acc : Timeline Nat (Hold.Input K))
    (xs : List (Group Id)) :
    inputsLoop k wait a acc xs = acc.reverse ++ inputs k wait a xs := by
  induction xs generalizing a acc with
  | nil => simp [inputsLoop,inputs,List.reverseAux_eq]
  | cons x xs ih => cases h : x.second <;> simp [inputsLoop,inputs,h,ih,List.reverseAux_eq]

private def inputsFast (k : K) (wait a : Nat) (xs : List (Group Id)) :=
  inputsLoop k wait a [] xs

@[csimp] private theorem inputs_eq : @inputs = @inputsFast := by
  funext K Id k wait a xs
  simp [inputsFast,inputsLoop_eq]

variable [DecidableEq K] (config : K → Hold) (gap : K → Option Nat) (k : K)

/-- The constraints characterize the gesture order of the complete recording. -/
theorem trialsFor_iff (xs : List (Group Id)) (a : Nat) :
    (∀ t ∈ trialsFor k xs, t.want.fits (gap t.key)) ↔
      gestures config gap a (inputs k (latency (gap k)) a xs) = some (xs.map kind) := by
  induction xs generalizing a with
  | nil => simp [trialsFor,inputs,gestures_tick]
  | cons x xs ih =>
    have le := Nat.le_add_right a x.delay
    cases h : x.second with
    | some d =>
      rw [trialsFor.eq_def,inputs]
      simp only [h,List.forall_mem_cons,Requirement.fits.eq_1,List.map_cons,kind,Option.isSome_some,
        ↓reduceIte,← List.append_assoc]
      by_cases lt : d < latency (gap k)
      · rw [gestures_pair config gap k le lt,ih (a+x.delay+d)]
        simp [lt,Option.map_eq_some_iff]
      · rw [gestures_separate config gap k le (Nat.le_of_not_lt lt)]
        simp [lt,Option.map_eq_some_iff]
    | none =>
      cases xs with
      | nil =>
        simp [trialsFor,h,inputs,gestures_last config gap k le,kind]
      | cons y ys =>
        rw [trialsFor,inputs]
        simp only [h,List.forall_mem_cons,Requirement.fits.eq_2,List.map_cons,kind,Option.isSome_none,
          Bool.false_eq_true,↓reduceIte]
        rw [inputs,← List.append_assoc]
        by_cases lt : y.delay < latency (gap k)
        · rw [gestures_pair config gap k le lt]
          simp [Nat.not_le_of_gt lt,Option.map_eq_some_iff]
        · have late := Nat.le_of_not_lt lt
          rw [gestures_separate config gap k le late,ih (a+x.delay),inputs]
          simp [late,Option.map_eq_some_iff,kind]

/-- Expected signals and final idle state for the requested grouping.
A single's deadline does not shift the next release. -/
def forecast (key : K) (wait a : Nat) : List (Group Id) → Change (State K) (Output K)
  | [] => ⟨(⟨a+wait,[]⟩,[]),[]⟩
  | x :: xs =>
    let t := a+x.delay
    match x.second with
    | none => prepend ⟨t+wait,key,.single⟩ (forecast key wait t xs)
    | some d => prepend ⟨t+d,key,.double⟩ (forecast key wait (t+d) xs)

private def forecastLoop (key : K) (wait a : Nat) (acc : List (Output K)) :
    List (Group Id) → Change (State K) (Output K)
  | [] => ⟨(⟨a+wait,[]⟩,[]),acc.reverse⟩
  | x :: xs =>
    let t := a+x.delay
    match x.second with
    | none => forecastLoop key wait t (⟨t+wait,key,.single⟩ :: acc) xs
    | some d => forecastLoop key wait (t+d) (⟨t+d,key,.double⟩ :: acc) xs

omit [DecidableEq K] in
private theorem forecastLoop_eq (k : K) (wait a : Nat) (acc : List (Output K))
    (xs : List (Group Id)) :
    forecastLoop k wait a acc xs =
      {forecast k wait a xs with signals := acc.reverse ++ (forecast k wait a xs).signals} := by
  induction xs generalizing a acc with
  | nil => simp [forecastLoop,forecast]
  | cons x xs ih => cases h : x.second <;> simp [forecastLoop,forecast,h,ih,prepend]

private def forecastFast (k : K) (wait a : Nat) (xs : List (Group Id)) :=
  forecastLoop k wait a [] xs

@[csimp] private theorem forecast_eq : @forecast = @forecastFast := by
  funext K Id k wait a xs
  simp [forecastFast,forecastLoop_eq]

omit [DecidableEq K] in
theorem forecast_kinds (key : K) (wait a : Nat) (xs : List (Group Id)) :
    (forecast key wait a xs).signals.map (fun e => e.event.2) = xs.map kind := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => cases h : x.second <;> simp [forecast,prepend,h,kind,ih]

/-- Matching the requested groups fixes all signal timestamps and leaves
no held key or pending tap after the final tick. -/
theorem forecast_iff (xs : List (Group Id)) (a : Nat) :
    (∀ t ∈ trialsFor k xs, t.want.fits (gap t.key)) ↔
      fromIdle config gap a (inputs k (latency (gap k)) a xs) =
        some (forecast k (latency (gap k)) a xs) := by
  constructor
  · induction xs generalizing a with
    | nil => simp [inputs,forecast,fromIdle_tick]
    | cons x xs ih =>
      have le := Nat.le_add_right a x.delay
      intro fits
      cases h : x.second with
      | some d =>
        rw [trialsFor.eq_def] at fits
        simp only [h,List.forall_mem_cons,Requirement.fits.eq_1] at fits
        rw [inputs,forecast]
        simp only [h,← List.append_assoc]
        rw [fromIdle_pair config gap k le fits.1,ih _ fits.2]
        rfl
      | none =>
        cases xs with
        | nil => simp [inputs,forecast,prepend,h,fromIdle_last config gap k le]
        | cons y ys =>
          rw [trialsFor] at fits
          simp only [h,List.forall_mem_cons,Requirement.fits.eq_2] at fits
          have next := ih (a+x.delay) fits.2
          rw [inputs] at next
          rw [inputs,forecast]
          simp only [h]
          rw [inputs,← List.append_assoc,fromIdle_separate config gap k le fits.1,next]
          rfl
  · intro run
    rw [trialsFor_iff config gap k xs a]
    simp [gestures,run,forecast_kinds]

/-- Any successful fit that includes these trials reproduces the requested
groups, even when other recordings or latency limits constrain the same key. -/
theorem tune_replay (xs : List (Group Id)) (ts : List (Trial K Id))
    (included : trialsFor k xs ⊆ ts) {out : K → Option Nat} (ok : tune gap ts = .ok out) :
    let raw := inputs k (latency (out k)) 0 xs
    ((system config out).replay raw).map (fun result =>
      result.signals.map fun e => e.event.2) = some (xs.map kind) := by
  have spec := tune_spec gap ts
  rw [ok] at spec
  exact (trialsFor_iff config out k xs 0).mp fun t m => spec.1 t (included m)

/-- A fitted controller reproduces the full forecast, including the final clock. -/
theorem tune_forecast (xs : List (Group Id)) (ts : List (Trial K Id))
    (included : trialsFor k xs ⊆ ts) {out : K → Option Nat} (ok : tune gap ts = .ok out) :
    let wait := latency (out k)
    (system config out).replay (inputs k wait 0 xs) = some (forecast k wait 0 xs) := by
  have spec := tune_spec gap ts
  rw [ok] at spec
  exact (forecast_iff config out k xs 0).mp fun t m => spec.1 t (included m)

/-- Press durations for a group's first and optional second releases. -/
structure Durations where
  first : Nat
  second : Nat := 0
  deriving Repr, DecidableEq

structure Stroke (Id : Type) where
  id : Id
  second : Bool
  elapsed : Nat
  duration : Nat
  deriving Repr, DecidableEq

inductive Issue where
  | overlap
  | hold
  deriving Repr, DecidableEq

namespace Stroke

def issue (threshold : Nat) (s : Stroke Id) : Option Issue :=
  if s.elapsed < s.duration then some .overlap
  else if threshold ≤ s.duration then some .hold
  else none

theorem issue_none_iff (threshold : Nat) (s : Stroke Id) :
    issue threshold s = none ↔ s.duration ≤ s.elapsed ∧ s.duration < threshold := by
  unfold issue
  split <;> simp <;> omega

def instant (k : K) (wait a : Nat) : List (Stroke Id) → Timeline Nat (Hold.Input K)
  | [] => [⟨a+wait,.tick⟩]
  | s :: ss => tap k (a+s.elapsed) ++ instant k wait (a+s.elapsed) ss

def record (k : K) (threshold wait a : Nat) : List (Stroke Id) →
    Except (Stroke Id × Issue) (Timeline Nat (Hold.Input K))
  | [] => .ok [⟨a+wait,.tick⟩]
  | s :: ss =>
    match s.issue threshold with
    | some err => .error (s,err)
    | none =>
      let stop := a+s.elapsed
      (record k threshold wait stop ss).map (press k (stop-s.duration) stop ++ ·)

private def instantLoop (k : K) (wait a : Nat) (rev : Timeline Nat (Hold.Input K)) :
    List (Stroke Id) → Timeline Nat (Hold.Input K)
  | [] => rev.reverseAux [⟨a+wait,.tick⟩]
  | s :: ss =>
    let stop := a+s.elapsed
    instantLoop k wait stop ((tap k stop).reverseAux rev) ss

private def instantFast (k : K) (wait a : Nat) (ss : List (Stroke Id)) :=
  instantLoop k wait a [] ss

@[csimp] private theorem instant_eq : @instant = @instantFast := by
  funext K Id k wait a ss
  have loop (rev : Timeline Nat (Hold.Input K)) :
      instantLoop k wait a rev ss = rev.reverse ++ instant k wait a ss := by
    induction ss generalizing a rev with
    | nil => simp [instantLoop,instant,List.reverseAux_eq]
    | cons s ss ih => simp [instantLoop,ih,instant,List.reverseAux_eq]
  simpa [instantFast] using (loop []).symm

private def recordLoop (k : K) (threshold wait a : Nat) (rev : Timeline Nat (Hold.Input K)) :
    List (Stroke Id) → Except (Stroke Id × Issue) (Timeline Nat (Hold.Input K))
  | [] => .ok (rev.reverseAux [⟨a+wait,.tick⟩])
  | s :: ss =>
    match s.issue threshold with
    | some err => .error (s,err)
    | none =>
      let stop := a+s.elapsed
      recordLoop k threshold wait stop ((press k (stop-s.duration) stop).reverseAux rev) ss

private def recordFast (k : K) (threshold wait a : Nat) (ss : List (Stroke Id)) :=
  recordLoop k threshold wait a [] ss

@[csimp] private theorem record_eq : @record = @recordFast := by
  funext K Id k threshold wait a ss
  have loop (rev : Timeline Nat (Hold.Input K)) :
      recordLoop k threshold wait a rev ss =
        (record k threshold wait a ss).map (rev.reverse ++ ·) := by
    induction ss generalizing a rev with
    | nil => simp [recordLoop,record,Except.map,List.reverseAux_eq]
    | cons s ss ih =>
      rw [recordLoop,record]
      cases h : s.issue threshold with
      | some err => rfl
      | none =>
        simp only [ih]
        cases record k threshold wait (a+s.elapsed) ss <;> simp [Except.map,List.reverseAux_eq]
  rw [recordFast,loop]
  cases record k threshold wait a ss <;> rfl

omit [DecidableEq K] in
theorem record_spec (threshold wait a : Nat) (ss : List (Stroke Id)) :
    match record k threshold wait a ss with
    | .ok _ => ∀ s ∈ ss, s.duration ≤ s.elapsed ∧ s.duration < threshold
    | .error (s,why) => s.issue threshold = some why ∧
        ∃ before after, ss = before ++ s :: after ∧ ∀ x ∈ before, x.issue threshold = none := by
  induction ss generalizing a with
  | nil => simp [record]
  | cons s ss ih =>
    rw [record]
    cases h : s.issue threshold with
    | some why => exact ⟨h,[],ss,rfl,by simp⟩
    | none =>
      dsimp only
      have spec := ih (a+s.elapsed)
      cases r : record k threshold wait (a+s.elapsed) ss <;> rw [r] at spec
      · rename_i err
        obtain ⟨x,why⟩ := err
        obtain ⟨bad,before,after,eq,ok⟩ := spec
        exact ⟨bad,s::before,after,by simp [eq],by simp [h]; exact ok⟩
      · simp only [Except.map,List.forall_mem_cons]
        exact ⟨(issue_none_iff ..).mp h,spec⟩

theorem run_record (wait a : Nat) (ss : List (Stroke Id)) {raw : Timeline Nat (Hold.Input K)}
    (ok : record k (config k).delay wait a ss = .ok raw)
    {ps : Timeline Nat K} (pending : Pending k ps) :
    (system config gap).runFrom (⟨a,[]⟩,ps) raw =
      (system config gap).runFrom (⟨a,[]⟩,ps) (instant k wait a ss) := by
  induction ss generalizing a raw ps with
  | nil => cases ok; rfl
  | cons s ss ih =>
    rw [record] at ok
    cases h : s.issue (config k).delay <;> rw [h] at ok
    · have valid := (issue_none_iff ..).mp h
      dsimp only at ok
      cases r : record k (config k).delay wait (a+s.elapsed) ss <;> rw [r] at ok
      · cases ok
      · cases ok
        rw [instant]
        apply run_short config gap k (by omega) (by omega) (by omega) pending
        exact fun _ m => ih _ r m
    · cases ok

end Stroke

def strokes (durations : Id → Durations) : List (Group Id) → List (Stroke Id)
  | [] => []
  | x :: xs =>
    let lengths := durations x.id
    ⟨x.id,false,x.delay,lengths.first⟩ :: match x.second with
    | none => strokes durations xs
    | some d => ⟨x.id,true,d,lengths.second⟩ :: strokes durations xs

private def strokesFast (durations : Id → Durations) (groups : List (Group Id)) :=
  groups.flatMap fun x =>
    let lengths := durations x.id
    Stroke.mk x.id false x.delay lengths.first :: match x.second with
    | none => []
    | some d => [⟨x.id,true,d,lengths.second⟩]

@[csimp] private theorem strokes_eq : @strokes = @strokesFast := by
  funext Id durations groups
  unfold strokesFast
  induction groups with
  | nil => rfl
  | cons x xs ih => cases h : x.second <;> simp [strokes,h,ih]

variable (durations : Id → Durations) (xs : List (Group Id))

/-- Generate nonoverlapping presses with the specified release times.
Reject the first overlap or press that reaches the hold deadline. -/
def recording (a : Nat) :=
  Stroke.record k (config k).delay (latency (gap k)) a (strokes durations xs)

omit [DecidableEq K] in
theorem instant_eq (wait a : Nat) :
    Stroke.instant k wait a (strokes durations xs) = inputs k wait a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => cases h : x.second <;> simp [strokes,Stroke.instant,inputs,h,ih]

/-- Varying press durations within the tap window preserves timestamps,
gesture kinds and the final state, even if a single expires during a press. -/
theorem recording_eq (a : Nat) {raw : Timeline Nat (Hold.Input K)}
    (ok : recording config gap k durations xs a = .ok raw) :
    fromIdle config gap a raw =
      fromIdle config gap a (inputs k (latency (gap k)) a xs) := by
  rw [← instant_eq k durations xs]
  exact Stroke.run_record config gap k _ _ _ ok (.inl rfl)

/-- The release trials characterize the full output of any accepted recording. -/
theorem recording_iff (a : Nat) {raw : Timeline Nat (Hold.Input K)}
    (ok : recording config gap k durations xs a = .ok raw) :
    (∀ t ∈ trialsFor k xs, t.want.fits (gap t.key)) ↔
      fromIdle config gap a raw = some (forecast k (latency (gap k)) a xs) := by
  rw [recording_eq config gap k durations xs a ok,forecast_iff config gap k xs a]

omit [DecidableEq K] in
theorem forecast_idle (wait a : Nat) :
    ∃ t, (forecast k wait a xs).state = (⟨t,[]⟩,[]) := by
  induction xs generalizing a with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    cases h : x.second with
    | none => simpa [forecast,h,prepend] using ih (a+x.delay)
    | some d => simpa [forecast,h,prepend] using ih (a+x.delay+d)

omit [DecidableEq K] in
theorem Stroke.record_shape (threshold wait a : Nat) (ss : List (Stroke Id))
    {raw : Timeline Nat (Hold.Input K)} (ok : Stroke.record k threshold wait a ss = .ok raw) :
    raw ≠ [] ∧ (raw.Pairwise fun i j => i.atTime ≤ j.atTime) ∧
      ∀ i ∈ raw, a ≤ i.atTime ∧ (i.event = .tick ∨ ∃ down, i.event = .key ⟨k,down⟩) := by
  induction ss generalizing a raw with
  | nil => cases ok; simp
  | cons s ss ih =>
    rw [Stroke.record] at ok
    cases h : s.issue threshold <;> rw [h] at ok
    · have valid := (Stroke.issue_none_iff ..).mp h
      dsimp only at ok
      cases r : Stroke.record k threshold wait (a+s.elapsed) ss <;> rw [r] at ok
      · cases ok
      · cases ok
        obtain ⟨_,sorted,info⟩ := ih _ r
        simp [press,Hold.press,sorted]
        refine ⟨⟨fun i m => Nat.le_trans (info i m).1 (Nat.le_add_right ..),
          fun i m => (info i m).1⟩,by omega,?_⟩
        intro i m
        have hi := info i m
        simp at hi
        exact ⟨Nat.le_trans (Nat.le_add_right ..) hi.1,hi.2⟩
    · cases ok

end Group

end Gamelib.DoubleTap
