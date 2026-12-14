import Gamelib.Interaction.Hold

namespace Gamelib.DoubleTap

inductive Gesture where
  | single | double | hold | again
  deriving Repr, DecidableEq

variable {K : Type} [DecidableEq K] (config : K → Hold) (gap : K → Option Nat)

abbrev State (K : Type) := Hold.State K × Timeline Nat K
abbrev Output (K : Type) := Timed Nat (K × Gesture)

private def earlier {A : Type} (x y : Timed Nat A) := decide (x.atTime ≤ y.atTime)

private abbrev Batch (K : Type) := Change (Timeline Nat K) (Output K)

private def collect (acc : Batch K) (e : Timed Nat (K × Hold.Gesture)) : Batch K :=
  let key := e.event.1
  let emit := fun g => (⟨e.atTime,key,g⟩ : Output K) :: acc.signals
  match e.event.2 with
  | .hold => ⟨acc.state,emit .hold⟩
  | .again => ⟨acc.state,emit .again⟩
  | .tap =>
    match gap key with
    | none => ⟨acc.state,emit .single⟩
    | some n =>
      let same := fun p : Timed Nat K => p.event == key
      if acc.state.any same then ⟨acc.state.eraseP same,emit .double⟩
      else ⟨acc.state ++ [⟨e.atTime+n+1,key⟩],acc.signals⟩

private def process (pending : Timeline Nat K) (t : Nat)
    (events : Timeline Nat (K × Hold.Gesture)) : Batch K :=
  let expired := (pending.filter fun p => p.atTime ≤ t).mergeSort earlier
  let waiting := pending.filter fun p => t < p.atTime
  let out := events.foldl (collect gap) ⟨waiting,[]⟩
  let singles := expired.map fun p => (⟨p.atTime,p.event,.single⟩ : Output K)
  ⟨out.state,singles.merge out.signals.reverse earlier⟩

private def finish (pending : Timeline Nat K) (input : Timed Nat (Hold.Input K))
    (out : Change (Hold.State K) (Timed Nat (K × Hold.Gesture))) :
    Change (State K) (Output K) :=
  match input.event with
  | .cancel => ⟨(out.state,[]),[]⟩
  | _ =>
    let batch := process gap pending input.atTime out.signals
    ⟨(out.state,batch.state),batch.signals⟩

/-- Pair short releases on each key. A gap of n includes the tick n after the
first release. A single fires one tick later. None emits singles immediately.
Cancellation drops pending taps as well as held keys. -/
def system : System (State K) (Timed Nat (Hold.Input K)) (Output K) where
  initial := ((Hold.system config).initial,[])
  step s input := ((Hold.system config).step s.1 input).map (finish gap s.2 input)

omit [DecidableEq K] in
/-- Count the original taps represented by the emitted gestures. -/
def taps (events : List (Output K)) :=
  (events.map fun e => match e.event.2 with
    | .single => 1
    | .double => 2
    | _ => 0).sum

def isTap (e : Timed Nat (K × Hold.Gesture)) := e.event.2 == .tap

private theorem collect_count (acc : Batch K) (e : Timed Nat (K × Hold.Gesture)) :
    let out := collect gap acc e
    out.state.length + taps out.signals =
      acc.state.length + taps acc.signals + (if isTap e then 1 else 0) := by
  obtain ⟨t,key,g⟩ := e
  cases g with
  | hold | again => simp [collect,taps,isTap]
  | tap =>
    cases h : gap key with
    | none => simp [collect,taps,isTap,h]; omega
    | some n =>
      by_cases found : acc.state.any (fun p => p.event == key)
      · have pos : 0 < acc.state.length := by
          obtain ⟨x,m,_⟩ := List.any_eq_true.mp found
          exact List.length_pos_of_mem m
        simp [collect,taps,isTap,h,found,List.length_eraseP]
        omega
      · simp [collect,taps,isTap,h,found]
        omega

private theorem fold_count (events : Timeline Nat (K × Hold.Gesture)) (acc : Batch K) :
    let out := events.foldl (collect gap) acc
    out.state.length + taps out.signals =
      acc.state.length + taps acc.signals + events.countP isTap := by
  induction events generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons]
    dsimp only
    rw [ih,collect_count,List.countP_cons]
    omega

private theorem process_count (pending : Timeline Nat K) (t : Nat)
    (events : Timeline Nat (K × Hold.Gesture)) :
    let out := process gap pending t events
    out.state.length + taps out.signals = pending.length + events.countP isTap := by
  let expired := (pending.filter fun p => p.atTime ≤ t).mergeSort earlier
  let waiting := pending.filter fun p => t < p.atTime
  let out := events.foldl (collect gap) (⟨waiting,[]⟩ : Batch K)
  let singles := expired.map fun p => (⟨p.atTime,p.event,.single⟩ : Output K)
  have split : expired.length + waiting.length = pending.length := by
    unfold expired waiting
    rw [List.length_mergeSort]
    induction pending with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x.atTime ≤ t
      · simp [h,Nat.not_lt_of_ge h]; omega
      · simp [h,Nat.lt_of_not_ge h]; omega
  have total : out.state.length + taps out.signals = waiting.length + events.countP isTap := by
    simpa [taps] using fold_count gap events ⟨waiting,[]⟩
  have count : taps singles = expired.length := by simp [taps,singles,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat]
  have sum : taps (singles.merge out.signals.reverse earlier) = taps singles + taps out.signals := by
    unfold taps
    rw [((List.merge_perm_append earlier).map _).sum_nat,List.map_append,List.sum_append,
      List.map_reverse,List.sum_reverse]
  change out.state.length + taps (singles.merge out.signals.reverse earlier) = _
  rw [sum,count]
  omega

private theorem step_eq (s : State K) (input : Timed Nat (Hold.Input K)) :
    (system config gap).step s input =
      ((Hold.system config).step s.1 input).map (finish gap s.2 input) := rfl

omit [DecidableEq K] in
private theorem taps_append (xs ys : List (Output K)) :
    taps (xs ++ ys) = taps xs + taps ys := by simp [taps]

private theorem run_count (s : State K) (xs : Timeline Nat (Hold.Input K))
    (keep : ∀ x ∈ xs, x.event ≠ .cancel) :
    match (Hold.system config).runFrom s.1 xs, (system config gap).runFrom s xs with
    | none,none => True
    | some raw,some out => out.state.1 = raw.state ∧
        out.state.2.length + taps out.signals = s.2.length + raw.signals.countP isTap
    | _,_ => False := by
  induction xs generalizing s with
  | nil => simp [System.runFrom,taps]
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.forall_mem_cons.mp keep
    rw [System.runFrom,System.runFrom,step_eq]
    cases h : (Hold.system config).step s.1 x with
    | none => simp
    | some first =>
      let next := finish gap s.2 x first
      have key : next.state.1 = first.state := by
        simp [next,finish]
      have balance : next.state.2.length + taps next.signals =
          s.2.length + first.signals.countP isTap := by
        unfold next finish
        split
        · contradiction
        · exact process_count gap s.2 x.atTime first.signals
      have tail := ih next.state rest
      rw [key] at tail
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [show finish gap s.2 x first = next from rfl]
      cases a : (Hold.system config).runFrom first.state xs <;>
        cases b : (system config gap).runFrom next.state xs <;>
        simp only [a,b,Option.bind_none,Option.bind_some,Option.pure_def,
          List.countP_append,taps_append] at tail ⊢
      · exact ⟨tail.1,by omega⟩

/-- Without cancellation, each tap is pending, emitted as one single, or
consumed as one of two taps in a double. Both systems reject the same traces. -/
theorem replay_count (xs : Timeline Nat (Hold.Input K))
    (keep : ∀ x ∈ xs, x.event ≠ .cancel) :
    match (Hold.system config).replay xs, (system config gap).replay xs with
    | none,none => True
    | some raw,some out => out.state.1 = raw.state ∧
        out.state.2.length + taps out.signals = raw.signals.countP isTap
    | _,_ => False := by
  simpa only [System.replay,system,List.length_nil,Nat.zero_add] using
    run_count config gap ((Hold.system config).initial,[]) xs keep

theorem step_isSome (s : State K) (input : Timed Nat (Hold.Input K)) :
    ((system config gap).step s input).isSome ↔ s.1.now ≤ input.atTime := by
  rw [step_eq,Option.isSome_map,Hold.step_isSome]

theorem cancel (s : State K) {t : Nat} (le : s.1.now ≤ t) :
    (system config gap).step s ⟨t,.cancel⟩ = some ⟨(⟨t,[]⟩,[]),[]⟩ := by
  simp [step_eq,Hold.system,finish,Nat.not_lt_of_ge le]

end Gamelib.DoubleTap
