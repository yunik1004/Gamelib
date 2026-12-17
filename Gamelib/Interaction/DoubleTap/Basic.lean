import Gamelib.Interaction.DoubleTap.Timing
import Gamelib.Interaction.Hold.Controller
import Gamelib.Interaction.TimedRun

/-! Pair releases independently by key and validate input timestamps. -/

namespace Gamelib.DoubleTap

inductive Gesture where
  | single | double | hold | again
  deriving Repr, DecidableEq

variable {K : Type} [DecidableEq K] (config : K → Hold) (gap : K → Option Nat)

abbrev State (K : Type) := Hold.State K × Timeline Nat K
abbrev Output (K : Type) := Timed Nat (K × Gesture)

namespace Internal

abbrev Batch (K : Type) := Change (Timeline Nat K) (Output K)

def collect (acc : Batch K) (e : Timed Nat (K × Hold.Gesture)) : Batch K :=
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

def process (pending : Timeline Nat K) (t : Nat)
    (events : Timeline Nat (K × Hold.Gesture)) : Batch K :=
  let expired := (pending.filter fun p => p.atTime ≤ t).mergeSort Timed.noLater
  let waiting := pending.filter fun p => t < p.atTime
  let out := events.foldl (collect gap) ⟨waiting,[]⟩
  let singles := expired.map fun p => (⟨p.atTime,p.event,.single⟩ : Output K)
  ⟨out.state,singles.merge out.signals.reverse Timed.noLater⟩

def finish (pending : Timeline Nat K) (input : Timed Nat (Hold.Input K))
    (out : Change (Hold.State K) (Timed Nat (K × Hold.Gesture))) :
    Change (State K) (Output K) :=
  match input.event with
  | .cancel => ⟨(out.state,[]),[]⟩
  | _ =>
    let batch := process gap pending input.atTime out.signals
    ⟨(out.state,batch.state),batch.signals⟩

theorem fold_times (b : Batch K) (es : Timeline Nat (K × Hold.Gesture)) :
    ((es.foldl (collect gap) b).signals.reverse.map Timed.atTime).Sublist
      (b.signals.reverse.map Timed.atTime ++ es.map Timed.atTime) := by
  induction es generalizing b with
  | nil => simp
  | cons e es ih =>
    have step : ((collect gap b e).signals.reverse.map Timed.atTime).Sublist
        (b.signals.reverse.map Timed.atTime ++ [e.atTime]) := by
      obtain ⟨t,j,g⟩ := e
      cases g with
      | hold | again => simp [collect]
      | tap =>
        cases h : gap j with
        | none => simp [collect,h]
        | some n => simp [collect,h]; split <;> simp
    exact (ih _).trans (by simpa using step.append_right (es.map Timed.atTime))

end Internal

open Internal

/-- Pair short releases on each key. A gap of n includes the tick n after the
first release. A single fires one tick later. None emits singles immediately.
Cancellation drops pending taps as well as held keys. -/
def system : System (State K) (Timed Nat (Hold.Input K)) (Output K) where
  initial := ((Hold.system config).initial,[])
  step s input := ((Hold.system config).step s.1 input).map (finish gap s.2 input)

theorem step_eq (s : State K) (input : Timed Nat (Hold.Input K)) :
    (system config gap).step s input =
      ((Hold.system config).step s.1 input).map (finish gap s.2 input) := rfl

theorem step_isSome (s : State K) (input : Timed Nat (Hold.Input K)) :
    ((system config gap).step s input).isSome ↔ s.1.now ≤ input.atTime := by
  rw [step_eq,Option.isSome_map,Hold.step_isSome]

theorem cancel (s : State K) {t : Nat} (le : s.1.now ≤ t) :
    (system config gap).step s ⟨t,.cancel⟩ = some ⟨(⟨t,[]⟩,[]),[]⟩ := by
  simp [step_eq,Hold.system,finish,Nat.not_lt_of_ge le]

theorem step_now {s : State K} {i : Timed Nat (Hold.Input K)}
    {out : Change (State K) (Output K)}
    (ok : (system config gap).step s i = some out) : out.state.1.now = i.atTime := by
  rw [step_eq] at ok
  obtain ⟨raw,hr,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold finish
  split <;> exact Hold.step_now config hr

theorem runFrom_isSome (s : State K) (xs : Timeline Nat (Hold.Input K)) :
    ((system config gap).runFrom s xs).isSome ↔
      (∀ i ∈ xs, s.1.now ≤ i.atTime) ∧ xs.Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  (system config gap).runFrom_timed_iff (fun s => s.1.now)
    (step_isSome config gap) (step_now config gap) s xs

theorem replay_isSome (xs : Timeline Nat (Hold.Input K)) :
    ((system config gap).replay xs).isSome ↔ xs.Pairwise (fun a b => a.atTime ≤ b.atTime) := by
  rw [System.replay,runFrom_isSome]
  exact and_iff_right (fun _ _ => Nat.zero_le _)

theorem replay_ordered (xs : Timeline Nat (Hold.Input K))
    (ordered : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    ((system config gap).replay xs).isSome :=
  (replay_isSome config gap xs).mpr ordered

theorem initial_eq :
    (system config gap).initial = (⟨0,[]⟩,[]) := rfl

theorem idle_tick {a b : Nat} (le : a ≤ b) :
    (system config gap).step (⟨a,[]⟩,[]) ⟨b,.tick⟩ = some ⟨(⟨b,[]⟩,[]),[]⟩ := by
  simp [step_eq,Hold.system,Hold.due,Nat.not_lt_of_ge le,finish,process]

end Gamelib.DoubleTap
