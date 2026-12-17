import Gamelib.Interaction.TimedRun
import Gamelib.Interaction.Hold.Controller

namespace Gamelib

namespace Hold
variable {K : Type} [DecidableEq K] (config : K → Hold)

theorem runFrom_isSome (s : State K) (xs : Timeline Nat (Input K)) :
    ((system config).runFrom s xs).isSome ↔
      (∀ i ∈ xs, s.now ≤ i.atTime) ∧ xs.Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  (system config).runFrom_timed_iff State.now (step_isSome config) (step_now config) s xs

theorem replay_isSome (xs : Timeline Nat (Input K)) :
    ((system config).replay xs).isSome ↔ xs.Pairwise (fun a b => a.atTime ≤ b.atTime) := by
  rw [System.replay,runFrom_isSome]
  exact and_iff_right (fun _ _ => Nat.zero_le _)

theorem replay_ordered (xs : Timeline Nat (Input K))
    (ordered : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    ((system config).replay xs).isSome :=
  (replay_isSome config xs).mpr ordered

theorem skip_tick (s : State K) {b : Nat} {i : Timed Nat (Input K)}
    (ab : s.now ≤ b) (bc : b ≤ i.atTime) (keep : i.event ≠ .cancel)
    (rest : Timeline Nat (Input K)) :
    (system config).runFrom s (⟨b,.tick⟩ :: i :: rest) =
      (system config).runFrom s (i :: rest) := by
  obtain ⟨out,next,both,_⟩ := after_tick config s ab bc keep
  have tick : (system config).step s ⟨b,.tick⟩ =
      some ⟨⟨b,s.held⟩,due config s.now b s.held⟩ := by
    simp [system,Nat.not_lt_of_ge ab]
  cases tail : (system config).runFrom out.state rest <;>
    simp [System.runFrom,tick,next,both,tail]

private def canSkip (now : Nat) (i : Timed Nat (Hold.Input K))
    (rest : Timeline Nat (Hold.Input K)) : Bool :=
  match i.event,rest with
  | .tick,j :: _ => now ≤ i.atTime && i.atTime ≤ j.atTime && j.event != .cancel
  | _,_ => false

/-- Remove intermediate ticks while keeping a final tick, the last tick
before cancellation and any update needed to detect a backward timestamp. -/
def compactFrom (now : Nat) : Timeline Nat (Hold.Input K) → Timeline Nat (Hold.Input K)
  | [] => []
  | i :: rest =>
    if canSkip now i rest then compactFrom now rest
    else i :: compactFrom i.atTime rest

/-- Compact a recording for replay from the initial state. -/
def compact (xs : Timeline Nat (Hold.Input K)) := compactFrom 0 xs

theorem compactFrom_sublist (now : Nat) (xs : Timeline Nat (Hold.Input K)) :
    (compactFrom now xs).Sublist xs := by
  induction xs generalizing now with
  | nil => exact List.Sublist.refl _
  | cons i xs ih =>
    rw [compactFrom]
    split
    · exact (ih now).cons i
    · exact (ih i.atTime).cons_cons i

/-- Count key changes and cancellations independently of clock updates. -/
def nonTick (i : Timed Nat (Hold.Input K)) : Bool :=
  match i.event with
  | .tick => false
  | _ => true

/-- Compression preserves the order and multiplicity of key changes and cancellations. -/
theorem compactFrom_filter_nonTick (now : Nat) (xs : Timeline Nat (Input K)) :
    (compactFrom now xs).filter nonTick = xs.filter nonTick := by
  induction xs generalizing now with
  | nil => rfl
  | cons i xs ih =>
    rw [compactFrom,List.filter_cons]
    split
    · rename_i removed
      obtain ⟨t,e⟩ := i
      cases e <;> cases xs <;> simp [canSkip] at removed
      exact ih now
    · rw [List.filter_cons,ih]

/-- Both gesture controllers can replay the same compact recording. -/
theorem runFrom_compactFrom {S E : Type} (m : System S (Timed Nat (Input K)) E)
    (clock : S → Nat)
    (advance : ∀ {s i out}, m.step s i = some out → clock out.state = i.atTime)
    (skip : ∀ s {b : Nat} {i : Timed Nat (Input K)},
      clock s ≤ b → b ≤ i.atTime → i.event ≠ .cancel → ∀ rest,
        m.runFrom s (⟨b,.tick⟩ :: i :: rest) = m.runFrom s (i :: rest))
    (s : S) (xs : Timeline Nat (Input K)) :
    m.runFrom s (compactFrom (clock s) xs) = m.runFrom s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [compactFrom]
    split
    · rename_i remove
      rw [ih]
      obtain ⟨t,ev⟩ := i
      cases ev <;> cases xs <;> simp [canSkip] at remove
      exact (skip s remove.1.1 remove.1.2 remove.2 _).symm
    · rw [System.runFrom,System.runFrom]
      cases eq : m.step s i with
      | none => rfl
      | some out =>
        have tail := ih out.state
        rw [advance eq] at tail
        simp only [Option.bind_eq_bind,Option.bind_some,tail]

theorem compactFrom_eq (s : State K) (xs : Timeline Nat (Input K)) :
    (system config).runFrom s (compactFrom s.now xs) = (system config).runFrom s xs :=
  runFrom_compactFrom (system config) State.now (step_now config) (skip_tick config) s xs

theorem replay_compact (xs : Timeline Nat (Input K)) :
    (system config).replay (compact xs) = (system config).replay xs :=
  compactFrom_eq config (system config).initial xs

private theorem stillNeeded (now : Nat) (i : Timed Nat (Input K)) (xs : Timeline Nat (Input K))
    (keep : canSkip now i xs = false) :
    canSkip now i (compactFrom i.atTime xs) = false := by
  cases xs with
  | nil => simp [compactFrom,canSkip]
  | cons j xs =>
    rw [compactFrom]
    split
    · rename_i skip
      obtain ⟨t,e⟩ := i
      obtain ⟨u,f⟩ := j
      cases e <;> cases f <;> cases xs <;> simp [canSkip] at skip keep ⊢ <;> grind
    · cases h : i.event <;> simp [canSkip,h] at keep ⊢
      exact keep

@[simp] theorem compactFrom_idem (now : Nat) (xs : Timeline Nat (Input K)) :
    compactFrom now (compactFrom now xs) = compactFrom now xs := by
  induction xs generalizing now with
  | nil => rfl
  | cons i xs ih =>
    rw [compactFrom]
    split
    · exact ih now
    · rename_i keep
      rw [compactFrom,ite_eq_right (by simp [stillNeeded now i xs (by simpa using keep)]),ih]

@[simp] theorem compact_idem (xs : Timeline Nat (Input K)) : compact (compact xs) = compact xs :=
  compactFrom_idem 0 xs

end Hold
end Gamelib
