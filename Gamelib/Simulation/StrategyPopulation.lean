import Gamelib.Simulation.Population
import Gamelib.Core.Probability.Indexed

/-! Round a finite strategy distribution to whole players and reuse repeated rounds. -/

namespace Gamelib.Population

variable {A : Type} (p : Population)

private def allocate (total prior : Nat) (acc : List (A × Nat)) :
    List (A × Nat) → List (A × Nat)
  | [] => acc.reverse
  | (a,w) :: rest =>
    let n := p.size * (prior + w) / total - p.size * prior / total
    allocate total (prior + w) ((a,n) :: acc) rest

private theorem allocated (total prior : Nat) (acc xs : List (A × Nat)) :
    Distribution.totalWeight (p.allocate total prior acc xs) + p.size * prior / total =
    Distribution.totalWeight acc + p.size * (prior + Distribution.totalWeight xs) / total := by
  induction xs generalizing prior acc with
  | nil => simp [allocate,Distribution.totalWeight]
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    rw [allocate]
    specialize ih (prior + w) ((a,p.size * (prior + w) / total - p.size * prior / total) :: acc)
    have le := Nat.div_le_div_right
      (Nat.mul_le_mul_left p.size (Nat.le_add_right prior w)) (c := total)
    simp only [Distribution.totalWeight,List.map_cons,List.sum_cons,← Nat.add_assoc] at ih ⊢
    omega

/-- Round cumulative shares down in first occurrence order after merging equal
strategies. A row gets the difference of consecutive rounded totals. Runtime
depends on the table size and integer arithmetic, without enumerating players. -/
def counts [DecidableEq A] [Hashable A] (d : Distribution A) : List (A × Nat) :=
  let rows := d.compactIndexed.entries
  p.allocate (Distribution.totalWeight rows) 0 [] rows

theorem counts_total [DecidableEq A] [Hashable A] (d : Distribution A) :
    Distribution.totalWeight (p.counts d) = p.size := by
  have h : 0 < Distribution.totalWeight d.compactIndexed.entries := d.compactIndexed.positive
  simpa only [counts,Nat.mul_zero,Nat.zero_div,Nat.add_zero,Nat.zero_add,
    show Distribution.totalWeight ([] : List (A × Nat)) = 0 from rfl,
    Nat.mul_div_cancel p.size h] using
      p.allocated (Distribution.totalWeight d.compactIndexed.entries) 0 [] d.compactIndexed.entries

variable [DecidableEq A] [Hashable A] (model : MetaDynamics A)

/-- One simultaneous round. A wrong initial total stops the transition and
reports the measured count. The policy sees the supplied row order and weights. -/
def updateCounts (rows : List (A × Nat)) : Except Nat (List (A × Nat)) :=
  let n := Distribution.totalWeight rows
  if h : n = p.size then
    let d : Distribution A := ⟨rows,show 0 < n by rw [h]; exact p.positive⟩
    .ok (p.counts (d.bind (model.response d)))
  else .error n

theorem updateCounts_total {rows next : List (A × Nat)}
    (ok : p.updateCounts model rows = .ok next) : Distribution.totalWeight next = p.size := by
  unfold updateCounts at ok
  dsimp only at ok
  split at ok
  · cases ok
    apply counts_total
  · contradiction

/-- Cache up to `budget` transitions. Equal ordered count tables identify
cycles. The initial table is returned at round zero even for a wrong total. -/
def forecastCounts (rows : List (A × Nat)) (budget : Nat) :=
  Orbit.prepare (p.updateCounts model) rows budget

/-- Check for a fixed point of the rounded update, including row order. -/
def equilibrium (rows : List (A × Nat)) : Bool :=
  (p.updateCounts model rows).toOption == some rows

theorem equilibrium_forever {rows : List (A × Nat)} (fixed : p.equilibrium model rows)
    (rounds : Nat) : Orbit.after (p.updateCounts model) rows rounds = .ok rows := by
  have step : p.updateCounts model rows = .ok rows := by
    unfold equilibrium at fixed
    cases h : p.updateCounts model rows <;> simp [h,Except.toOption] at fixed
    simp [fixed]
  induction rounds with
  | zero => rfl
  | succ n ih => rw [Orbit.after,ih]; exact step

/-- A fixed point found by a cached lookup persists at all later rounds,
even beyond the budget used to prepare the lookup. -/
theorem forecast_equilibrium {rows result : List (A × Nat)} {budget round : Nat}
    (found : (p.forecastCounts model rows budget).get? round = some (.ok result))
    (fixed : p.equilibrium model result) (extra : Nat) :
    Orbit.after (p.updateCounts model) rows (round + extra) = .ok result := by
  have atRound : Orbit.after (p.updateCounts model) rows round = .ok result := by
    rw [forecastCounts,Orbit.get?_spec] at found
    split at found
    · split at found <;> simp_all
    · exact Option.some.inj found
  induction extra with
  | zero => exact atRound
  | succ n ih =>
    rw [← Nat.add_assoc,Orbit.after,ih]
    exact p.equilibrium_forever model fixed 1

end Gamelib.Population
