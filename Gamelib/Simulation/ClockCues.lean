import Gamelib.Simulation.Clock
import Gamelib.Simulation.Recording
import Gamelib.Time.Recharge
import Gamelib.Time.ParallelRecharge
import Gamelib.Time.BoundedRate.Basic

/-!
# Forecast clock signals between inputs

A clock can restore a charge or cross a threshold without an input.
Use `Gamelib.System.Recording.readCues` to read those signals along with
the events that accepted inputs emit. A forecast lets the reader skip
ticks where the observer cannot emit anything.
-/

namespace Gamelib.System
variable {S T A E F G : Type}

namespace Clock

def recharge (pool : Recharge) : Clock pool.State :=
  ⟨Recharge.State.advance,fun _ => rfl,Recharge.State.advance_add⟩

/-- Leave the queue representation untouched on simultaneous inputs. -/
def parallelRecharge (pool : Recharge) : Clock (Recharge.Parallel pool) where
  advance s d := if d = 0 then s else s.advance d
  zero _ := rfl
  add s a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp [ha,hb,Recharge.Parallel.advance_add]

theorem parallel_available (pool : Recharge) (s : Recharge.Parallel pool) (d : Nat) :
    ((parallelRecharge pool).advance s d).available = (s.advance d).available := by
  by_cases h : d = 0
  · simp [parallelRecharge,h,Recharge.Parallel.available,Recharge.Parallel.advance,
      Recharge.Parallel.Queue.busy_zero]
  simp [parallelRecharge,h]

def level (p : Tuning) (rate : Rat) : Clock p.Level :=
  ⟨fun s => s.advance rate,fun s => s.advance_zero rate,
    fun s a b => (s.advance_add rate a b).symm⟩

/-- A clock observer and a proof that its forecast skips only silent ticks. -/
structure Cues (clock : Clock S) (F : Type) where
  observe : Nat → S → S → List F
  forecast : Recording.Forecast clock observe

namespace Cues
variable {clock : Clock S} {other : Clock T}

/-- Omit all clock signals and skip straight to the next input. -/
def silent (clock : Clock S) : Cues clock F where
  observe _ _ _ := []
  forecast := ⟨fun _ _ => none,fun _ _ _ _ => rfl⟩

/-- Select the observer and its forecast together with the clock. -/
def byMode {M : Type} (choose : M → Clock S) (rules : ∀ m, Cues (choose m) F) :
    Cues (Clock.byMode choose) F where
  observe t x y := (rules x.1).observe t x.2 y.2
  forecast := {
    next := fun t s => (rules s.1).forecast.next t s.2
    quiet := fun t s d h => (rules s.1).forecast.quiet t s.2 d h }

/-- Suppress clock signals during a pause. Action signals remain visible. -/
def pausable (c : Cues clock F) : Cues clock.pausable F :=
  byMode (fun paused : Bool => if paused then idle else clock)
    (fun paused => match paused with
      | true => silent idle
      | false => c)

@[simp] theorem paused_next (c : Cues clock F) (t : Nat) (s : S) :
    c.pausable.forecast.next t (true,s) = none := rfl

@[simp] theorem running_next (c : Cues clock F) (t : Nat) (s : S) :
    c.pausable.forecast.next t (false,s) = c.forecast.next t s := rfl

def map (c : Cues clock F) (f : F → G) : Cues clock G where
  observe t x y := (c.observe t x y).map f
  forecast := {
    next := c.forecast.next
    quiet := fun t s d h => by simp [c.forecast.quiet t s d h] }

private def earliest : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

private theorem early {x y : Option Nat} {t : Nat} (h : (earliest x y).all (t < ·)) :
    x.all (t < ·) ∧ y.all (t < ·) := by
  cases x <;> cases y <;> simp_all [earliest] <;> omega

/-- Simultaneous signals keep left-to-right order and duplicates. -/
def append (left right : Cues clock F) : Cues clock F where
  observe t x y := left.observe t x y ++ right.observe t x y
  forecast := {
    next := fun t s => earliest (left.forecast.next t s) (right.forecast.next t s)
    quiet := fun t s d h => by
      obtain ⟨l,r⟩ := early h
      simp [left.forecast.quiet t s d l,right.forecast.quiet t s d r] }

/-- Observe a component whose evolution agrees with the enclosing clock. -/
def onState (c : Cues clock F) (project : T → S)
    (agree : ∀ x n, project (other.advance x n) = clock.advance (project x) n) :
    Cues other F where
  observe t x y := c.observe t (project x) (project y)
  forecast := {
    next := fun t s => c.forecast.next t (project s)
    quiet := fun t s d h => by simp only [agree,c.forecast.quiet t (project s) d h] }

def pair (left : Cues clock F) (right : Cues other F) : Cues (clock.pair other) F :=
  (left.onState Prod.fst (fun _ _ => rfl)).append (right.onState Prod.snd (fun _ _ => rfl))

/-- Fire when the remaining duration first reaches the threshold from above. -/
def remaining (threshold : Nat) (signal : F) : Cues countdown F where
  observe _ x y := if threshold < x ∧ y ≤ threshold then [signal] else []
  forecast := {
    next := fun t s => if threshold < s then some (t + (s-threshold)) else none
    quiet := fun t s d h => by
      split at h <;> simp [countdown] at h ⊢ <;> omega }

/-- Emit the new total on an increase. The wait function gives the first delay
at which the requested count becomes available without an intervening input. -/
def increased (clock : Clock S) (count : S → Nat) (wait : S → Nat → Option Nat)
    (spec : ∀ s n d, n ≤ count (clock.advance s d) ↔ ∃ k, wait s n = some k ∧ k ≤ d) :
    Cues clock Nat where
  observe _ x y := if count x < count y then [count y] else []
  forecast := {
    next := fun t s => (wait s (count s+1)).map (t+·)
    quiet := fun t s d h => by
      have lower : count s ≤ count (clock.advance s d) := by
        obtain ⟨k,hk,le⟩ := (spec s (count s) 0).mp (by simp [clock.zero])
        exact (spec s _ _).mpr ⟨k,hk,by omega⟩
      rw [clock.add]
      split
      · rename_i more
        obtain ⟨k,hk,le⟩ := (spec s (count s+1) (d+1)).mp (by omega)
        simp [hk] at h
        omega
      rfl }

/-- Emit the new number of available uses after each serial restoration. -/
def restored (pool : Recharge) : Cues (recharge pool) Nat :=
  increased _ Recharge.State.available Recharge.State.waitFor Recharge.State.waitFor_spec

/-- All uses restored at the same tick produce one signal with the new total. -/
def parallelRestored (pool : Recharge) : Cues (parallelRecharge pool) Nat :=
  increased _ Recharge.Parallel.available Recharge.Parallel.waitFor (by
    intro s n d
    rw [parallel_available]
    exact s.waitFor_spec n d)

/-- A restoration falls within the wait exactly when more charges become
available by the end of the wait, assuming no intervening inputs. -/
theorem parallelRestored_due (pool : Recharge) (s : Recharge.Parallel pool) (t d : Nat) :
    (∃ tick, (parallelRestored pool).forecast.next t s = some tick ∧ tick ≤ t+d) ↔
      s.available < (s.advance d).available := by
  rw [Nat.lt_iff_add_one_le,s.waitFor_spec]
  simp [parallelRestored,increased]
  grind

private theorem direction {p : Tuning} (s : p.Level) (rate : Rat) (d : Nat) :
    (0 ≤ rate → s.val ≤ (s.advance rate d).val) ∧
    (rate ≤ 0 → (s.advance rate d).val ≤ s.val) := by
  have bounds := s.property
  simp only [Tuning.Level.advance,Rat.max_def,Rat.min_def]
  constructor
  · intro h
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := d)) h
    grind
  · intro h
    have neg : d * rate ≤ 0 := by
      simpa using Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a := d))
    grind

private theorem between {p : Tuning} (s : p.Level) (rate : Rat) (q : Tuning.Threshold)
    (d : Nat) (first : q.met s.val) (last : q.met ((s.advance rate d).advance rate 1).val) :
    q.met (s.advance rate d).val := by
  have start := direction s rate d
  have finish := direction (s.advance rate d) rate 1
  have sign : 0 ≤ rate ∨ rate ≤ 0 := Rat.le_total
  cases q <;> simp only [Tuning.Threshold.met] at * <;> grind

/-- Emit on entry into a bounded level threshold. Remaining inside is silent. -/
def reached (p : Tuning) (rate : Rat) (q : Tuning.Threshold) (signal : F) :
    Cues (level p rate) F where
  observe _ x y := if ¬q.met x.val ∧ q.met y.val then [signal] else []
  forecast := {
    next := fun t s => if q.met s.val then none else (s.waitFor rate q).map (t+·)
    quiet := fun t s d h => by
      apply ite_eq_right
      rintro ⟨miss,hit⟩
      change ¬q.met (s.advance rate d).val at miss
      change q.met ((s.advance rate d).advance rate 1).val at hit
      split at h
      · exact miss (between s rate q d (by assumption) hit)
      rw [← Tuning.Level.advance_add] at hit
      have spec := s.waitFor_spec rate q
      cases eq : s.waitFor rate q with
      | none =>
        rw [eq] at spec
        exact spec (d+1) hit
      | some n =>
        rw [eq] at spec
        simp [eq] at h
        exact spec.2 (d+1) (by omega) hit }

end Cues
end Clock

namespace Recording
variable {game : System S A E} {clock : Clock S} (r : Recording game clock)

/-- Read clock signals and input events in a half-open tick range.
At a shared tick, clock signals precede the events from the inputs. -/
def readCues (c : Clock.Cues clock F) := r.sparseReader c.observe c.forecast

/-- The forecast preserves the events and order of the per-tick reader. -/
theorem readCues_eq (c : Clock.Cues clock F) (a b : Nat) :
    r.readCues c a b = r.signalReader c.observe a b :=
  r.sparseReader_eq c.observe c.forecast a b

/-- Read forecast cues from the same index used for seeks and forks. -/
def Reader.readCues {source : Recording game clock} (reader : Reader source)
    (c : Clock.Cues clock F) :=
  reader.sparseSignals c.observe c.forecast

theorem Reader.readCues_eq {source : Recording game clock} (reader : Reader source)
    (c : Clock.Cues clock F) (a b : Nat) :
    reader.readCues c a b = reader.signals c.observe a b := by
  rw [Reader.readCues,reader.sparseSignals_eq,reader.signals_eq]
  exact source.readCues_eq c a b

end Recording
end Gamelib.System
