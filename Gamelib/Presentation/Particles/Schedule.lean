import Gamelib.Time.Capacity.Calendar
import Gamelib.Presentation.Particles.Emitter
import Gamelib.Presentation.Particles.Playback

namespace Gamelib.Particle

/-- All particles born from one emitter at a single tick share a booking. -/
structure Batch (I : Type) where
  source : I
  count : Nat
  deriving Repr, DecidableEq

variable {I : Type}

def budget (limit : Nat) (cost : I → Nat) : Capacity (Batch I) :=
  ⟨limit,fun b => cost b.source * b.count⟩

private theorem append_load (c : Capacity (Batch I)) (a b : List (Booking Unit (Batch I)))
    (t : Nat) : c.loadAt () (a ++ b) t = c.loadAt () a t + c.loadAt () b t := by
  simp [Capacity.loadAt,Capacity.load,Capacity.activeAt,List.sum_append]

namespace Emitter
variable (e : Emitter I)

-- Split only spans containing births. Large gaps and large bursts stay compact.
private def build (lo size : Nat) : List (Booking Unit (Batch I)) :=
  if e.birthsBefore lo == e.birthsBefore (lo+size) then []
  else if size ≤ 1 then
    [⟨(),⟨e.id,e.births lo⟩,⟨lo,lo+e.lifetime,by have := e.positive; omega⟩⟩]
  else
    let m := size/2
    build lo m ++ build (lo+m) (size-m)
termination_by size
decreasing_by all_goals omega

/-- The single booking born at this tick, if any. -/
def batchAt (t : Nat) : Option (Booking Unit (Batch I)) :=
  if e.births t = 0 then none
  else some ⟨(),⟨e.id,e.births t⟩,⟨t,t+e.lifetime,by have := e.positive; omega⟩⟩

private theorem build_eq (lo size : Nat) :
    e.build lo size = (List.range' lo size).filterMap e.batchAt := by
  rw [build]
  split
  · rename_i same
    simp only [beq_iff_eq] at same
    symm
    apply List.filterMap_eq_nil_iff.mpr
    intro t mem
    obtain ⟨i,lt,eq⟩ := List.mem_range'.mp mem
    simp only [Nat.one_mul] at eq
    have := e.birthsBefore_mono (show lo ≤ t by omega)
    have := e.birthsBefore_mono (show t+1 ≤ lo+size by omega)
    have no : e.births t = 0 := by unfold births; omega
    simp [batchAt,no]
  split
  · rename_i different _
    have : size = 1 := by cases size <;> simp_all
    subst size
    simp only [beq_iff_eq] at different
    have := e.birthsBefore_mono (show lo ≤ lo+1 by omega)
    have yes : e.births lo ≠ 0 := by unfold births; omega
    simp [List.range',batchAt,yes]
  · dsimp only
    rw [build_eq,build_eq,← List.filterMap_append,List.range'_append_1,
      show size/2 + (size-size/2) = size by omega]
termination_by size
decreasing_by all_goals omega

private theorem build_load (limit : Nat) (cost : I → Nat) (t lo size : Nat) :
    (budget limit cost).loadAt () (e.build lo size) t =
      cost e.id * ((e.stopAt (lo+size)).live t - (e.stopAt lo).live t) := by
  rw [build_eq]
  induction size generalizing lo with
  | zero => simp [Capacity.loadAt,Capacity.load,Capacity.activeAt]
  | succ n ih =>
    have single : (budget limit cost).loadAt () (e.batchAt lo).toList t =
        cost e.id * ((e.stopAt (lo+1)).live t - (e.stopAt lo).live t) := by
      rw [stopAt_live_step]
      by_cases zero : e.births lo = 0
      · simp [batchAt,zero,Capacity.loadAt,Capacity.activeAt,Capacity.load]
      by_cases h : lo ≤ t ∧ t < lo + e.lifetime <;>
        simp [batchAt,zero,budget,Capacity.loadAt,Capacity.activeAt,Capacity.load,Window.active,h]
    have rejoin (xs : List Nat) : (lo :: xs).filterMap e.batchAt =
        (e.batchAt lo).toList ++ xs.filterMap e.batchAt := by
      rw [List.filterMap_cons]
      cases e.batchAt lo <;> rfl
    rw [List.range'_succ]
    rw [rejoin,append_load,single,ih,show lo+1+n = lo+(n+1) by omega,← Nat.mul_add]
    have := e.stopAt_live_mono t (show lo ≤ lo+1 by omega)
    have := e.stopAt_live_mono t (show lo+1 ≤ lo+(n+1) by omega)
    congr 1
    omega

/-- One half-open booking per nonempty birth tick, including a burst
even when the continuous emission duration is zero. -/
def bookings := e.build e.start (max 1 e.duration)

/-- Sparse compilation preserves the order and contents of a tick-by-tick scan. -/
theorem bookings_eq :
    e.bookings = (List.range' e.start (max 1 e.duration)).filterMap e.batchAt :=
  e.build_eq _ _

theorem bookings_load (limit : Nat) (cost : I → Nat) (t : Nat) :
    (budget limit cost).loadAt () e.bookings t = cost e.id * e.live t := by
  have early (n : Nat) : e.birthsBefore (min e.start n) = 0 := by
    simp [birthsBefore,Nat.not_lt_of_ge (Nat.min_le_left e.start n)]
  rw [bookings,build_load]
  rw [stopAt_full,stopAt_live]
  simp [early]

end Emitter

variable (effects : List (Emitter I)) (cost : I → Nat)

/-- Combine emitters on the same particle budget. Repeated IDs contribute
separately and use the same per-particle cost. -/
def schedule := effects.flatMap Emitter.bookings

theorem schedule_load (limit tick : Nat) :
    (budget limit cost).loadAt () (schedule effects) tick = loadAt effects cost tick := by
  induction effects with
  | nil => rfl
  | cons e es ih =>
    simp only [schedule,List.flatMap_cons,append_load,Emitter.bookings_load] at *
    rw [ih]
    rfl

end Gamelib.Particle
