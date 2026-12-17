import Gamelib.Core.Foundation.Lists
import Gamelib.Interaction.TimedRun
import Gamelib.Interaction.Hold.Input

namespace Gamelib.Analog

/-- Linear response on one side of an axis. Raw distances up to dead yield zero.
Distances at or above full saturate at peak. -/
structure Curve where
  dead : Nat
  full : Nat
  peak : Nat
  ordered : dead < full := by decide
  positive : 0 < peak := by decide
  deriving Repr, DecidableEq

namespace Curve
variable (c : Curve)

/-- Round positive travel upward so the first sample outside the dead zone registers. -/
def level (raw : Nat) : Nat :=
  let width := c.full - c.dead
  (min (raw - c.dead) width * c.peak + (width - 1)) / width

theorem level_le_iff (raw n : Nat) :
    c.level raw ≤ n ↔
      min (raw - c.dead) (c.full - c.dead) * c.peak ≤ n * (c.full - c.dead) := by
  have pos := Nat.sub_pos_of_lt c.ordered
  unfold level
  dsimp only
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
  omega

theorem level_mono {a b : Nat} (le : a ≤ b) : c.level a ≤ c.level b := by
  rw [level_le_iff]
  have h := (c.level_le_iff b (c.level b)).mp (Nat.le_refl _)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h

theorem level_zero (raw : Nat) : c.level raw = 0 ↔ raw ≤ c.dead := by
  have := c.ordered
  have := c.positive
  rw [← Nat.le_zero,level_le_iff]
  simp only [Nat.zero_mul,Nat.le_zero,Nat.mul_eq_zero]
  omega

theorem level_bound (raw : Nat) : c.level raw ≤ c.peak := by
  rw [level_le_iff,Nat.mul_comm c.peak]
  exact Nat.mul_le_mul_right _ (Nat.min_le_right ..)

theorem level_full {raw : Nat} (le : c.full ≤ raw) : c.level raw = c.peak := by
  apply Nat.le_antisymm (c.level_bound raw)
  have h := (c.level_le_iff raw (c.level raw)).mp (Nat.le_refl _)
  rw [Nat.min_eq_right (Nat.sub_le_sub_right le _),Nat.mul_comm] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.sub_pos_of_lt c.ordered)

end Curve

/-- Calibrate both directions independently around a measured neutral reading. -/
structure Axis where
  center : Int
  negative : Curve
  positive : Curve
  deriving Repr, DecidableEq

def Axis.read (axis : Axis) (sample : Int) : Int :=
  (axis.positive.level (sample-axis.center).toNat : Int) -
    (axis.negative.level (axis.center-sample).toNat : Int)

theorem Axis.read_zero (axis : Axis) (sample : Int) :
    axis.read sample = 0 ↔ axis.center - axis.negative.dead ≤ sample ∧
      sample ≤ axis.center + axis.positive.dead := by
  unfold read
  have p := axis.positive.level_zero (sample-axis.center).toNat
  have n := axis.negative.level_zero (axis.center-sample).toNat
  omega

theorem Axis.read_mono (axis : Axis) {a b : Int} (le : a ≤ b) :
    axis.read a ≤ axis.read b := by
  have p := axis.positive.level_mono (a := (a-axis.center).toNat)
    (b := (b-axis.center).toNat) (by omega)
  have n := axis.negative.level_mono (a := (axis.center-b).toNat)
    (b := (axis.center-a).toNat) (by omega)
  unfold read
  omega

/-- Hysteresis thresholds on a nonnegative reading. -/
structure Gate where
  release : Nat
  press : Nat
  ordered : release < press := by decide
  deriving Repr, DecidableEq

namespace Gate
variable (g : Gate)

def active (held : Bool) (level : Nat) :=
  if held then decide (g.release < level) else decide (g.press ≤ level)

theorem press_iff (level : Nat) : g.active false level ↔ g.press ≤ level := by
  simp [active]

theorem release_iff (level : Nat) : g.active true level = false ↔ level ≤ g.release := by
  simp [active]

theorem stable {level : Nat} (lo : g.release < level) (hi : level < g.press) (held : Bool) :
    g.active held level = held := by
  cases held <;> simp [active,lo,Nat.not_le_of_gt hi]

theorem idempotent (held : Bool) (level : Nat) :
    g.active (g.active held level) level = g.active held level := by
  have := g.ordered
  cases held <;> simp [active] <;> omega

end Gate

inductive Direction where
  | negative | positive
  deriving Repr, DecidableEq

def Direction.level (sample : Int) : Direction → Nat
  | .negative => (-sample).toNat
  | .positive => sample.toNat

theorem opposite_exclusive (a b : Gate) (left right : Bool) (v : Int) :
    ¬ (a.active left (Direction.negative.level v) ∧
        b.active right (Direction.positive.level v)) := by
  have := a.ordered
  have := b.ordered
  rintro ⟨p,q⟩
  cases left <;> cases right <;>
    simp only [Direction.level,Gate.active,Bool.false_eq_true,ite_false,ite_true] at p q <;>
    have hp := of_decide_eq_true p <;> have hq := of_decide_eq_true q <;> omega

structure State (K : Type) where
  now : Nat := 0
  held : List K := []
  deriving Repr, DecidableEq

variable {K D : Type} [DecidableEq K] (keys : List K) (gate : K → Gate) (read : D → K → Nat)

/-- Evaluate the listed keys from a complete sample, including unchanged levels. -/
def update (held : List K) (sample : D) :=
  keys.eraseDups.filter fun k => (gate k).active (held.contains k) (read sample k)

theorem mem_update (held : List K) (sample : D) (k : K) :
    k ∈ update keys gate read held sample ↔ k ∈ keys ∧
      (if k ∈ held then (gate k).release < read sample k else (gate k).press ≤ read sample k) := by
  by_cases h : k ∈ held <;> simp [update,Gate.active,h]

theorem update_unique (held : List K) (sample : D) :
    (update keys gate read held sample).Nodup :=
  (eraseDups_nodup keys).sublist (List.filter_sublist ..)

theorem update_twice (held : List K) (sample : D) :
    update keys gate read (update keys gate read held sample) sample =
      update keys gate read held sample := by
  unfold update
  apply List.filter_congr
  intro k m
  have eq : (keys.eraseDups.filter fun i => (gate i).active (held.contains i)
      (read sample i)).contains k = (gate k).active (held.contains k) (read sample k) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.mem_filter,and_iff_right m]
  rw [eq,Gate.idempotent]

/-- Release old keys before pressing new ones. Within each group, preserve key order. -/
def edges (held next : List K) : List (KeyChange K) :=
  ((held.filter fun k => !next.contains k).map fun k => ⟨k,false⟩) ++
  ((next.filter fun k => !held.contains k).map fun k => ⟨k,true⟩)

theorem mem_edges (held next : List K) (key : K) (down : Bool) :
    ⟨key,down⟩ ∈ edges held next ↔
      if down then key ∈ next ∧ key ∉ held else key ∈ held ∧ key ∉ next := by
  cases down <;> simp [edges]

theorem edges_unique {held next : List K} (a : held.Nodup) (b : next.Nodup) :
    ((edges held next).map KeyChange.key).Nodup := by
  simp only [edges,List.map_append,List.map_map,Function.comp_def]
  rw [List.nodup_append]
  simp only [show (fun x : K => x) = id from rfl,List.map_id]
  refine ⟨a.sublist (List.filter_sublist ..),b.sublist (List.filter_sublist ..),?_⟩
  intro x mx y my eq
  subst y
  simp at mx my
  exact mx.2 my.1

/-- Send one timestamped snapshot per update and none on focus loss.
The trailing tick lets held keys repeat even when no threshold changes.
Return each held key once from nextHeld to avoid duplicate changes. -/
def buttonSystem (nextHeld : List K → D → List K) :
    System (State K) (Timed Nat (Option D)) (Timed Nat (Hold.Input K)) where
  initial := {}
  step s input :=
    if input.atTime < s.now then none else
    match input.event with
    | none => some ⟨⟨input.atTime,[]⟩,[⟨input.atTime,.cancel⟩]⟩
    | some sample =>
      let next := nextHeld s.held sample
      let changes := (edges s.held next).map fun e => (⟨input.atTime,.key e⟩ : Timed Nat (Hold.Input K))
      some ⟨⟨input.atTime,next⟩,changes ++ [⟨input.atTime,.tick⟩]⟩

/-- Convert calibrated levels into key changes with one gate per key. -/
def system : System (State K) (Timed Nat (Option D)) (Timed Nat (Hold.Input K)) :=
  buttonSystem (update keys gate read)

theorem step_isSome (s : State K) (i : Timed Nat (Option D)) :
    ((system keys gate read).step s i).isSome ↔ s.now ≤ i.atTime := by
  cases i with
  | mk t e => cases e <;> simp [system,buttonSystem] <;> split <;> simp_all

theorem step_now {s : State K} {i : Timed Nat (Option D)}
    {out : Change (State K) (Timed Nat (Hold.Input K))}
    (ok : (system keys gate read).step s i = some out) : out.state.now = i.atTime := by
  obtain ⟨t,e⟩ := i
  cases e <;> simp [system,buttonSystem] at ok <;> obtain ⟨_,rfl⟩ := ok <;> rfl

theorem runFrom_isSome (s : State K) (xs : Timeline Nat (Option D)) :
    ((system keys gate read).runFrom s xs).isSome ↔
      (∀ i ∈ xs, s.now ≤ i.atTime) ∧ xs.Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  (system keys gate read).runFrom_timed_iff State.now
    (step_isSome keys gate read) (step_now keys gate read) s xs

theorem replay_isSome (xs : Timeline Nat (Option D)) :
    ((system keys gate read).replay xs).isSome ↔ xs.Pairwise (fun a b => a.atTime ≤ b.atTime) := by
  rw [System.replay,runFrom_isSome]
  exact and_iff_right (fun _ _ => Nat.zero_le _)

theorem repeat_sample (held : List K) (sample : D) {t u : Nat} (h : t ≤ u) :
    let next := update keys gate read held sample
    (system keys gate read).step ⟨t,next⟩ ⟨u,some sample⟩ =
      some ⟨⟨u,next⟩,[⟨u,.tick⟩]⟩ := by
  have empty (xs : List K) : edges xs xs = [] := by
    simp [edges,List.filter_eq_nil_iff]
  simp [system,buttonSystem,Nat.not_lt_of_ge h,update_twice,empty]

end Gamelib.Analog
