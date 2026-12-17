import Gamelib.Core.Foundation.Types
import Gamelib.Physics.Jump

namespace Gamelib.Motion.Jump

/-- One-way platform in coordinates relative to takeoff. -/
structure Platform (Id : Type) where
  id : Id
  height : Int
  span : Interval Int

/-- Hold each horizontal speed for its duration in ticks, then use the fallback. -/
def steer (fallback : Int) : List (Nat × Int) → Nat → Int
  | [], t => fallback * t
  | (duration,speed)::rest, t =>
    if t ≤ duration then speed * t
    else speed * duration + steer fallback rest (t-duration)

private def steerFrom (fallback pos : Int) : List (Nat × Int) → Nat → Int
  | [], t => pos + fallback * t
  | (duration,speed)::rest, t =>
    if t ≤ duration then pos + speed * t
    else steerFrom fallback (pos + speed * duration) rest (t-duration)

private theorem steerFrom_eq (fallback pos : Int) (runs : List (Nat × Int)) (t : Nat) :
    steerFrom fallback pos runs t = pos + steer fallback runs t := by
  induction runs generalizing pos t with
  | nil => rfl
  | cons run rest ih =>
    obtain ⟨duration,speed⟩ := run
    rw [steerFrom,steer]
    split <;> simp [ih,Int.add_assoc]

private def steerFast (fallback : Int) := steerFrom fallback 0

@[csimp] private theorem steer_eq : steer = steerFast := by
  funext fallback runs t
  simp [steerFast,steerFrom_eq]

theorem steer_zero (fallback : Int) (runs : List (Nat × Int)) :
    steer fallback runs 0 = 0 := by
  cases runs <;> simp [steer]

variable {Id : Type} (j : Jump) (x : Nat → Int) (deadline : Nat)

/-- Tick of contact with one platform if no other surface stops the jump first. -/
def contact? (p : Platform Id) : Option Nat := do
  let t ← j.crossing? p.height deadline
  if p.span.contains (x t) then some t else none

theorem contact_iff (p : Platform Id) (t : Nat) :
    j.contact? x deadline p = some t ↔
      t ≤ deadline ∧ j.crosses p.height t ∧ p.span.contains (x t) := by
  simp only [contact?,← and_assoc,← crossing_iff]
  cases j.crossing? p.height deadline with
  | none => simp
  | some k =>
    by_cases ok : p.span.contains (x k) <;> simp [ok] <;> grind

theorem constant_contact_iff (p : Platform Id) (speed : Int) :
    (∃ t, j.contact? (steer speed []) deadline p = some t) ↔
      ∃ speeds, j.speeds? p.height p.span deadline = some speeds ∧ speeds.contains speed := by
  simp only [contact_iff,speeds_iff,steer]

variable (platforms : List (Platform Id))

section
variable (contact : Platform Id → Option Nat)

private def candidates : List (Platform Id × Nat) :=
  platforms.filterMap fun p => (contact p).map (p, ·)

private theorem candidate_iff (p : Platform Id) (t : Nat) :
    (p,t) ∈ candidates platforms contact ↔
      p ∈ platforms ∧ contact p = some t := by
  simp [candidates,List.mem_filterMap]

private def highest : List (Platform Id × Nat) :=
  let hits := candidates platforms contact
  match (hits.map (·.1.height)).max? with
  | none => []
  | some y => hits.filter fun hit => hit.1.height == y

private theorem mem_highest (p : Platform Id) (t : Nat) :
    (p,t) ∈ highest platforms contact ↔
      p ∈ platforms ∧ contact p = some t ∧
      ∀ q ∈ platforms, ∀ u, contact q = some u → q.height ≤ p.height := by
  unfold highest
  dsimp only
  cases e : ((candidates platforms contact).map (·.1.height)).max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp e
    simp at empty
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨mem,hit,_⟩
    have := (candidate_iff ..).mpr ⟨mem,hit⟩
    simp [empty] at this
  | some y =>
    obtain ⟨member,upper⟩ := List.max?_eq_some_iff.mp e
    obtain ⟨⟨q,u⟩,hq,rfl⟩ := List.mem_map.mp member
    have bound : ∀ r ∈ platforms, ∀ k, contact r = some k → r.height ≤ q.height :=
      fun r hr k hit => upper _ (List.mem_map.mpr ⟨(r,k),
        (candidate_iff ..).mpr ⟨hr,hit⟩,rfl⟩)
    simp only [List.mem_filter,candidate_iff,beq_iff_eq]
    obtain ⟨mem,hit⟩ := (candidate_iff ..).mp hq
    constructor
    · rintro ⟨⟨hp,ok⟩,eq⟩
      exact ⟨hp,ok,by rw [eq]; exact bound⟩
    · rintro ⟨hp,ok,top⟩
      exact ⟨⟨hp,ok⟩,Int.le_antisymm (bound p hp t ok) (top q mem u hit)⟩

private theorem highest_empty_iff :
    highest platforms contact = [] ↔
      ∀ p ∈ platforms, contact p = none := by
  constructor
  · intro empty p hp
    cases e : contact p with
    | none => rfl
    | some t =>
      have hit := (candidate_iff ..).mpr ⟨hp,e⟩
      unfold highest at empty
      dsimp only at empty
      split at empty
      · rename_i h
        have := List.max?_eq_none_iff.mp h
        simp at this
        simp [this] at hit
      · rename_i y h
        obtain ⟨a,ha,eq⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
        have : a ∈ (candidates platforms contact).filter (fun b => b.1.height == y) :=
          List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr eq⟩
        simp [empty] at this
  · intro miss
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨p,t⟩ h
    obtain ⟨hp,hit,_⟩ := (mem_highest ..).mp h
    simp [miss p hp] at hit

end

/-- All platforms sharing the first landing, in input order. When a single step
crosses multiple surfaces, the highest eligible surface stops the fall. -/
def landings : List (Platform Id × Nat) :=
  highest platforms (j.contact? x deadline)

theorem mem_landings (p : Platform Id) (t : Nat) :
    (p,t) ∈ j.landings x deadline platforms ↔
      p ∈ platforms ∧ j.contact? x deadline p = some t ∧
      ∀ q ∈ platforms, ∀ u, j.contact? x deadline q = some u → q.height ≤ p.height :=
  mem_highest _ _ _ _

theorem landings_empty_iff :
    j.landings x deadline platforms = [] ↔
      ∀ p ∈ platforms, j.contact? x deadline p = none :=
  highest_empty_iff _ _

theorem landing_earliest {p q : Platform Id} {t u : Nat}
    (land : (p,t) ∈ j.landings x deadline platforms)
    (mem : q ∈ platforms) (hit : j.contact? x deadline q = some u) : t ≤ u := by
  obtain ⟨_,ok,top⟩ := (j.mem_landings ..).mp land
  exact j.crossing_order (top q mem u hit) ((j.contact_iff ..).mp ok).2.1
    ((j.contact_iff ..).mp hit).2.1

/-- Fraction of the descending step elapsed when the feet reach height y.
Use with a tick satisfying `crosses y t`. -/
def fraction (y : Int) (t : Nat) : Rat :=
  let start : Rat := j.height (t-1)
  (start - y) / (start - j.height t)

theorem fraction_spec {y : Int} {t : Nat} (h : j.crosses y t) :
    0 < j.fraction y t ∧ j.fraction y t ≤ 1 ∧
      (j.height (t-1) : Rat) - j.fraction y t * (j.height (t-1) - (j.height t : Rat)) = y := by
  have a := Rat.intCast_lt_intCast.mpr h.2.1
  have b := Rat.intCast_le_intCast.mpr h.2.2
  have pos : 0 < (j.height (t-1) : Rat) - j.height t := by grind
  unfold fraction
  dsimp only
  rw [Rat.lt_div_iff pos,← Rat.not_lt (a := 1),Rat.lt_div_iff pos,
    Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  grind

/-- Absolute time in ticks of a downward crossing in step t. -/
def crossingTime (y : Int) (t : Nat) : Rat :=
  ((t-1 : Nat) : Rat) + j.fraction y t

/-- Horizontal offset at a crossing under linear motion within each tick. -/
def crossingX (y : Int) (t : Nat) : Rat :=
  (x (t-1) : Rat) + j.fraction y t * ((x t : Rat) - x (t-1))

theorem crossingTime_bounds {y : Int} {t : Nat} (h : j.crosses y t) :
    ((t-1 : Nat) : Rat) < j.crossingTime y t ∧ j.crossingTime y t ≤ t := by
  obtain ⟨pos,le,_⟩ := j.fraction_spec h
  have step := congrArg (fun n : Nat => (n : Rat)) (show t-1+1 = t by have := h.1; omega)
  change (((t-1+1 : Nat)) : Rat) = t at step
  rw [Rat.natCast_add] at step
  change ((t-1 : Nat) : Rat) + 1 = t at step
  unfold crossingTime
  grind

theorem crossingX_end {y : Int} {t : Nat} (h : j.crosses y t) (endAt : j.height t = y) :
    j.crossingX x y t = x t := by
  have a := Rat.intCast_lt_intCast.mpr h.2.1
  have nz : (j.height (t-1) : Rat) - y ≠ 0 := by grind
  have one : j.fraction y t = 1 := by
    unfold fraction
    rw [endAt]
    dsimp only
    rw [Rat.div_def, Rat.mul_inv_cancel _ nz]
  rw [crossingX,one,Rat.one_mul]
  grind

theorem time_order {high low : Int} {a b : Nat} (le : low ≤ high)
    (ha : j.crosses high a) (hb : j.crosses low b) :
    j.crossingTime high a ≤ j.crossingTime low b := by
  have order := j.crossing_order le ha hb
  obtain ⟨_,upper,he⟩ := j.fraction_spec ha
  obtain ⟨lower,_,lo⟩ := j.fraction_spec hb
  unfold crossingTime
  by_cases eq : a = b
  · subst b
    have ab := Rat.intCast_lt_intCast.mpr ha.2.1
    have bc := Rat.intCast_le_intCast.mpr ha.2.2
    have h := Rat.intCast_le_intCast.mpr le
    have pos : 0 < (j.height (a-1) : Rat) - j.height a := by grind
    rw [Rat.add_le_add_left,← Rat.not_lt]
    intro lt
    have := Rat.mul_lt_mul_of_pos_right lt pos
    grind
  · have bound := Rat.natCast_le_natCast.mpr (show a-1+1 ≤ b-1 by have := ha.1; omega)
    rw [Rat.natCast_add] at bound
    change ((a-1 : Nat) : Rat) + 1 ≤ ((b-1 : Nat) : Rat) at bound
    grind

/-- Check the closed span at the crossing instant. Return the enclosing tick. -/
def sweptContact? (p : Platform Id) : Option Nat := do
  let t ← j.crossing? p.height deadline
  let offset := j.crossingX x p.height t
  if (p.span.first : Rat) ≤ offset ∧ offset ≤ p.span.last then some t else none

theorem sweptContact_iff (p : Platform Id) (t : Nat) :
    j.sweptContact? x deadline p = some t ↔
      t ≤ deadline ∧ j.crosses p.height t ∧
      ((p.span.first : Rat) ≤ j.crossingX x p.height t ∧
        j.crossingX x p.height t ≤ p.span.last) := by
  rw [← and_assoc,← crossing_iff]
  unfold sweptContact?
  cases j.crossing? p.height deadline with
  | none => simp
  | some k => simp; grind

/-- First landings along piecewise linear motion, in input order. When one step
crosses multiple surfaces, the highest eligible surface stops the fall. -/
def sweptLandings : List (Platform Id × Nat) :=
  highest platforms (j.sweptContact? x deadline)

theorem mem_sweptLandings (p : Platform Id) (t : Nat) :
    (p,t) ∈ j.sweptLandings x deadline platforms ↔
      p ∈ platforms ∧ j.sweptContact? x deadline p = some t ∧
      ∀ q ∈ platforms, ∀ u, j.sweptContact? x deadline q = some u → q.height ≤ p.height :=
  mem_highest _ _ _ _

theorem sweptLandings_empty_iff :
    j.sweptLandings x deadline platforms = [] ↔
      ∀ p ∈ platforms, j.sweptContact? x deadline p = none :=
  highest_empty_iff _ _

theorem sweptLanding_earliest {p q : Platform Id} {t u : Nat}
    (land : (p,t) ∈ j.sweptLandings x deadline platforms)
    (mem : q ∈ platforms) (hit : j.sweptContact? x deadline q = some u) :
    j.crossingTime p.height t ≤ j.crossingTime q.height u := by
  obtain ⟨_,ok,top⟩ := (j.mem_sweptLandings ..).mp land
  exact j.time_order (top q mem u hit) ((j.sweptContact_iff ..).mp ok).2.1
    ((j.sweptContact_iff ..).mp hit).2.1

end Gamelib.Motion.Jump
