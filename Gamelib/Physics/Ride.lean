import Gamelib.Core.Foundation.Types
import Gamelib.Physics.MovingPlatform

namespace Gamelib.Motion.Jump

variable {Id : Type}

/-- Interpolate the platform translation at a nonnegative absolute time. -/
def MovingPlatform.translation (p : MovingPlatform Id) (time : Rat) : Rat × Rat :=
  let n := time.ceil.toNat - 1
  let u := time - n
  let a := p.offset n
  let b := p.offset (n+1)
  ((a.1 : Rat) + u * ((b.1 : Rat) - a.1), (a.2 : Rat) + u * ((b.2 : Rat) - a.2))

theorem MovingPlatform.translation_tick (p : MovingPlatform Id) (n : Nat) :
    p.translation n = (((p.offset n).1 : Rat), ((p.offset n).2 : Rat)) := by
  have eq : (n : Rat).ceil.toNat = n := by
    rw [← Rat.intCast_natCast,Rat.ceil_intCast,Int.toNat_natCast]
  unfold translation
  simp only [eq]
  cases n with
  | zero => simp; grind
  | succ n =>
    simp only [Nat.add_sub_cancel,Rat.natCast_add]
    apply Prod.ext <;> dsimp <;> grind

/-- A rider's contact time and horizontal position in the platform frame. -/
structure Ride (Id : Type) where
  platform : MovingPlatform Id
  time : Rat
  anchor : Rat
  supported : (platform.span.first : Rat) ≤ anchor ∧ anchor ≤ platform.span.last

namespace Ride
variable (r : Ride Id)

/-- Walk at constant speed relative to the platform. Stop reporting a position
before touchdown or beyond either edge. Standing still uses the default speed. -/
def position? (time : Rat) (speed : Rat := 0) : Option (Rat × Rat) :=
  let x := r.anchor + (time - r.time) * speed
  if r.time ≤ time ∧ (r.platform.span.first : Rat) ≤ x ∧ x ≤ r.platform.span.last then
    let offset := r.platform.translation time
    some (x + offset.1, (r.platform.height : Rat) + offset.2)
  else none

theorem standing (time : Rat) (after : r.time ≤ time) :
    r.position? time = some (r.anchor + (r.platform.translation time).1,
      (r.platform.height : Rat) + (r.platform.translation time).2) := by
  simp [position?,after,r.supported.1,r.supported.2,Rat.add_zero]

/-- Absolute time at the last supported point in the direction of travel.
A stationary rider never walks off. -/
def edgeTime? (speed : Rat) : Option Rat :=
  if 0 < speed then some (r.time + ((r.platform.span.last : Rat) - r.anchor) / speed)
  else if speed < 0 then some (r.time + (r.anchor - r.platform.span.first) / (-speed))
  else none

theorem position_isSome (time speed : Rat) :
    (r.position? time speed).isSome ↔
      r.time ≤ time ∧ ∀ edge, r.edgeTime? speed = some edge → time ≤ edge := by
  have left := r.supported.1
  have right := r.supported.2
  have bound (a b d : Rat) (hd : 0 < d) :
      time ≤ r.time + (a-b)/d ↔ (time-r.time)*d ≤ a-b := by
    have sub : time ≤ r.time + (a-b)/d ↔ time-r.time ≤ (a-b)/d := by grind
    rw [sub,← Rat.not_lt,Rat.div_lt_iff hd,Rat.not_lt]
  by_cases pos : 0 < speed
  · simp [position?,edgeTime?,pos,bound _ _ _ pos]
    have := Rat.mul_le_mul_of_nonneg_right (a := r.time) (b := time) (c := speed)
    grind
  by_cases neg : speed < 0
  · have h : 0 < -speed := by grind
    simp [position?,edgeTime?,pos,neg,bound _ _ _ h]
    have := Rat.mul_le_mul_of_nonneg_right (a := r.time) (b := time) (c := -speed)
    grind
  have eq : speed = 0 := by grind
  simp [position?,edgeTime?,eq,Rat.add_zero,left,right]

end Ride

namespace MovingPlatform
variable (p : MovingPlatform Id) (f : Flight)

theorem contact_step {n : Nat} {time : Rat} (hit : p.contact? f n = some time) :
    time.ceil.toNat - 1 = n := by
  obtain ⟨lo,hi⟩ := p.contact_bounds f hit
  rw [← Rat.intCast_natCast,← Rat.lt_ceil_iff] at lo
  rw [← Rat.intCast_natCast,← Rat.ceil_le_iff] at hi
  omega

/-- Retain the exact local coordinate even when contact is between ticks. -/
def board {n : Nat} {time : Rat} (hit : p.contact? f n = some time) : Ride Id :=
  let h := (p.contact_iff ..).mp hit
  ⟨p,time,p.localX f n (p.fraction f n),h.2.2.1,h.2.2.2.1⟩

theorem board_position {n : Nat} {time : Rat} (hit : p.contact? f n = some time) (speed : Rat) :
    (p.board f hit).position? time speed =
      some ((f.x n : Rat) + (time-n) * ((f.x (n+1) : Rat) - f.x n),
        (f.jump.height n : Rat) + (time-n) * ((f.jump.height (n+1) : Rat) - f.jump.height n)) := by
  obtain ⟨above,below,left,right,eq⟩ := (p.contact_iff ..).mp hit
  have gapEq := (p.fraction_spec f above below).2.2
  have frac : time - n = p.fraction f n := by grind
  have zero : time - time = 0 := by grind
  simp only [Ride.position?,board,zero,Rat.zero_mul,Rat.add_zero]
  rw [ite_eq_left (by exact ⟨Rat.le_refl,left,right⟩)]
  simp only [translation,p.contact_step f hit,frac,localX,Option.some.injEq,Prod.mk.injEq]
  unfold gap at gapEq
  constructor <;> grind

end MovingPlatform

namespace Flight
variable {K : Type} (f : Flight) (platforms : List (MovingPlatform Id))
  (paths : List (K × Trajectory)) (deadline : Nat)

private theorem touchdown {h : MovingPlatform Id × Rat}
    (land : h ∈ f.safeMovingLandings platforms paths deadline) :
    h.1.contact? f (h.2.ceil.toNat - 1) = some h.2 := by
  obtain ⟨p,time⟩ := h
  obtain ⟨land,_⟩ := (f.mem_safeMovingLandings ..).mp land
  obtain ⟨_,⟨n,_,hit⟩,_⟩ := (f.mem_movingLandings ..).mp land
  dsimp
  rwa [p.contact_step f hit]

/-- One ride per earliest unobstructed platform. Preserve simultaneous alternatives. -/
def rides : List (Ride Id) :=
  (f.safeMovingLandings platforms paths deadline).attach.map fun h =>
    h.val.1.board f (f.touchdown platforms paths deadline h.property)

theorem rides_landings :
    (f.rides platforms paths deadline).map (fun r => (r.platform,r.time)) =
      f.safeMovingLandings platforms paths deadline := by
  simp [rides,List.map_map,Function.comp_def,MovingPlatform.board]
  exact List.attach_map_subtype_val _

end Flight
end Gamelib.Motion.Jump
