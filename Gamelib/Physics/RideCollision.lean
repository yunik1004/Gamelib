import Gamelib.Core.Foundation.Types
import Gamelib.Physics.Ride
import Gamelib.Physics.Impact

namespace Gamelib.Motion.Jump.Ride

variable {Id K : Type} (r : Ride Id) (box : Box) (speed deadline : Rat)

/-- Stop the collision check at the deadline or the edge, whichever comes first. -/
def stop : Rat :=
  match r.edgeTime? speed with
  | none => deadline
  | some edge => min deadline edge

private def velocity (b : Trajectory) (n : Nat) : Rat × Rat :=
  let a := r.platform.offset n
  let c := r.platform.offset (n+1)
  (speed + c.1 - a.1 - (b.delta n).1, (c.2 : Rat) - a.2 - (b.delta n).2)

private def origin (b : Trajectory) (n : Nat) : Rat × Rat :=
  let a := r.platform.offset n
  let v := r.velocity speed b n
  (r.anchor + ((n : Rat) - r.time)*speed + a.1 - (b.center n).1 - n*v.1,
   (r.platform.height : Rat) + a.2 + box.halfY - (b.center n).2 - n*v.2)

/-- Absolute overlap boundaries for the supported part of step n to n+1. -/
def sweep (b : Trajectory) (n : Nat) : Option (Rat × Rat) :=
  box.sweepRelative b.box (r.origin box speed b n) (r.velocity speed b n)
    (max n r.time) (min ((n+1 : Nat) : Rat) (r.stop speed deadline))

/-- State at the first overlap boundary in step n, using absolute time.
The outgoing velocity describes free motion after losing platform support. -/
def impact? (b : Trajectory) (n : Nat) : Option Impact :=
  Impact.sweep box b.box (r.origin box speed b n) (r.velocity speed b n)
    (((b.delta n).1 : Rat), ((b.delta n).2 : Rat))
    (max n r.time) (min ((n+1 : Nat) : Rat) (r.stop speed deadline))

theorem impact_time (b : Trajectory) (n : Nat) :
    (r.impact? box speed deadline b n).map Impact.time =
      (r.sweep box speed deadline b n).map Prod.fst := by
  unfold impact? Impact.sweep sweep
  cases Box.sweepRelative .. <;> simp

theorem sweep_bounds {b : Trajectory} {n : Nat} {bounds : Rat × Rat}
    (hit : r.sweep box speed deadline b n = some bounds) :
    max (n : Rat) r.time ≤ bounds.1 ∧ bounds.1 < bounds.2 ∧
      bounds.2 ≤ min ((n+1 : Nat) : Rat) (r.stop speed deadline) :=
  Box.sweepRelative_bounds hit

/-- Time t lies strictly inside the step and the supported ride, and the
two boxes overlap with positive area at the reported foot position. -/
def overlapsAt (b : Trajectory) (n : Nat) (t : Rat) : Prop :=
  (n : Rat) < t ∧ t < ((n+1 : Nat) : Rat) ∧ r.time < t ∧ t < r.stop speed deadline ∧
  box.hasArea ∧ b.box.hasArea ∧
  ∃ feet, r.position? t speed = some feet ∧
    let dx := feet.1 - ((b.center n).1 + (t-n) * ((b.delta n).1 : Rat))
    let dy := feet.2 + box.halfY - ((b.center n).2 + (t-n) * ((b.delta n).2 : Rat))
    let width : Rat := (box.halfX + b.box.halfX : Nat)
    let height : Rat := (box.halfY + b.box.halfY : Nat)
    (-width < dx ∧ dx < width) ∧ (-height < dy ∧ dy < height)

theorem sweep_iff (b : Trajectory) (n : Nat) (t : Rat) :
    (∃ bounds, r.sweep box speed deadline b n = some bounds ∧ bounds.1 < t ∧ t < bounds.2) ↔
      r.overlapsAt box speed deadline b n t := by
  rw [sweep,Box.sweepRelative_iff]
  unfold overlapsAt
  by_cases active : (n : Rat) < t ∧ t < ((n+1 : Nat) : Rat) ∧ r.time < t ∧ t < r.stop speed deadline
  · obtain ⟨lo,hi,after,before⟩ := active
    have step : t.ceil.toNat - 1 = n := by
      have le : t ≤ ((n+1 : Nat) : Rat) := by grind
      rw [← Rat.intCast_natCast,← Rat.lt_ceil_iff] at lo
      rw [← Rat.intCast_natCast,← Rat.ceil_le_iff] at le
      omega
    have ok := (r.position_isSome t speed).mpr ⟨by grind,by
      intro edge h
      simp [stop,h] at before
      grind⟩
    simp only [position?] at ok
    split at ok
    · rename_i support
      simp only [position?,ite_eq_left support,MovingPlatform.translation,step,
        Option.some.injEq,origin,velocity]
      grind
    · contradiction
  · grind

private def hits (paths : List (K × Trajectory)) (n : Nat) :=
  paths.filterMap fun (id,b) => (r.sweep box speed deadline b n).map fun pair => (id,pair.1)

private theorem mem_hits (paths : List (K × Trajectory)) (n : Nat) (id : K) (t : Rat) :
    (id,t) ∈ r.hits box speed deadline paths n ↔
      ∃ b, (id,b) ∈ paths ∧ ∃ endTime, r.sweep box speed deadline b n = some (t,endTime) := by
  simp [hits,List.mem_filterMap]
  grind

private theorem hit_bounds (paths : List (K × Trajectory)) {n : Nat} {id : K} {t : Rat}
    (hit : (id,t) ∈ r.hits box speed deadline paths n) :
    (n : Rat) ≤ t ∧ t < ((n+1 : Nat) : Rat) := by
  obtain ⟨b,_,u,h⟩ := (r.mem_hits ..).mp hit
  have := r.sweep_bounds box speed deadline h
  grind

/-- First obstacles while riding or walking. Times are absolute. Exclude
overlap before boarding and after leaving the platform. -/
def blockers (paths : List (K × Trajectory)) : List (K × Rat) :=
  if paths.isEmpty then [] else
    let start := r.time.floor.toNat
    let count := (r.stop speed deadline).ceil.toNat - start
    Trajectory.earliest (Trajectory.firstStep (r.hits box speed deadline paths) start count)

theorem blockers_before (paths : List (K × Trajectory)) (cutoff : Rat) :
    (∃ hit ∈ r.blockers box speed deadline paths, hit.2 < cutoff) ↔
      ∃ n, r.time.floor.toNat ≤ n ∧ n < (r.stop speed deadline).ceil.toNat ∧
        ∃ s ∈ paths, ∃ bounds, r.sweep box speed deadline s.2 n = some bounds ∧
          bounds.1 < cutoff := by
  by_cases empty : paths = []
  · simp [blockers,empty]
  rw [blockers,ite_eq_right (by simp [empty]),Trajectory.earliest_before,
    Trajectory.firstStep_before _ (fun h => r.hit_bounds box speed deadline paths h)]
  constructor
  · rintro ⟨n,lo,hi,⟨id,t⟩,mem,lt⟩
    obtain ⟨b,hb,u,h⟩ := (r.mem_hits ..).mp mem
    exact ⟨n,lo,by omega,_,hb,_,h,lt⟩
  · rintro ⟨n,lo,hi,⟨id,b⟩,hb,⟨t,u⟩,h,lt⟩
    exact ⟨n,lo,by omega,_,(r.mem_hits ..).mpr ⟨b,hb,u,h⟩,lt⟩

theorem overlap_before (paths : List (K × Trajectory)) (cutoff : Rat) :
    (∃ hit ∈ r.blockers box speed deadline paths, hit.2 < cutoff) ↔
      ∃ n, ∃ s ∈ paths, ∃ t < cutoff, r.overlapsAt box speed deadline s.2 n t := by
  rw [blockers_before]
  constructor
  · rintro ⟨n,_,_,s,mem,bounds,h,lt⟩
    obtain ⟨_,gap,_⟩ := r.sweep_bounds box speed deadline h
    let t := (bounds.1 + min bounds.2 cutoff)/2
    have mid : bounds.1 < t ∧ t < bounds.2 ∧ t < cutoff := by
      simp only [t,Rat.lt_div_iff (by decide : (0 : Rat) < 2),
        Rat.div_lt_iff (by decide : (0 : Rat) < 2)]
      grind
    exact ⟨n,s,mem,t,mid.2.2,(r.sweep_iff ..).mp ⟨bounds,h,mid.1,mid.2.1⟩⟩
  · rintro ⟨n,s,mem,t,lt,inside⟩
    obtain ⟨bounds,h,lo,hi⟩ := (r.sweep_iff ..).mpr inside
    obtain ⟨start,_,finish⟩ := r.sweep_bounds box speed deadline h
    have a : r.time < ((n+1 : Nat) : Rat) := by grind
    have b : (n : Rat) < r.stop speed deadline := by grind
    rw [← Rat.intCast_natCast,← Rat.floor_lt_iff] at a
    rw [← Rat.intCast_natCast,← Rat.lt_ceil_iff] at b
    exact ⟨n,by omega,by omega,s,mem,bounds,h,by grind⟩

end Gamelib.Motion.Jump.Ride
