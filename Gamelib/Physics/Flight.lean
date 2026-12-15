import Gamelib.Physics.Landing
import Gamelib.Physics.Trajectory

namespace Gamelib.Motion

namespace Jump

/-- Free flight with the feet at the bottom center of the moving box. -/
structure Flight where
  jump : Jump
  x : Nat → Int
  box : Box

namespace Flight

variable {Id : Type} (f : Flight) (solids : List (Id × Body))

def body (n : Nat) : Body :=
  ⟨f.box,(f.x n, f.jump.height n + f.box.halfY)⟩

def delta (n : Nat) : Point := (f.x (n+1) - f.x n, f.jump.velocity n)

theorem step (n : Nat) :
    (f.body (n+1)).center =
      ((f.body n).center.1 + (f.delta n).1, (f.body n).center.2 + (f.delta n).2) := by
  simp only [body,delta,height_step,Prod.mk.injEq]
  omega

def path : Trajectory := ⟨f.box,fun n => (f.body n).center⟩

@[simp] theorem path_body (n : Nat) : f.path.body n = f.body n := rfl

@[simp] theorem path_delta (n : Nat) : f.path.delta n = f.delta n := by
  simp only [Trajectory.delta,path,step]
  apply Prod.ext <;> dsimp <;> omega

def stationary (scene : List (Id × Body)) : List (Id × Trajectory) :=
  scene.map fun (i,b) => (i,Trajectory.stationary b)

/-- First entry times against stationary boxes along the free jump. -/
def blockers (ticks : Nat) : List (Id × Rat) :=
  f.path.blockers (stationary solids) ticks

theorem blockers_before (ticks : Nat) (cutoff : Rat) :
    (∃ h ∈ f.blockers solids ticks, h.2 < cutoff) ↔
      ∃ n < ticks, ∃ s ∈ solids, ∃ t : Rat, 0 < t ∧ t < 1 ∧ (n : Rat) + t < cutoff ∧
        (f.body n).overlapAt (f.delta n) s.2 (0,0) t := by
  rw [blockers,f.path.blockers_before]
  constructor
  · rintro ⟨n,lt,s,mem,hit⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact ⟨n,lt,a,ha,by simpa using hit⟩
  · rintro ⟨n,lt,s,mem,hit⟩
    exact ⟨n,lt,_,List.mem_map_of_mem mem,by simpa using hit⟩

theorem blocker_source {ticks : Nat} {id : Id} {time : Rat}
    (h : (id,time) ∈ f.blockers solids ticks) :
    ∃ n < ticks, ∃ b, (id,b) ∈ solids ∧ ∃ bounds,
      (f.body n).sweep (f.delta n) b (0,0) = some bounds ∧ (n : Rat) + bounds.1 = time := by
  obtain ⟨n,lt,b,mem,bounds,hit,eq⟩ := f.path.blocker_source (stationary solids) h
  obtain ⟨⟨i,c⟩,hc,e⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨n,lt,c,hc,bounds,by simpa using hit,eq⟩

theorem blocker_first {ticks : Nat} {id : Id} {time : Rat}
    (h : (id,time) ∈ f.blockers solids ticks) :
    ¬ ∃ n < ticks, ∃ s ∈ solids, ∃ t : Rat, 0 < t ∧ t < 1 ∧ (n : Rat) + t < time ∧
      (f.body n).overlapAt (f.delta n) s.2 (0,0) t := by
  rw [← blockers_before,blockers,f.path.blockers_before]
  exact f.path.blocker_first (stationary solids) h

variable {Key : Type}
section
variable (paths : List (Id × Trajectory))

/-- Test the approach against moving boxes up to the exact crossing time. -/
def clearToWith (p : Platform Key) (tick : Nat) : Bool :=
  !(f.path.blockers paths tick).any fun hit =>
    hit.2 < f.jump.crossingTime p.height tick

theorem clearToWith_iff (p : Platform Key) (tick : Nat) :
    f.clearToWith paths p tick ↔
      ¬ ∃ n < tick, ∃ s ∈ paths, ∃ t : Rat, 0 < t ∧ t < 1 ∧
        (n : Rat) + t < f.jump.crossingTime p.height tick ∧
        (f.body n).overlapAt (f.delta n) (s.2.body n) (s.2.delta n) t := by
  simpa [clearToWith] using
    (not_congr (f.path.blockers_before paths tick (f.jump.crossingTime p.height tick)))

/-- Land on a fixed one-way platform while avoiding moving obstacles. -/
def safeLandingsWith (deadline : Nat) (platforms : List (Platform Key)) :=
  (f.jump.sweptLandings f.x deadline platforms).filter fun (p,t) => f.clearToWith paths p t

theorem mem_safeLandingsWith (deadline : Nat) (platforms : List (Platform Key))
    (p : Platform Key) (tick : Nat) :
    (p,tick) ∈ f.safeLandingsWith paths deadline platforms ↔
      (p,tick) ∈ f.jump.sweptLandings f.x deadline platforms ∧
      ¬ ∃ n < tick, ∃ s ∈ paths, ∃ t : Rat, 0 < t ∧ t < 1 ∧
        (n : Rat) + t < f.jump.crossingTime p.height tick ∧
        (f.body n).overlapAt (f.delta n) (s.2.body n) (s.2.delta n) t := by
  simp only [safeLandingsWith,List.mem_filter,clearToWith_iff]

end

/-- Check only the path before touchdown. A solid touching the feet at
touchdown may support the platform without blocking the approach. -/
def clearTo (p : Platform Key) (tick : Nat) : Bool :=
  !(f.blockers solids tick).any fun hit =>
    hit.2 < f.jump.crossingTime p.height tick

theorem clearTo_iff (p : Platform Key) (tick : Nat) :
    f.clearTo solids p tick ↔
      ¬ ∃ n < tick, ∃ s ∈ solids, ∃ t : Rat, 0 < t ∧ t < 1 ∧
        (n : Rat) + t < f.jump.crossingTime p.height tick ∧
        (f.body n).overlapAt (f.delta n) s.2 (0,0) t := by
  rw [← blockers_before]
  simp [clearTo]

/-- Keep first one-way landings with a clear approach. A blocked jump stops
here. No sliding, bounce or second trajectory follows the impact. -/
def safeLandings (deadline : Nat) (platforms : List (Platform Key)) :=
  (f.jump.sweptLandings f.x deadline platforms).filter fun (p,t) => f.clearTo solids p t

theorem mem_safeLandings (deadline : Nat) (platforms : List (Platform Key))
    (p : Platform Key) (tick : Nat) :
    (p,tick) ∈ f.safeLandings solids deadline platforms ↔
      (p,tick) ∈ f.jump.sweptLandings f.x deadline platforms ∧
      ¬ ∃ n < tick, ∃ s ∈ solids, ∃ t : Rat, 0 < t ∧ t < 1 ∧
        (n : Rat) + t < f.jump.crossingTime p.height tick ∧
        (f.body n).overlapAt (f.delta n) s.2 (0,0) t := by
  simp only [safeLandings,List.mem_filter,clearTo_iff]

theorem safeLandingsWith_stationary (deadline : Nat) (platforms : List (Platform Key)) :
    f.safeLandingsWith (stationary solids) deadline platforms =
      f.safeLandings solids deadline platforms := rfl

end Flight
end Jump
end Gamelib.Motion
