import Gamelib.Core.Foundation.Types
import Gamelib.Physics.Flight

namespace Gamelib.Motion.Jump

/-- Translate a one-way span by a tick-dependent offset from its base position. -/
structure MovingPlatform (Id : Type) extends Platform Id where
  offset : Nat → Point

namespace MovingPlatform
variable {Id : Type} (p : MovingPlatform Id) (f : Flight)

def fixed (base : Platform Id) : MovingPlatform Id := ⟨base,fun _ => (0,0)⟩

/-- Signed vertical separation. Positive means the feet are above the surface. -/
def gap (n : Nat) : Rat :=
  (f.jump.height n : Rat) - (p.offset n).2 - p.height

/-- Fraction of the step at which the vertical separation reaches zero.
Use when the gap starts positive and ends nonpositive. -/
def fraction (n : Nat) : Rat := p.gap f n / (p.gap f n - p.gap f (n+1))

theorem fraction_spec {n : Nat} (above : 0 < p.gap f n) (below : p.gap f (n+1) ≤ 0) :
    0 < p.fraction f n ∧ p.fraction f n ≤ 1 ∧
      p.gap f n + p.fraction f n * (p.gap f (n+1) - p.gap f n) = 0 := by
  have pos : 0 < p.gap f n - p.gap f (n+1) := by grind
  unfold fraction
  have eq := Rat.div_mul_cancel (a := p.gap f n) (Rat.ne_of_gt pos)
  rw [Rat.lt_div_iff pos,← Rat.not_lt (a := 1),Rat.lt_div_iff pos]
  grind

/-- Horizontal position in the platform's frame at step fraction u. -/
def localX (n : Nat) (u : Rat) : Rat :=
  let x := fun k => (f.x k : Rat) - (p.offset k).1
  x n + u * (x (n+1) - x n)

/-- Absolute time of contact during the step from n to n+1. -/
def contact? (n : Nat) : Option Rat := do
  if 0 < p.gap f n ∧ p.gap f (n+1) ≤ 0 then
    let u := p.fraction f n
    let x := p.localX f n u
    if (p.span.first : Rat) ≤ x ∧ x ≤ p.span.last then some (n + u) else none
  else none

theorem contact_iff (n : Nat) (time : Rat) :
    p.contact? f n = some time ↔
      0 < p.gap f n ∧ p.gap f (n+1) ≤ 0 ∧
      (p.span.first : Rat) ≤ p.localX f n (p.fraction f n) ∧
      p.localX f n (p.fraction f n) ≤ p.span.last ∧ (n : Rat) + p.fraction f n = time := by
  unfold contact?
  dsimp only
  split <;> simp <;> grind

theorem contact_bounds {n : Nat} {time : Rat} (hit : p.contact? f n = some time) :
    (n : Rat) < time ∧ time ≤ ((n+1 : Nat) : Rat) := by
  obtain ⟨above,below,_,_,rfl⟩ := (p.contact_iff ..).mp hit
  obtain ⟨pos,le,_⟩ := p.fraction_spec f above below
  rw [Rat.natCast_add]
  change _ ∧ _ ≤ (n : Rat) + 1
  grind

theorem fixed_contact_iff (base : Platform Id) (n : Nat) (time : Rat) :
    (fixed base).contact? f n = some time ↔
      f.jump.sweptContact? f.x (n+1) base = some (n+1) ∧
      f.jump.crossingTime base.height (n+1) = time := by
  have fractionEq : (fixed base).fraction f n = f.jump.fraction base.height (n+1) := by
    unfold fraction gap fixed Jump.fraction
    simp
    congr 1 <;> grind
  have xEq : (fixed base).localX f n ((fixed base).fraction f n) =
      f.jump.crossingX f.x base.height (n+1) := by
    rw [fractionEq]
    simp [localX,fixed,crossingX]
    grind
  rw [contact_iff,xEq,fractionEq,sweptContact_iff]
  simp [gap,fixed,crosses,crossingTime]
  have := Rat.intCast_lt_intCast (a := base.height) (b := f.jump.height n)
  have := Rat.intCast_le_intCast (a := f.jump.height (n+1)) (b := base.height)
  grind

end MovingPlatform

namespace Flight
variable {Id : Type} (f : Flight) (platforms : List (MovingPlatform Id))

private def contacts (n : Nat) :=
  platforms.filterMap fun p => (p.contact? f n).map (p, ·)

private theorem mem_contacts (n : Nat) (p : MovingPlatform Id) (time : Rat) :
    (p,time) ∈ f.contacts platforms n ↔ p ∈ platforms ∧ p.contact? f n = some time := by
  simp [contacts,List.mem_filterMap]

private def search (n : Nat) : Nat → List (MovingPlatform Id × Rat)
  | 0 => []
  | count+1 =>
    let hits := f.contacts platforms n
    if hits.isEmpty then search (n+1) count else Trajectory.earliest hits

private theorem mem_search (start count : Nat) (p : MovingPlatform Id) (time : Rat) :
    (p,time) ∈ f.search platforms start count ↔
      ∃ n, start ≤ n ∧ n < start+count ∧ (p,time) ∈ f.contacts platforms n ∧
        (∀ k, start ≤ k → k < n → f.contacts platforms k = []) ∧
        ∀ h ∈ f.contacts platforms n, time ≤ h.2 := by
  induction count generalizing start with
  | zero => simp [search]; grind
  | succ count ih =>
    rw [search]
    split
    · rename_i e
      have empty := List.isEmpty_iff.mp e
      rw [ih]
      constructor
      · rintro ⟨n,lo,hi,hit,prev,least⟩
        refine ⟨n,by omega,by omega,hit,?_,least⟩
        intro k hk lt
        by_cases eq : k = start
        · rwa [eq]
        · exact prev k (by omega) lt
      · rintro ⟨n,lo,hi,hit,prev,least⟩
        have ne : n ≠ start := by
          rintro rfl
          simp [empty] at hit
        exact ⟨n,by omega,by omega,hit,fun k hk => prev k (by omega),least⟩
    · rename_i e
      rw [Trajectory.mem_earliest]
      constructor
      · rintro ⟨hit,least⟩
        exact ⟨start,by omega,by omega,hit,by intro k hk lt; omega,least⟩
      · rintro ⟨n,lo,hi,hit,prev,least⟩
        have eq : n = start := by
          apply Nat.le_antisymm _ lo
          exact Nat.le_of_not_gt fun lt => e (List.isEmpty_iff.mpr (prev start (Nat.le_refl _) lt))
        subst n
        exact ⟨hit,least⟩

/-- First touchdown on translating one-way platforms, including ties. -/
def movingLandings (deadline : Nat) :=
  if platforms.isEmpty then [] else f.search platforms 0 deadline

theorem mem_movingLandings (deadline : Nat) (p : MovingPlatform Id) (time : Rat) :
    (p,time) ∈ f.movingLandings platforms deadline ↔
      p ∈ platforms ∧ (∃ n < deadline, p.contact? f n = some time) ∧
      ∀ q ∈ platforms, ∀ k < deadline, ∀ t, q.contact? f k = some t → time ≤ t := by
  by_cases empty : platforms = []
  · simp [empty,movingLandings]
  rw [movingLandings,ite_eq_right (by simp [empty]),mem_search]
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨n,_,hi,hit,prev,least⟩
    obtain ⟨hp,h⟩ := (f.mem_contacts ..).mp hit
    refine ⟨hp,⟨n,hi,h⟩,?_⟩
    intro q hq k _ t ht
    have m := (f.mem_contacts ..).mpr ⟨hq,ht⟩
    by_cases eq : k = n
    · subst k
      exact least _ m
    by_cases lt : k < n
    · simp [prev k (by omega) lt] at m
    have := Rat.natCast_le_natCast.mpr (show n+1 ≤ k by omega)
    have := (p.contact_bounds f h).2
    have := (q.contact_bounds f ht).1
    grind
  · rintro ⟨hp,⟨n,hi,h⟩,least⟩
    refine ⟨n,by omega,hi,(f.mem_contacts ..).mpr ⟨hp,h⟩,?_,?_⟩
    · intro k _ lt
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨q,t⟩ m
      obtain ⟨hq,ht⟩ := (f.mem_contacts ..).mp m
      have := least q hq k (by omega) t ht
      have := Rat.natCast_le_natCast.mpr (show k+1 ≤ n by omega)
      have := (p.contact_bounds f h).1
      have := (q.contact_bounds f ht).2
      grind
    · rintro ⟨q,t⟩ m
      obtain ⟨hq,ht⟩ := (f.mem_contacts ..).mp m
      exact least q hq n hi t ht

theorem movingLandings_empty_iff (deadline : Nat) :
    f.movingLandings platforms deadline = [] ↔
      ∀ p ∈ platforms, ∀ n < deadline, p.contact? f n = none := by
  constructor
  · intro empty p hp n lt
    cases hit : p.contact? f n with
    | none => rfl
    | some time =>
      have witness (count start : Nat) (lo : start ≤ n) (hi : n < start + count) :
          f.search platforms start count ≠ [] := by
        induction count generalizing start with
        | zero => omega
        | succ count ih =>
          rw [search]
          split
          · rename_i e
            have ne : start ≠ n := by
              intro eq
              subst start
              have := (f.mem_contacts ..).mpr ⟨hp,hit⟩
              simp [List.isEmpty_iff.mp e] at this
            exact ih _ (by omega) (by omega)
          · rename_i e
            obtain ⟨h,m⟩ := List.exists_mem_of_ne_nil (f.contacts platforms start)
              (fun eq => e (by simp [eq]))
            obtain ⟨a,ha,_⟩ := (Trajectory.earliest_before _ (h.2+1)).mpr ⟨h,m,by grind⟩
            intro eq
            simp [eq] at ha
      have ne : platforms ≠ [] := by intro eq; simp [eq] at hp
      rw [movingLandings,ite_eq_right (by simp [ne])] at empty
      exact (witness deadline 0 (by omega) (by omega) empty).elim
  · intro miss
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨p,time⟩ m
    obtain ⟨hp,⟨n,lt,hit⟩,_⟩ := (f.mem_movingLandings ..).mp m
    simp [miss p hp n lt] at hit

/-- Discard touchdowns preceded by positive-area overlap with a solid.
Only scan the approach through the enclosing tick of the first contact. -/
def safeMovingLandings {K : Type} (paths : List (K × Trajectory)) (deadline : Nat) :=
  (f.movingLandings platforms deadline).filter fun hit =>
    !(f.path.blockers paths hit.2.ceil.toNat).any fun b => b.2 < hit.2

theorem mem_safeMovingLandings {K : Type} (paths : List (K × Trajectory)) (deadline : Nat)
    (p : MovingPlatform Id) (time : Rat) :
    (p,time) ∈ f.safeMovingLandings platforms paths deadline ↔
      (p,time) ∈ f.movingLandings platforms deadline ∧
      ¬ ∃ n < time.ceil.toNat, ∃ s ∈ paths, ∃ t : Rat, 0 < t ∧ t < 1 ∧
        (n : Rat) + t < time ∧ (f.body n).overlapAt (f.delta n) (s.2.body n) (s.2.delta n) t := by
  simp only [safeMovingLandings,List.mem_filter]
  simpa using and_congr_right (a := (p,time) ∈ f.movingLandings platforms deadline)
    (fun _ => not_congr (f.path.blockers_before paths time.ceil.toNat time))

end Flight
end Gamelib.Motion.Jump
