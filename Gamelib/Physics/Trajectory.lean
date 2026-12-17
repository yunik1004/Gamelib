import Gamelib.Physics.Sweep.Basic

namespace Gamelib.Motion

/-- A fixed-size box with a center at each tick. Interpolate linearly between centers. -/
structure Trajectory where
  box : Box
  center : Nat → Point

namespace Trajectory

def stationary (b : Body) : Trajectory := ⟨b.box,fun _ => b.center⟩

def linear (b : Body) (velocity : Point) : Trajectory :=
  ⟨b.box,fun n => (b.center.1 + n * velocity.1, b.center.2 + n * velocity.2)⟩

variable {Id : Type} (f : Trajectory) (solids : List (Id × Trajectory))

def body (n : Nat) : Body := ⟨f.box,f.center n⟩

def delta (n : Nat) : Point :=
  ((f.center (n+1)).1 - (f.center n).1, (f.center (n+1)).2 - (f.center n).2)

@[simp] theorem stationary_body (b : Body) (n : Nat) : (stationary b).body n = b := rfl

@[simp] theorem stationary_delta (b : Body) (n : Nat) : (stationary b).delta n = (0,0) := by
  simp [stationary,delta]

@[simp] theorem linear_delta (b : Body) (v : Point) (n : Nat) : (linear b v).delta n = v := by
  simp [linear,delta,Int.add_mul]
  apply Prod.ext <;> dsimp <;> omega

private def entries (n : Nat) : List (Id × Rat) :=
  solids.filterMap fun (id,b) =>
    ((f.body n).sweep (f.delta n) (b.body n) (b.delta n)).map fun bounds => (id,(n : Rat) + bounds.1)

private theorem mem_entries (n : Nat) (id : Id) (time : Rat) :
    (id,time) ∈ f.entries solids n ↔
      ∃ b, (id,b) ∈ solids ∧ ∃ bounds, (f.body n).sweep (f.delta n) (b.body n) (b.delta n) = some bounds ∧
        (n : Rat) + bounds.1 = time := by
  simp [entries,List.mem_filterMap]
  grind

private theorem entry_bounds {n : Nat} {id : Id} {time : Rat}
    (h : (id,time) ∈ f.entries solids n) : (n : Rat) ≤ time ∧ time < ((n+1 : Nat) : Rat) := by
  obtain ⟨_,_,_,hit,rfl⟩ := (f.mem_entries ..).mp h
  obtain ⟨_,_,_⟩ := Body.sweep_bounds hit
  rw [Rat.natCast_add]
  change _ ∧ _ < (n : Rat) + 1
  grind

/-- Keep all contacts at the minimum time, in input order. -/
def earliest (hits : List (Id × Rat)) : List (Id × Rat) :=
  match (hits.map Prod.snd).min? with
  | none => []
  | some t => hits.filter fun hit => hit.2 == t

theorem mem_earliest (hits : List (Id × Rat)) (id : Id) (time : Rat) :
    (id,time) ∈ earliest hits ↔ (id,time) ∈ hits ∧ ∀ h ∈ hits, time ≤ h.2 := by
  unfold earliest
  split
  · rename_i e
    have := List.min?_eq_none_iff.mp e
    simp at this
    simp [this]
  · rename_i t e
    obtain ⟨mem,bound⟩ := List.min?_eq_some_iff.mp e
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp mem
    simp only [List.mem_filter,beq_iff_eq]
    exact and_congr_right fun m => ⟨fun eq k hk => eq.symm ▸ bound _ (List.mem_map.mpr ⟨k,hk,rfl⟩),
      fun least => Rat.le_antisymm (least h hh) (bound _ (List.mem_map.mpr ⟨(id,time),m,rfl⟩))⟩

/-- All contacts in the first nonempty step of a bounded scan. -/
def firstStep (events : Nat → List (Id × Rat)) (n : Nat) : Nat → List (Id × Rat)
  | 0 => []
  | count+1 =>
    let hits := events n
    if hits.isEmpty then firstStep events (n+1) count else hits

theorem firstStep_before (events : Nat → List (Id × Rat))
    (bounds : ∀ {k i t}, (i,t) ∈ events k → (k : Rat) ≤ t ∧ t < ((k+1 : Nat) : Rat)) (cutoff : Rat) (n count : Nat) :
    (∃ h ∈ firstStep events n count, h.2 < cutoff) ↔
      ∃ k, n ≤ k ∧ k < n+count ∧ ∃ h ∈ events k, h.2 < cutoff := by
  induction count generalizing n with
  | zero => simp [firstStep]; grind
  | succ count ih =>
    rw [firstStep]
    split
    · rename_i e
      rw [ih]
      constructor
      · rintro ⟨k,lo,hi,hit⟩
        exact ⟨k,by omega,by omega,hit⟩
      · rintro ⟨k,lo,hi,h,mem,lt⟩
        have ne : k ≠ n := by
          rintro rfl
          simp [List.isEmpty_iff.mp e] at mem
        exact ⟨k,by omega,by omega,h,mem,lt⟩
    · rename_i e
      constructor
      · exact fun hit => ⟨n,by omega,by omega,hit⟩
      · rintro ⟨k,lo,hi,⟨id,t⟩,mem,lt⟩
        by_cases eq : k = n
        · subst k
          exact ⟨_,mem,lt⟩
        obtain ⟨⟨i,u⟩,hu⟩ := List.exists_mem_of_ne_nil (events n) (fun h => e (by simp [h]))
        have low := (bounds mem).1
        have high := (bounds hu).2
        have := Rat.natCast_le_natCast.mpr (show n+1 ≤ k by omega)
        exact ⟨_,hu,by change t < cutoff at lt; change u < cutoff; grind⟩

theorem earliest_before (hits : List (Id × Rat)) (cutoff : Rat) :
    (∃ h ∈ earliest hits, h.2 < cutoff) ↔ ∃ h ∈ hits, h.2 < cutoff := by
  constructor
  · rintro ⟨⟨i,t⟩,h,lt⟩
    exact ⟨_,((mem_earliest ..).mp h).1,lt⟩
  · rintro ⟨h,m,lt⟩
    cases eq : (hits.map Prod.snd).min? with
    | none =>
      have := List.min?_eq_none_iff.mp eq
      simp at this
      simp [this] at m
    | some t =>
      obtain ⟨mem,bound⟩ := List.min?_eq_some_iff.mp eq
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      have := bound _ (List.mem_map.mpr ⟨h,m,rfl⟩)
      exact ⟨a,by simp [earliest,eq,ha],by grind⟩

/-- First solid obstacles along the free trajectory. Times are absolute entry
boundaries. Preserve ties in input order and stop after the first blocked step. -/
def blockers (ticks : Nat) : List (Id × Rat) :=
  if solids.isEmpty then [] else earliest (firstStep (f.entries solids) 0 ticks)

theorem blockers_before (ticks : Nat) (cutoff : Rat) :
    (∃ h ∈ f.blockers solids ticks, h.2 < cutoff) ↔
      ∃ n < ticks, ∃ s ∈ solids, ∃ t : Rat, 0 < t ∧ t < 1 ∧ (n : Rat) + t < cutoff ∧
        (f.body n).overlapAt (f.delta n) (s.2.body n) (s.2.delta n) t := by
  by_cases e : solids = []
  · simp [blockers,e]
  rw [blockers,ite_eq_right (by simp [e]),earliest_before,firstStep_before _ (fun h => f.entry_bounds solids h)]
  simp only [Nat.zero_le,true_and,Nat.zero_add]
  apply exists_congr
  intro n
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨i,t⟩,mem,lt⟩
    obtain ⟨b,hb,bounds,hit,rfl⟩ := (f.mem_entries ..).mp mem
    change (n : Rat) + bounds.1 < cutoff at lt
    obtain ⟨u,lo,hi,early,inside⟩ :=
      (Body.sweep_before _ _ _ _ (cutoff-n)).mp ⟨_,hit,by grind⟩
    exact ⟨_,hb,u,lo,hi,by grind,inside⟩
  · rintro ⟨⟨i,b⟩,hb,t,lo,hi,early,inside⟩
    obtain ⟨bounds,hit,lt⟩ :=
      (Body.sweep_before _ _ _ _ (cutoff-n)).mpr ⟨t,lo,hi,by grind,inside⟩
    exact ⟨(i,_),(f.mem_entries ..).mpr ⟨b,hb,bounds,hit,rfl⟩,by dsimp; grind⟩

theorem blocker_source {ticks : Nat} {id : Id} {time : Rat}
    (h : (id,time) ∈ f.blockers solids ticks) :
    ∃ n < ticks, ∃ b, (id,b) ∈ solids ∧ ∃ bounds,
      (f.body n).sweep (f.delta n) (b.body n) (b.delta n) = some bounds ∧ (n : Rat) + bounds.1 = time := by
  have source (count start : Nat) (m : (id,time) ∈ firstStep (f.entries solids) start count) :
      ∃ n < start+count, (id,time) ∈ f.entries solids n := by
    induction count generalizing start with
    | zero => simp [firstStep] at m
    | succ count ih =>
      rw [firstStep] at m
      split at m
      · obtain ⟨n,lt,hit⟩ := ih _ m
        exact ⟨n,by omega,hit⟩
      · exact ⟨start,by omega,m⟩
  unfold blockers at h
  split at h
  · contradiction
  obtain ⟨n,lt,hit⟩ := source ticks 0 ((mem_earliest ..).mp h).1
  exact ⟨n,by omega,(f.mem_entries ..).mp hit⟩

theorem blocker_first {ticks : Nat} {id : Id} {time : Rat}
    (h : (id,time) ∈ f.blockers solids ticks) :
    ¬ ∃ n < ticks, ∃ s ∈ solids, ∃ t : Rat, 0 < t ∧ t < 1 ∧ (n : Rat) + t < time ∧
      (f.body n).overlapAt (f.delta n) (s.2.body n) (s.2.delta n) t := by
  rw [← blockers_before]
  rintro ⟨⟨i,u⟩,other,lt⟩
  unfold blockers at h other
  split at h <;> rename_i e
  · contradiction
  rw [ite_eq_right e] at other
  have bound := ((mem_earliest ..).mp h).2 _ ((mem_earliest ..).mp other).1
  exact Rat.not_lt.mpr bound lt

/-- Translate each center by a common moving origin. -/
def shift (offset : Nat → Point) : Trajectory :=
  ⟨f.box,fun n => ((f.center n).1 + (offset n).1,(f.center n).2 + (offset n).2)⟩

theorem sweep_shift (b : Trajectory) (offset : Nat → Point) (n : Nat) :
    ((f.shift offset).body n).sweep ((f.shift offset).delta n)
        ((b.shift offset).body n) ((b.shift offset).delta n) =
      (f.body n).sweep (f.delta n) (b.body n) (b.delta n) := by
  have move (a c d e i k : Int) : (a+i-(c+k)) - (d+i-(e+k)) = (a-c)-(d-e) := by omega
  have dist (a b i : Int) : a+i-(b+i) = a-b := by omega
  simp only [Body.sweep,body,delta,shift,move,dist]

/-- Moving the observer leaves every first blocker and entry time unchanged. -/
theorem blockers_shift (offset : Nat → Point) (ticks : Nat) :
    (f.shift offset).blockers (solids.map fun (i,b) => (i,b.shift offset)) ticks =
      f.blockers solids ticks := by
  let scene := solids.map fun (i,b) => (i,b.shift offset)
  have same (n : Nat) : (f.shift offset).entries scene n = f.entries solids n := by
    simp [entries,scene,List.filterMap_map,Function.comp_def,sweep_shift]
  have scanEq (n count : Nat) :
      firstStep ((f.shift offset).entries scene) n count = firstStep (f.entries solids) n count := by
    induction count generalizing n with
    | zero => rfl
    | succ count ih => simp only [firstStep,same,ih]
  change (f.shift offset).blockers scene ticks = _
  unfold blockers
  rw [scanEq]
  simp [scene]

end Trajectory
end Gamelib.Motion
