import Gamelib.Time.CycleIntersection

namespace Gamelib.Cycle

/-- A recurring half-open window. Width zero never activates. -/
structure Pulse where
  cycle : Cycle
  width : Nat

namespace Pulse
variable (p : Pulse)

def Active (t : Nat) : Prop :=
  ∃ i, p.cycle.due i ≤ t ∧ t < p.cycle.due i + p.width

/-- A width of at least one period gives uninterrupted coverage after
the first start. Represent that case by a single cycle of period one. -/
def count := if p.cycle.period ≤ p.width then 1 else p.width

private def residues : List Cycle :=
  if p.cycle.period ≤ p.width then [⟨p.cycle.first,1,by decide⟩]
  else (List.range p.width).map fun i => {p.cycle with first := p.cycle.first + i}

private theorem length_residues : p.residues.length = p.count := by
  unfold residues count
  split <;> simp

private theorem residue_iff (t : Nat) :
    (∃ c ∈ p.residues, c.Occurs t) ↔ p.Active t := by
  unfold residues
  split
  next full =>
    simp [Occurs,Active,due]
    constructor
    · intro le
      let i := (t - p.cycle.first) / p.cycle.period
      have lo : i * p.cycle.period ≤ t - p.cycle.first := Nat.div_mul_le_self ..
      have hi : t - p.cycle.first < (i+1) * p.cycle.period :=
        (Nat.div_lt_iff_lt_mul p.cycle.positive).mp (Nat.lt_succ_self i)
      rw [Nat.succ_mul] at hi
      exact ⟨i,by omega,by omega⟩
    · rintro ⟨i,lo,_⟩
      omega
  next =>
    simp only [Active,List.mem_map,List.mem_range,occurs_iff,due]
    constructor
    · rintro ⟨_,⟨j,h,rfl⟩,i,eq⟩
      dsimp only at eq
      exact ⟨i,by omega,by omega⟩
    · rintro ⟨i,lo,hi⟩
      let j := t - (p.cycle.first + i * p.cycle.period)
      refine ⟨_,⟨j,by unfold j; omega,rfl⟩,i,?_⟩
      dsimp only
      unfold j
      omega

/-- Upper bound on the number of offset combinations before incompatible
choices are dropped. No offsets are materialized by this calculation. -/
def combinations (ps : List Pulse) := (ps.map count).prod

private def shared : List Pulse → List Cycle
  | [] => [⟨0,1,by decide⟩]
  | p :: ps =>
    let tail := shared ps
    p.residues.flatMap fun a => tail.filterMap a.intersect

private theorem shared_length (ps : List Pulse) : (shared ps).length ≤ combinations ps := by
  induction ps with
  | nil => simp [shared,combinations]
  | cons p ps ih =>
    rw [shared]
    change (p.residues.flatMap _).length ≤ p.count * combinations ps
    rw [← length_residues]
    generalize p.residues = xs
    induction xs with
    | nil => simp
    | cons c xs rest =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add rest (Nat.le_trans (List.length_filterMap_le ..) ih)

private theorem shared_iff (ps : List Pulse) (t : Nat) :
    (∃ c ∈ shared ps, c.Occurs t) ↔ ∀ p ∈ ps, p.Active t := by
  induction ps with
  | nil => simp [shared,Occurs]
  | cons p ps ih =>
    rw [shared,List.forall_mem_cons,← ih,← residue_iff]
    simp only [List.mem_flatMap,List.mem_filterMap]
    constructor
    · rintro ⟨c,⟨a,ma,b,mb,hit⟩,occ⟩
      obtain ⟨ha,hb⟩ := (a.intersect_spec b t).mp ⟨c,hit,occ⟩
      exact ⟨⟨a,ma,ha⟩,b,mb,hb⟩
    · rintro ⟨⟨a,ma,ha⟩,b,mb,hb⟩
      obtain ⟨c,hit,occ⟩ := (a.intersect_spec b t).mpr ⟨ha,hb⟩
      exact ⟨c,⟨a,ma,b,mb,hit⟩,occ⟩

/-- Earliest tick inside every recurring window. An empty list accepts zero. -/
def firstCommon (ps : List Pulse) : Option Nat :=
  if combinations ps = 0 then none else ((shared ps).map Cycle.first).min?

theorem firstCommon_spec (ps : List Pulse) :
    match firstCommon ps with
    | none => ∀ t, ¬ ∀ p ∈ ps, p.Active t
    | some t => (∀ p ∈ ps, p.Active t) ∧ ∀ u, (∀ p ∈ ps, p.Active u) → t ≤ u := by
  unfold firstCommon
  by_cases empty : combinations ps = 0
  · rw [ite_eq_left empty]
    intro t ok
    obtain ⟨c,m,_⟩ := (shared_iff ps t).mpr ok
    have len := shared_length ps
    have := List.length_pos_of_mem m
    omega
  rw [ite_eq_right empty]
  cases h : ((shared ps).map Cycle.first).min? with
  | none =>
    intro t ok
    obtain ⟨c,m,_⟩ := (shared_iff ps t).mpr ok
    have mem : c.first ∈ (shared ps).map Cycle.first := List.mem_map_of_mem m
    rw [List.min?_eq_none_iff.mp h] at mem
    contradiction
  | some t =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp mem
    refine ⟨(shared_iff ..).mp ⟨c,m,Nat.le_refl _,by simp⟩,?_⟩
    intro u ok
    obtain ⟨b,mb,hb⟩ := (shared_iff ps u).mpr ok
    exact Nat.le_trans (least _ (List.mem_map_of_mem mb)) hb.1

/-- Test one tick without expanding the window into individual offsets. -/
def active (t : Nat) : Bool :=
  p.cycle.first ≤ t && (t - p.cycle.first) % p.cycle.period < p.width

theorem active_iff (t : Nat) : p.active t ↔ p.Active t := by
  simp only [active,Bool.and_eq_true,decide_eq_true_eq,Active,due]
  have pos := p.cycle.positive
  have eq := Nat.mod_add_div (t-p.cycle.first) p.cycle.period
  rw [Nat.mul_comm p.cycle.period] at eq
  constructor
  · rintro ⟨le,h⟩
    exact ⟨(t-p.cycle.first)/p.cycle.period,by omega,by omega⟩
  · rintro ⟨i,lo,hi⟩
    have n := (Nat.le_div_iff_mul_le pos).mpr
      (show i*p.cycle.period ≤ t-p.cycle.first by omega)
    have := Nat.mul_le_mul_right p.cycle.period n
    omega

/-- Each active window counts once even if successive copies overlap. -/
def concurrent (ps : List Pulse) (t : Nat) := ps.countP (fun q => q.active t)

/-- Upper bound on combinations of offsets when any subset can be active. -/
def subsetCount (ps : List Pulse) := (ps.map fun q => q.count + 1).prod

/-- Each pair gives a cycle and a guaranteed number of active windows.
At every tick at least one pair gives the exact count. -/
def overlaps : List Pulse → List (Cycle × Nat)
  | [] => [(⟨0,1,by decide⟩,0)]
  | q :: qs =>
    let rest := overlaps qs
    rest ++ q.residues.flatMap fun a =>
      rest.filterMap fun (b,n) => (a.intersect b).map (·,n+1)

theorem overlaps_length (ps : List Pulse) : (overlaps ps).length ≤ subsetCount ps := by
  induction ps with
  | nil => simp [overlaps,subsetCount]
  | cons q qs ih =>
    rw [overlaps,List.length_append]
    change _ ≤ (q.count + 1) * subsetCount qs
    rw [Nat.succ_mul,Nat.add_comm (q.count * _)]
    apply Nat.add_le_add ih
    rw [← length_residues]
    generalize q.residues = xs
    induction xs with
    | nil => simp
    | cons c xs rest =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add rest (Nat.le_trans (List.length_filterMap_le ..) ih)

theorem overlaps_spec (ps : List Pulse) (t : Nat) :
    (∀ e ∈ overlaps ps, e.1.Occurs t → e.2 ≤ concurrent ps t) ∧
    ∃ c, (c,concurrent ps t) ∈ overlaps ps ∧ c.Occurs t := by
  induction ps with
  | nil =>
    refine ⟨by simp [overlaps,concurrent],⟨0,1,by decide⟩,by simp [overlaps,concurrent],?_⟩
    simp [Occurs]
  | cons q qs ih =>
    have eq : concurrent (q::qs) t = concurrent qs t + if q.active t then 1 else 0 := by
      simp [concurrent,List.countP_cons]
    rw [eq,overlaps]
    obtain ⟨bound,c,mc,hc⟩ := ih
    constructor
    · rintro ⟨d,n⟩ mem hd
      rcases List.mem_append.mp mem with old | new
      · exact Nat.le_trans (bound _ old hd) (Nat.le_add_right ..)
      obtain ⟨a,ma,h⟩ := List.mem_flatMap.mp new
      obtain ⟨⟨b,m⟩,mb,hit⟩ := List.mem_filterMap.mp h
      obtain ⟨e,he,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      obtain ⟨ha,hb⟩ := (a.intersect_spec b t).mp ⟨d,he,hd⟩
      have on := (q.active_iff t).mpr ((q.residue_iff t).mp ⟨a,ma,ha⟩)
      rw [ite_eq_left on]
      exact Nat.add_le_add_right (bound _ mb hb) _
    · split
      next on =>
        obtain ⟨a,ma,ha⟩ := (q.residue_iff t).mpr ((q.active_iff t).mp on)
        obtain ⟨d,hd,occ⟩ := (a.intersect_spec c t).mpr ⟨ha,hc⟩
        refine ⟨d,List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ma,?_⟩),occ⟩
        exact List.mem_filterMap.mpr ⟨_,mc,Option.map_eq_some_iff.mpr ⟨d,hd,rfl⟩⟩
      next => exact ⟨c,List.mem_append_left _ mc,hc⟩

end Pulse
end Gamelib.Cycle
