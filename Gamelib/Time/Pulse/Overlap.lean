import Gamelib.Time.Pulse.Residues

/-! Count active windows for each compatible subset of offsets. -/

namespace Gamelib.Cycle.Pulse

/-- Upper bound on combinations of offsets when any subset can be active. -/
def subsetCount (ps : List Pulse) := (ps.map fun q => q.count + 1).prod

private def subsetCountTR (ps : List Pulse) := ps.foldl (fun n q => n * (q.count + 1)) 1

@[csimp] private theorem subsetCount_eq : subsetCount = subsetCountTR := by
  funext ps
  rw [subsetCount, List.prod_eq_foldl, List.foldl_map]
  rfl

/-- Each pair gives a cycle and a guaranteed number of active windows.
At every tick at least one pair gives the exact count. -/
def overlaps : List Pulse → List (Cycle × Nat)
  | [] => [(⟨0,1,by decide⟩,0)]
  | q :: qs =>
    let rest := overlaps qs
    rest ++ q.residues.flatMap fun a =>
      rest.filterMap fun (b,n) => (a.intersect b).map (·,n+1)

private def overlapsTR (ps : List Pulse) : List (Cycle × Nat) :=
  ps.reverse.foldl (fun rest q =>
    rest ++ q.residues.flatMap fun a =>
      rest.filterMap fun (b,n) => (a.intersect b).map (·,n+1)) [(⟨0,1,by decide⟩,0)]

@[csimp] private theorem overlaps_eq : overlaps = overlapsTR := by
  funext ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [overlaps, ih, overlapsTR]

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

end Gamelib.Cycle.Pulse
