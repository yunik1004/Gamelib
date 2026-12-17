import Gamelib.Core.Foundation.Lists
import Gamelib.Time.Capacity.Peak.After

namespace Gamelib.Capacity

variable {I K : Type} [DecidableEq I] [DecidableEq K]
  (owner : I) (bookings : List (Booking I K))

private def starts :=
  ((bookings.filter (·.owner == owner)).map fun b => (b.slot.start,b.task)).eraseDups

private def resident (t : Nat) (k : K) :=
  bookings.any fun b => b.owner == owner && b.slot.active t && b.task == k

private theorem resident_iff (t : Nat) (k : K) :
    resident owner bookings t k = true ↔ k ∈ activeAt owner bookings t := by
  simp [resident,activeAt,List.mem_map,and_assoc]

/-- Load each key when it first becomes active or returns after an idle tick.
Adjacent bookings keep the allocation. The pool starts empty. -/
def acquisitions : List (Nat × K) :=
  let fresh := (starts owner bookings).filter fun (t,k) =>
    t == 0 || !resident owner bookings (t-1) k
  fresh.mergeSort fun a b => a.1 ≤ b.1

theorem acquisitions_nodup : (acquisitions owner bookings).Nodup := by
  unfold acquisitions
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact (eraseDups_nodup _).sublist (List.filter_sublist ..)

theorem acquisitions_order :
    (acquisitions owner bookings).Pairwise fun a b => a.1 ≤ b.1 :=
  (List.pairwise_mergeSort (le := fun a b : Nat × K => a.1 ≤ b.1)
    (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)

omit [DecidableEq K] in
private theorem active_iff (t : Nat) (k : K) :
    k ∈ activeAt owner bookings t ↔ ∃ b ∈ bookings, b.owner = owner ∧
      b.slot.start ≤ t ∧ t < b.slot.stop ∧ b.task = k := by
  simp [activeAt,Window.active,and_assoc]

theorem mem_acquisitions (t : Nat) (k : K) :
    (t,k) ∈ acquisitions owner bookings ↔
      k ∈ activeAt owner bookings t ∧ (t = 0 ∨ k ∉ activeAt owner bookings (t-1)) := by
  simp only [acquisitions,List.mem_mergeSort,List.mem_filter,starts,List.mem_eraseDups,
    List.mem_map,beq_iff_eq,Prod.mk.injEq,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,resident_iff]
  constructor
  · rintro ⟨⟨b,⟨mem,pool⟩,rfl,rfl⟩,fresh⟩
    exact ⟨(active_iff owner bookings _ _).mpr
      ⟨b,mem,pool,Nat.le_refl _,b.slot.ordered,rfl⟩,fresh⟩
  · rintro ⟨active,fresh⟩
    obtain ⟨b,mem,pool,lo,hi,key⟩ := (active_iff owner bookings _ _).mp active
    refine ⟨⟨b,⟨mem,pool⟩,?_,key⟩,fresh⟩
    by_cases h : b.slot.start = t
    · exact h
    have prev := (active_iff owner bookings (t-1) k).mpr
      ⟨b,mem,pool,by omega,by omega,key⟩
    exact ((fresh.resolve_left (by omega)) prev).elim

theorem acquired_of_active (t : Nat) (k : K) (active : k ∈ activeAt owner bookings t) :
    ∃ u ≤ t, (u,k) ∈ acquisitions owner bookings := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,(mem_acquisitions owner bookings _ _).mpr ⟨active,.inl rfl⟩⟩
  | succ t ih =>
    by_cases prev : k ∈ activeAt owner bookings t
    · obtain ⟨u,le,hit⟩ := ih prev
      exact ⟨u,by omega,hit⟩
    · exact ⟨_,Nat.le_refl _,(mem_acquisitions owner bookings _ _).mpr ⟨active,.inr prev⟩⟩

/-- Sum the price of each acquisition. A constant price of one counts loads. -/
def acquisitionCost (price : K → Nat) :=
  (((acquisitions owner bookings).map Prod.snd).map price).sum

variable (initial : List K)

/-- The keys present immediately before tick zero come from the preceding schedule. -/
def residentBefore (t : Nat) :=
  if t = 0 then initial else activeAt owner bookings (t-1)

/-- Skip loads at tick zero for keys carried over from the previous schedule.
An initial key with no booking at zero is released immediately. -/
def acquisitionsFrom :=
  (acquisitions owner bookings).filter fun p => decide (p.1 ≠ 0 ∨ p.2 ∉ initial)

theorem acquisitionsFrom_nil :
    acquisitionsFrom owner bookings [] = acquisitions owner bookings := by
  simp [acquisitionsFrom]

theorem acquisitionsFrom_nodup : (acquisitionsFrom owner bookings initial).Nodup :=
  (acquisitions_nodup owner bookings).sublist (List.filter_sublist ..)

theorem acquisitionsFrom_order :
    (acquisitionsFrom owner bookings initial).Pairwise fun a b => a.1 ≤ b.1 :=
  (acquisitions_order owner bookings).sublist (List.filter_sublist ..)

theorem mem_acquisitionsFrom (t : Nat) (k : K) :
    (t,k) ∈ acquisitionsFrom owner bookings initial ↔
      k ∈ activeAt owner bookings t ∧ k ∉ residentBefore owner bookings initial t := by
  by_cases h : t = 0 <;> simp [acquisitionsFrom,mem_acquisitions,residentBefore,h]

/-- Charge each load after accounting for the preceding schedule. -/
def acquisitionCostFrom (price : K → Nat) :=
  (((acquisitionsFrom owner bookings initial).map Prod.snd).map price).sum

theorem acquisitionCostFrom_nil (price : K → Nat) :
    acquisitionCostFrom owner bookings [] price = acquisitionCost owner bookings price := by
  rw [acquisitionCostFrom,acquisitionsFrom_nil,acquisitionCost]

theorem acquisitionCostFrom_le (price : K → Nat) :
    acquisitionCostFrom owner bookings initial price ≤ acquisitionCost owner bookings price := by
  simp only [acquisitionCostFrom,acquisitionCost,List.map_map]
  exact sum_le_of_nodup_subset _ (acquisitionsFrom_nodup owner bookings initial)
    (List.filter_sublist ..).subset

private def stops :=
  let ends := (bookings.filter (·.owner == owner)).map fun b => (b.slot.stop,b.task)
  (initial.map (fun k => (0,k)) ++ ends).eraseDups

/-- Release a key when its final active reference ends. Include unused initial
keys at tick zero and the releases after the last occupied tick. -/
def releasesFrom : List (Nat × K) :=
  ((stops owner bookings initial).filter fun p => !resident owner bookings p.1 p.2).mergeSort
    fun a b => a.1 ≤ b.1

theorem releasesFrom_nodup : (releasesFrom owner bookings initial).Nodup := by
  unfold releasesFrom
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact (eraseDups_nodup _).sublist (List.filter_sublist ..)

theorem releasesFrom_order :
    (releasesFrom owner bookings initial).Pairwise fun a b => a.1 ≤ b.1 :=
  (List.pairwise_mergeSort (le := fun a b : Nat × K => a.1 ≤ b.1)
    (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)

theorem mem_releasesFrom (t : Nat) (k : K) :
    (t,k) ∈ releasesFrom owner bookings initial ↔
      k ∈ residentBefore owner bookings initial t ∧ k ∉ activeAt owner bookings t := by
  simp only [releasesFrom,List.mem_mergeSort,List.mem_filter,stops,List.mem_eraseDups,
    List.mem_append,List.mem_map,beq_iff_eq,Prod.mk.injEq,Bool.not_eq_true',
    ← Bool.not_eq_true,resident_iff]
  constructor
  · rintro ⟨(⟨_,mem,rfl,rfl⟩ | ⟨b,⟨mem,pool⟩,rfl,rfl⟩),off⟩
    · exact ⟨mem,off⟩
    · have lt := b.slot.ordered
      rw [residentBefore,ite_eq_right (by omega)]
      exact ⟨(active_iff owner bookings _ _).mpr ⟨b,mem,pool,by omega,by omega,rfl⟩,off⟩
  · rintro ⟨before,off⟩
    refine ⟨?_,off⟩
    unfold residentBefore at before
    split at before
    · exact .inl ⟨k,before,by omega,rfl⟩
    obtain ⟨b,mem,pool,lo,hi,key⟩ := (active_iff owner bookings _ _).mp before
    refine .inr ⟨b,⟨mem,pool⟩,?_,key⟩
    by_cases h : b.slot.stop = t
    · exact h
    exact (off ((active_iff owner bookings _ _).mpr ⟨b,mem,pool,by omega,by omega,key⟩)).elim

/-- Applying the releases and loads at a tick gives exactly the scheduled keys. -/
theorem active_iff_changes (t : Nat) (k : K) :
    k ∈ activeAt owner bookings t ↔
      (k ∈ residentBefore owner bookings initial t ∧ (t,k) ∉ releasesFrom owner bookings initial) ∨
        (t,k) ∈ acquisitionsFrom owner bookings initial := by
  rw [mem_releasesFrom,mem_acquisitionsFrom]
  grind

/-- Each acquisition contributes to a rolling budget for exactly `width` ticks,
starting at the load tick. Use additive capacity to count repeated loads. -/
def acquisitionWindows (width : Nat) : List (Booking I K) :=
  if h : 0 < width then
    (acquisitionsFrom owner bookings initial).map fun p =>
      ⟨owner,p.2,⟨p.1,p.1 + width,by omega⟩⟩
  else []

/-- At tick `t` the budget includes the current tick and up to `width - 1`
preceding ticks. A zero width gives an empty list. -/
theorem activeAt_acquisitionWindows (width t : Nat) :
    activeAt owner (acquisitionWindows owner bookings initial width) t =
      ((acquisitionsFrom owner bookings initial).filter fun p =>
        p.1 ≤ t && t < p.1 + width).map Prod.snd := by
  unfold acquisitionWindows
  split
  · simp [activeAt,List.filter_map,Function.comp_def,Window.active]
  · have eq : width = 0 := by omega
    have empty : ((acquisitionsFrom owner bookings initial).filter fun p =>
        p.1 ≤ t && t < p.1 + width) = [] := by
      simp [List.filter_eq_nil_iff,eq]
    rw [empty]
    rfl

end Gamelib.Capacity

namespace Gamelib

/-- A rolling loading budget at the start of a scene. Use `advance` to
preserve both resident keys and unexpired charges at the next transition. -/
structure LoadBudget (I K : Type) where
  private mk ::
  owner : I
  width : Nat
  initial : List K
  prior : List (Booking I K)
  prior_zero : ∀ b ∈ prior, b.slot.start = 0

namespace LoadBudget
variable {I K : Type}

/-- Start tracking charges. Initial keys are already resident at no cost. -/
def start (owner : I) (width : Nat) (initial : List K := []) : LoadBudget I K :=
  ⟨owner,width,initial,[],by simp⟩

variable [DecidableEq I] [DecidableEq K] (budget : LoadBudget I K)
  (scene : List (Booking I K))

/-- All charges on the scene's local clock, including those still in effect. -/
def windows :=
  budget.prior ++ Capacity.acquisitionWindows budget.owner scene budget.initial budget.width

theorem load_windows (pool : Capacity K) (t : Nat) :
    pool.loadAt budget.owner (budget.windows scene) t =
      pool.loadAt budget.owner budget.prior t +
      pool.loadAt budget.owner
        (Capacity.acquisitionWindows budget.owner scene budget.initial budget.width) t := by
  simp [windows,Capacity.loadAt,Capacity.activeAt,Capacity.load]

private def carry (cut : Nat) (b : Booking I K) : Option (Booking I K) :=
  if h : b.slot.start < cut ∧ cut < b.slot.stop then
    some ⟨b.owner,b.task,⟨0,b.slot.stop - cut,by omega⟩⟩
  else none

/-- Switch scenes immediately before tick `cut`. Ignore later bookings and
loads at the cut itself. A zero-length scene leaves the budget unchanged. -/
def advance (cut : Nat) : LoadBudget I K :=
  if cut = 0 then budget else
    ⟨budget.owner,budget.width,Capacity.residentBefore budget.owner scene budget.initial cut,
      (budget.windows scene).filterMap (carry cut),by
        intro b mem
        obtain ⟨x,_,eq⟩ := List.mem_filterMap.mp mem
        unfold carry at eq
        split at eq <;> cases eq
        rfl⟩

theorem advance_initial (cut : Nat) :
    (budget.advance scene cut).initial =
      Capacity.residentBefore budget.owner scene budget.initial cut := by
  by_cases h : cut = 0 <;> simp [advance,Capacity.residentBefore,h]

omit [DecidableEq K] in
private theorem active_carry (owner : I) (bs : List (Booking I K)) (cut t : Nat) :
    Capacity.activeAt owner (bs.filterMap (carry cut)) t =
      Capacity.activeAt owner (bs.filter (fun b => b.slot.start < cut)) (cut+t) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [Capacity.activeAt,Window.active] at ih ⊢
    rw [List.filterMap_cons,carry]
    by_cases h : b.slot.start < cut ∧ cut < b.slot.stop
    · rw [dite_eq_left h]
      have same : t < b.slot.stop - cut ↔ cut + t < b.slot.stop := by omega
      simp [List.filter_cons,h.1,show b.slot.start ≤ cut+t by omega,
        same] <;> split <;> simp [ih]
    · rw [dite_eq_right h]
      by_cases h : b.slot.start < cut
      · simp [h,show ¬ cut+t < b.slot.stop by omega,ih]
      · simp [h,ih]

/-- At every tick of the next scene, carried charges are exactly the earlier
loads that still count at the corresponding tick on the old clock. -/
theorem active_prior (cut t : Nat) (positive : 0 < cut) :
    Capacity.activeAt budget.owner (budget.advance scene cut).prior t =
      Capacity.activeAt budget.owner
        ((budget.windows scene).filter fun b => b.slot.start < cut) (cut+t) := by
  rw [advance,ite_eq_right (by omega)]
  exact active_carry _ _ _ _

end LoadBudget

variable {I K : Type}

namespace Capacity
variable [DecidableEq I] (owner : I) (bs : List (Booking I K))

theorem residentBefore_suffixAt (initial : List K) (cut t : Nat) :
    residentBefore owner (Booking.suffixAt cut bs) (residentBefore owner bs initial cut) t =
      residentBefore owner bs initial (cut+t) := by
  cases t with
  | zero => simp [residentBefore]
  | succ t => simp [residentBefore,activeAt_suffixAt]

variable [DecidableEq K] (initial : List K)

/-- Restoring the original clock on resumed loads recovers every load from
the cut onward, including repeated loads of the same key. -/
theorem acquisitionsFrom_suffixAt (cut : Nat) :
    ((acquisitionsFrom owner (Booking.suffixAt cut bs) (residentBefore owner bs initial cut)).map
      fun p => (cut+p.1,p.2)).Perm
      ((acquisitionsFrom owner bs initial).filter fun p => !(decide (p.1 < cut))) := by
  apply (List.perm_ext_iff_of_nodup _ ((acquisitionsFrom_nodup owner bs initial).sublist
    (List.filter_sublist ..))).mpr
  · rintro ⟨t,k⟩
    simp only [List.mem_map,Prod.exists,Prod.mk.injEq,List.mem_filter,Bool.not_eq_true',
      decide_eq_false_iff_not,mem_acquisitionsFrom,activeAt_suffixAt,residentBefore_suffixAt]
    constructor
    · rintro ⟨u,_,mem,rfl,rfl⟩
      exact ⟨mem,by omega⟩
    · rintro ⟨mem,le⟩
      have eq : cut+(t-cut) = t := by omega
      exact ⟨t-cut,k,by rw [eq]; exact mem,eq,rfl⟩
  · rw [List.Nodup,List.pairwise_map]
    exact (acquisitionsFrom_nodup _ _ _).imp (by
      rintro ⟨a,x⟩ ⟨b,y⟩ ne
      simp at *
      exact ne)

end Capacity

namespace LoadBudget
variable [DecidableEq I] [DecidableEq K] (budget : LoadBudget I K)
  (scene : List (Booking I K))

private theorem late (cut t : Nat) :
    (Capacity.activeAt budget.owner
      (Capacity.acquisitionWindows budget.owner (Booking.suffixAt cut scene)
        (Capacity.residentBefore budget.owner scene budget.initial cut) budget.width) t).Perm
      (Capacity.activeAt budget.owner
        ((Capacity.acquisitionWindows budget.owner scene budget.initial budget.width).filter
          fun b => !(decide (b.slot.start < cut))) (cut+t)) := by
  by_cases pos : 0 < budget.width
  · rw [Capacity.activeAt_acquisitionWindows]
    have perm := (Capacity.acquisitionsFrom_suffixAt budget.owner scene budget.initial cut).filter
      (fun p => p.1 ≤ cut+t && cut+t < p.1 + budget.width)
    simpa [Capacity.acquisitionWindows,pos,Capacity.activeAt,List.filter_map,Window.active,
      Function.comp_def,Nat.add_assoc] using perm.map Prod.snd
  · simp [Capacity.acquisitionWindows,pos,Capacity.activeAt]

private theorem prior_at (cut t : Nat) :
    Capacity.activeAt budget.owner (budget.advance scene cut).prior t =
      Capacity.activeAt budget.owner budget.prior (cut+t) ++
      Capacity.activeAt budget.owner
        ((Capacity.acquisitionWindows budget.owner scene budget.initial budget.width).filter
          fun b => b.slot.start < cut) (cut+t) := by
  by_cases h : cut = 0
  · simp [h,advance,Capacity.activeAt]
  rw [active_prior budget scene cut t (by omega),windows,List.filter_append,
    List.filter_eq_self.mpr (show ∀ b ∈ budget.prior, decide (b.slot.start < cut) = true from
      fun b mem => decide_eq_true (by rw [budget.prior_zero b mem]; omega))]
  simp [Capacity.activeAt]

/-- Resuming the same schedule preserves every charge at the corresponding
tick. The order of keys loaded simultaneously may change. -/
theorem active_advance_suffixAt (cut t : Nat) :
    (Capacity.activeAt (budget.advance scene cut).owner
      ((budget.advance scene cut).windows (Booking.suffixAt cut scene)) t).Perm
      (Capacity.activeAt budget.owner (budget.windows scene) (cut+t)) := by
  have own : (budget.advance scene cut).owner = budget.owner := by unfold advance; split <;> rfl
  have width : (budget.advance scene cut).width = budget.width := by unfold advance; split <;> rfl
  have append (xs ys : List (Booking I K)) (u : Nat) :
      Capacity.activeAt budget.owner (xs ++ ys) u =
        Capacity.activeAt budget.owner xs u ++ Capacity.activeAt budget.owner ys u := by
    simp [Capacity.activeAt]
  rw [windows,own,width,advance_initial,append,prior_at,windows,append,List.append_assoc]
  apply List.Perm.append_left
  apply List.Perm.trans ((budget.late scene cut t).append_left _)
  rw [← append]
  exact ((List.filter_append_perm (fun b : Booking I K => b.slot.start < cut) _).filter
    (fun b => b.owner == budget.owner && b.slot.active (cut+t))).map Booking.task

theorem loadAt_advance_suffixAt (pool : Capacity K) (cut t : Nat) :
    pool.loadAt (budget.advance scene cut).owner
      ((budget.advance scene cut).windows (Booking.suffixAt cut scene)) t =
      pool.loadAt budget.owner (budget.windows scene) (cut+t) :=
  ((budget.active_advance_suffixAt scene cut t).map pool.cost).sum_nat

/-- Resuming a schedule gives the same remaining peak and earliest time as
querying the original charges directly. The resumed clock starts at zero. -/
theorem peak_advance_suffixAt (pool : Capacity K) (cut : Nat) :
    let next := budget.advance scene cut
    let rest := next.windows (Booking.suffixAt cut scene)
    pool.peak next.owner rest = pool.peakAfter budget.owner (budget.windows scene) cut ∧
    cut + pool.peakTime next.owner rest =
      pool.peakTimeAfter budget.owner (budget.windows scene) cut := by
  intro next rest
  let bs := budget.windows scene
  let u := pool.peakTime next.owner rest
  let v := pool.peakTimeAfter budget.owner bs cut
  have atU : pool.loadAt budget.owner bs (cut+u) = pool.peak next.owner rest :=
    (budget.loadAt_advance_suffixAt scene pool cut u).symm
  obtain ⟨le,atV⟩ := pool.peakAfter_at budget.owner bs cut
  have add : cut+(v-cut) = v := Nat.add_sub_of_le le
  have atRest : pool.loadAt next.owner rest (v-cut) = pool.peakAfter budget.owner bs cut := by
    rw [show pool.loadAt next.owner rest (v-cut) = pool.loadAt budget.owner bs (cut+(v-cut)) from
      budget.loadAt_advance_suffixAt scene pool cut _,add]
    exact atV
  have a := pool.peak_spec next.owner rest (v-cut)
  have b := pool.peakAfter_spec budget.owner bs cut (cut+u) (Nat.le_add_right ..)
  rw [atRest] at a
  rw [atU] at b
  have eq := Nat.le_antisymm b.1 a.1
  refine ⟨eq,Nat.le_antisymm ?_ (b.2 eq)⟩
  exact Nat.le_trans (Nat.add_le_add_left (a.2 eq.symm) cut) (Nat.le_of_eq add)

end LoadBudget
end Gamelib
