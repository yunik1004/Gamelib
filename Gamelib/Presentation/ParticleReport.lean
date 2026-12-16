import Gamelib.Core.Threshold
import Gamelib.Presentation.ParticlePeak

namespace Gamelib.Particle

/-- One marker and template pair, aggregating all its live repetitions.
Indices start at zero and refer to the original lists. -/
structure Contribution (E I : Type) where
  markerIndex : Nat
  marker : Timed Nat E
  templateIndex : Nat
  source : I
  count : Nat
  unitCost : Nat
  deriving Repr, DecidableEq

variable {E I : Type}

def Contribution.load (row : Contribution E I) := row.unitCost * row.count

variable (w : Window) (markers : Timeline Nat E) (templates : E → List (Emitter I))
  (cost : I → Nat)

private def rows (t : Nat) : List (Contribution E I) :=
  markers.zipIdx.flatMap fun (m,i) =>
    (templates m.event).zipIdx.map fun (e,j) =>
      ⟨i,m,j,e.id,e.markerLive w m.atTime t,cost e.id⟩

/-- Positive contributions in marker order, then template order. -/
def loopContributions (t : Nat) :=
  (rows w markers templates cost t).filter fun row => 0 < row.load

theorem loopContributions_positive (t : Nat) (row : Contribution E I)
    (mem : row ∈ loopContributions w markers templates cost t) : 0 < row.load :=
  of_decide_eq_true (List.mem_filter.mp mem).2

private theorem sum_positive (xs : List (Contribution E I)) :
    ((xs.filter fun r => 0 < r.load).map Contribution.load).sum =
      (xs.map Contribution.load).sum := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    by_cases pos : 0 < r.load
    · simp [pos,ih]
    · simp [show r.load = 0 by omega,ih]

theorem loopContributions_sum (t : Nat) :
    ((loopContributions w markers templates cost t).map Contribution.load).sum =
      loopLoadAt w markers templates cost t := by
  rw [loopContributions, sum_positive, loopLoadAt_sources, rows, sources, List.map_flatMap,
    List.map_flatMap]
  apply congrArg List.sum
  conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 markers]
  rw [List.flatMap_map]
  congr 1
  funext pair
  obtain ⟨m,i⟩ := pair
  simp only [List.map_map,Function.comp_def,Contribution.load]
  conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 (templates m.event)]
  rw [List.map_map]
  rfl

/-- Evidence for a failed pool budget. -/
structure Overload (E I : Type) where
  tick : Nat
  contributions : List (Contribution E I)
  deriving Repr, DecidableEq

def Overload.load (r : Overload E I) := (r.contributions.map Contribution.load).sum

def loopOverloadReport (limit : Nat) :=
  (firstLoopOverload w markers templates cost limit).map fun t =>
    Overload.mk t (loopContributions w markers templates cost t)

theorem loopOverloadReport_spec (limit : Nat) :
    match loopOverloadReport w markers templates cost limit with
    | none => ∀ t, loopLoadAt w markers templates cost t ≤ limit
    | some r => limit < r.load ∧ r.load = loopLoadAt w markers templates cost r.tick ∧
        (∀ row ∈ r.contributions, 0 < row.load) ∧
        ∀ u < r.tick, loopLoadAt w markers templates cost u ≤ limit := by
  have h := firstLoopOverload_spec w markers templates cost limit
  unfold loopOverloadReport
  cases hit : firstLoopOverload w markers templates cost limit with
  | none => rw [hit] at h; exact h
  | some t =>
    rw [hit] at h
    have eq := loopContributions_sum w markers templates cost t
    exact ⟨Nat.lt_of_lt_of_eq h.1 eq.symm,eq,loopContributions_positive w markers templates cost t,h.2⟩

/-- Resolve a row back to its exact declaration, even when names repeat. -/
theorem loopContributions_source (t : Nat) (row : Contribution E I)
    (mem : row ∈ loopContributions w markers templates cost t) :
    markers[row.markerIndex]? = some row.marker ∧
    ∃ e, (templates row.marker.event)[row.templateIndex]? = some e ∧
      row.source = e.id ∧ row.count = e.markerLive w row.marker.atTime t ∧
      row.unitCost = cost e.id := by
  obtain ⟨⟨m,i⟩,hm,inner⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  obtain ⟨⟨e,j⟩,he,eq⟩ := List.mem_map.mp inner
  subst row
  exact ⟨List.mem_zipIdx_iff_getElem?.mp hm,e,List.mem_zipIdx_iff_getElem?.mp he,rfl,rfl,rfl⟩

/-- Report the first excess with an exclusive emission cutoff. -/
def loopOverloadReportUntil (cut limit : Nat) :=
  (firstLoopOverloadUntil w markers templates cost cut limit).map fun t =>
    Overload.mk t (loopContributions w markers templates cost t)

theorem loopOverloadReportUntil_spec (cut limit : Nat) :
    match loopOverloadReportUntil w markers templates cost cut limit with
    | none => ∀ t, loopLoadAt w markers templates cost t cut ≤ limit
    | some r => r.tick < cut ∧ limit < r.load ∧ r.load = loopLoadAt w markers templates cost r.tick cut ∧
        (∀ row ∈ r.contributions, 0 < row.load) ∧
        ∀ u < r.tick, loopLoadAt w markers templates cost u cut ≤ limit := by
  have h := firstLoopOverloadUntil_spec w markers templates cost cut limit
  unfold loopOverloadReportUntil
  cases hit : firstLoopOverloadUntil w markers templates cost cut limit with
  | none => rw [hit] at h; exact h
  | some t =>
    rw [hit] at h
    have eq := (loopContributions_sum w markers templates cost t).trans
      (loopLoadAt_before_cut w markers templates cost h.1).symm
    exact ⟨h.1,Nat.lt_of_lt_of_eq h.2.1 eq.symm,eq,loopContributions_positive w markers templates cost t,
      h.2.2⟩

/-- How many copies fit alongside a fixed load. A maximum of
zero means the fixed load fits but one copy would exceed the budget. -/
inductive CopyLimit where
  | infeasible
  | maximum (copies : Nat)
  | unlimited
  deriving Repr, DecidableEq

def CopyLimit.allows (limit : CopyLimit) (n : Nat) : Bool :=
  match limit with
  | .infeasible => false
  | .maximum k => n ≤ k
  | .unlimited => true

variable (fixed extra : I → Nat)

/-- Unit cost for a fixed layer and a synchronized group repeated n times. -/
def copyCost (n : Nat) (i : I) := fixed i + n * extra i

theorem loopLoadAt_copies (n t cut : Nat) :
    loopLoadAt w markers templates (copyCost fixed extra n) t cut =
      loopLoadAt w markers templates fixed t cut +
        n * loopLoadAt w markers templates extra t cut := by
  simp only [loopLoadAt_cut_sources]
  generalize sources markers templates = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [copyCost,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega

/-- Search the combined load at coincident ticks. The peak of a single
additional copy supplies a finite upper bound whenever it costs anything. -/
def loopCopyLimit (budget : Nat) : CopyLimit :=
  let peak := (loopPeak w markers templates extra).2
  if peak = 0 then
    if (loopPeak w markers templates fixed).2 ≤ budget then .unlimited else .infeasible
  else
    match Threshold.greatest? (fun n =>
        decide ((loopPeak w markers templates (copyCost fixed extra n)).2 ≤ budget))
        (budget / peak) with
    | none => .infeasible
    | some n => .maximum n

/-- The reported counts are exactly those safe at every tick for every
shared emission cutoff, including ticks after emission stops. -/
theorem loopCopyLimit_iff (budget n : Nat) :
    (loopCopyLimit w markers templates fixed extra budget).allows n ↔
      ∀ t cut, loopLoadAt w markers templates fixed t cut +
        n * loopLoadAt w markers templates extra t cut ≤ budget := by
  let fits := fun k => ∀ t cut, loopLoadAt w markers templates fixed t cut +
    k * loopLoadAt w markers templates extra t cut ≤ budget
  let check := fun k => decide ((loopPeak w markers templates (copyCost fixed extra k)).2 ≤ budget)
  have exactCheck (k : Nat) : check k ↔ fits k := by
    simp only [check,decide_eq_true_eq,loopPeak_cuts_iff,loopLoadAt_copies,fits]
  have down {a b : Nat} (ok : fits b) (le : a ≤ b) : fits a :=
    fun t cut => Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) (ok t cut)
  let peak := loopPeak w markers templates extra
  unfold loopCopyLimit
  dsimp only
  split
  next zero =>
    have free := (loopPeak_cuts_iff w markers templates extra 0).mp (Nat.le_of_eq zero)
    have empty (t cut : Nat) := Nat.eq_zero_of_le_zero (free t cut)
    simp only [empty,Nat.mul_zero,Nat.add_zero,← loopPeak_cuts_iff]
    split <;> simp_all [CopyLimit.allows]
  next pos =>
    have cap (k : Nat) (ok : fits k) : k ≤ budget / peak.2 := by
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero pos)).mpr
      have atPeak : peak.2 = loopLoadAt w markers templates extra peak.1 :=
        (loopPeak_spec w markers templates extra).1
      rw [atPeak]
      exact Nat.le_trans (Nat.le_add_left _ _) (ok peak.1 (peak.1+1))
    have spec := Threshold.greatest_spec check fits exactCheck down (budget / peak.2)
    change (match Threshold.greatest? check (budget / peak.2) with
      | none => CopyLimit.infeasible | some k => .maximum k).allows n ↔ fits n
    cases h : Threshold.greatest? check (budget / peak.2) with
    | none =>
      rw [h] at spec
      exact ⟨by simp [CopyLimit.allows],fun ok => False.elim (spec n (cap n ok) ok)⟩
    | some k =>
      rw [h] at spec
      simp only [CopyLimit.allows,decide_eq_true_eq]
      exact ⟨down spec.1,fun ok => spec.2.2 n (cap n ok) ok⟩

/-- One layer with a local clock and an attained peak over all emission cuts. -/
structure LoopLayer where
  sample : Nat → Nat → Nat
  peakTick : Nat
  peakLoad : Nat
  attained : sample peakTick (peakTick+1) = peakLoad
  bounded : ∀ t cut, sample t cut ≤ peakLoad

/-- Cache the all-time peak once per independently timed layer. -/
def loopLayer : LoopLayer :=
  let peak := loopPeak w markers templates cost
  ⟨fun t cut => loopLoadAt w markers templates cost t cut,peak.1,peak.2,
    (loopPeak_spec w markers templates cost).1.symm,
    (loopPeak_cuts_iff w markers templates cost peak.2).mp (Nat.le_refl _)⟩

/-- Start and exclusive birth cutoff in global ticks. A cut at or before
the start suppresses all births for a particle loop. -/
structure Launch where
  start : Nat
  cut : Nat
  deriving Repr, DecidableEq

namespace LoopLayer
variable (base copy : LoopLayer)

/-- Sample after shifting both the clock and emission cutoff to local time. -/
def loadAt (launch : Launch) (t : Nat) :=
  if launch.start ≤ t then base.sample (t-launch.start) (launch.cut-launch.start) else 0

/-- Total load from one base launch and a list of independent copy launches. -/
def combined (main : Launch) (others : List Launch) (t : Nat) :=
  base.loadAt main t + (others.map fun x => copy.loadAt x t).sum

theorem combined_le (main : Launch) (others : List Launch) (t : Nat) :
    base.combined copy main others t ≤ base.peakLoad + others.length * copy.peakLoad := by
  have bound (layer : LoopLayer) (x : Launch) : layer.loadAt x t ≤ layer.peakLoad := by
    unfold loadAt
    split
    · exact layer.bounded _ _
    · exact Nat.zero_le _
  apply Nat.add_le_add (bound base main)
  induction others with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm _ copy.peakLoad]
    exact Nat.add_le_add (bound copy x) ih

/-- A common global tick where both local peaks can occur. -/
def alignmentTick := max base.peakTick copy.peakTick

/-- Start this layer so that its local peak occurs at the requested tick.
The requested tick must be at least the local peak tick. -/
def align (tick : Nat) : Launch := ⟨tick-base.peakTick,tick+1⟩

theorem loadAt_align (tick : Nat) (late : base.peakTick ≤ tick) :
    base.loadAt (base.align tick) tick = base.peakLoad := by
  simp [loadAt,align,show tick - (tick-base.peakTick) = base.peakTick by omega,
    show tick+1 - (tick-base.peakTick) = base.peakTick+1 by omega,base.attained]

/-- Aligning all peaks attains the bound even when the two loops have
different periods or their largest bursts occur only in the intro. -/
theorem combined_align (n : Nat) :
    let t := base.alignmentTick copy
    base.combined copy (base.align t) (List.replicate n (copy.align t)) t =
      base.peakLoad + n * copy.peakLoad := by
  simp [combined,alignmentTick,List.sum_replicate_nat,
    base.loadAt_align _ (Nat.le_max_left _ copy.peakTick),
    copy.loadAt_align _ (Nat.le_max_right base.peakTick _)]

/-- Exact copy capacity when all starts, including the base start, are free. -/
def copyLimit (budget : Nat) : CopyLimit :=
  if budget < base.peakLoad then .infeasible
  else if copy.peakLoad = 0 then .unlimited
  else .maximum ((budget-base.peakLoad) / copy.peakLoad)

theorem copyLimit_iff (budget n : Nat) :
    (base.copyLimit copy budget).allows n ↔
      ∀ main others t, others.length = n → base.combined copy main others t ≤ budget := by
  have exactBound : (base.copyLimit copy budget).allows n ↔
      base.peakLoad + n * copy.peakLoad ≤ budget := by
    unfold copyLimit
    split
    · simp [CopyLimit.allows]; omega
    split
    next zero => simp [CopyLimit.allows,zero]; omega
    next pos =>
      simp only [CopyLimit.allows,decide_eq_true_eq,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero pos)]
      omega
  rw [exactBound]
  constructor
  · intro ok main others t size
    apply Nat.le_trans (base.combined_le copy main others t)
    rwa [size]
  · intro safe
    rw [← base.combined_align copy n]
    exact safe _ _ _ (List.length_replicate ..)

end LoopLayer
end Gamelib.Particle
