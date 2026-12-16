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

private def capacity (baseLoad unitLoad budget : Nat) : CopyLimit :=
  if budget < baseLoad then .infeasible
  else if unitLoad = 0 then .unlimited
  else .maximum ((budget-baseLoad) / unitLoad)

private theorem capacity_iff (baseLoad unitLoad budget n : Nat) :
  (capacity baseLoad unitLoad budget).allows n ↔
    baseLoad + n * unitLoad ≤ budget := by
  unfold capacity
  split
  · simp [CopyLimit.allows]; omega
  split
  next zero => simp [CopyLimit.allows,zero]; omega
  next pos =>
    simp only [CopyLimit.allows,decide_eq_true_eq,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero pos)]
    omega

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
  capacity base.peakLoad copy.peakLoad budget

theorem copyLimit_iff (budget n : Nat) :
    (base.copyLimit copy budget).allows n ↔
      ∀ main others t, others.length = n → base.combined copy main others t ≤ budget := by
  rw [copyLimit,capacity_iff]
  constructor
  · intro ok main others t size
    apply Nat.le_trans (base.combined_le copy main others t)
    rwa [size]
  · intro safe
    rw [← base.combined_align copy n]
    exact safe _ _ _ (List.length_replicate ..)

end LoopLayer

/-- A global observation and an admissible launch attaining the reported load. -/
structure LaunchPeak where
  tick : Nat
  launch : Launch
  load : Nat
  deriving Repr, DecidableEq

private def ages (starts span : Window) (h : starts.start < span.stop) : Window :=
  ⟨span.start + 1 - starts.stop, span.stop - starts.start,
    by have := starts.ordered; have := span.ordered; omega⟩

private def idlePeak (starts span : Window) : LaunchPeak :=
  ⟨span.start,⟨starts.stop-1,span.start+1⟩,0⟩

/-- Maximize over a half-open window of starts and a half-open window of
observation ticks. Break ties by earliest observation, then latest start.
The witness allows births through the observation tick. -/
def launchPeakIn (starts span : Window) : LaunchPeak :=
  if h : starts.start < span.stop then
    let peak := loopPeakIn w markers templates cost (ages starts span h)
    if peak.2 = 0 then idlePeak starts span
    else
      let t := max span.start (starts.start + peak.1)
      ⟨t,⟨t-peak.1,t+1⟩,peak.2⟩
  else idlePeak starts span

private theorem launched_le (x : Launch) (t : Nat) (live : x.start ≤ t) :
    (loopLayer w markers templates cost).loadAt x t ≤
      loopLoadAt w markers templates cost (t-x.start) := by
  simp only [LoopLayer.loadAt,ite_eq_left live,loopLayer]
  rw [loopLoadAt_eq,loopLoadAt_uncut]
  exact (loadAt_stopAt _ _ _ _).1

/-- The peak is attained and bounds every allowed launch, including those
cut short. The witness uses the latest start among ties at the first peak. -/
theorem launchPeakIn_spec (starts span : Window) :
    let r := launchPeakIn w markers templates cost starts span
    let layer := loopLayer w markers templates cost
    span.active r.tick ∧ starts.active r.launch.start ∧
      layer.loadAt r.launch r.tick = r.load ∧
      ∀ t x, span.active t → starts.active x.start →
        layer.loadAt x t ≤ r.load ∧
        (layer.loadAt x t = r.load → r.tick ≤ t ∧ (r.tick = t → x.start ≤ r.launch.start)) := by
  have hs := starts.ordered
  have ht := span.ordered
  let layer := loopLayer w markers templates cost
  have idle (zero : ∀ t (x : Launch), span.active t → starts.active x.start →
      layer.loadAt x t = 0) :
      let r := idlePeak starts span
      span.active r.tick ∧ starts.active r.launch.start ∧
        layer.loadAt r.launch r.tick = r.load ∧
        ∀ t (x : Launch), span.active t → starts.active x.start →
          layer.loadAt x t ≤ r.load ∧
          (layer.loadAt x t = r.load → r.tick ≤ t ∧ (r.tick = t → x.start ≤ r.launch.start)) := by
    have a : span.active span.start := by simp [Window.active,ht]
    have b : starts.active (starts.stop-1) := by simp [Window.active]; omega
    refine ⟨a,b,zero _ _ a b,fun t x st sx => ?_⟩
    rw [zero _ _ st sx]
    simp [idlePeak,Window.active] at st sx ⊢
    omega
  unfold launchPeakIn
  split
  next h =>
    have spec := loopPeakIn_spec w markers templates cost (ages starts span h)
    generalize loopPeakIn w markers templates cost (ages starts span h) = peak at *
    obtain ⟨lo,hi,eq,best⟩ := spec
    simp only [ages] at lo hi best
    have bound (t : Nat) (x : Launch) (st : span.active t) (sx : starts.active x.start)
        (live : x.start ≤ t) :
        layer.loadAt x t ≤ peak.2 ∧ (layer.loadAt x t = peak.2 → peak.1 ≤ t-x.start) := by
      simp [Window.active] at st sx
      have cut := launched_le w markers templates cost x t live
      change layer.loadAt x t ≤ _ at cut
      obtain ⟨le,tie⟩ := best (t-x.start) (by omega) (by omega)
      exact ⟨Nat.le_trans cut le,fun _ => tie (by omega)⟩
    dsimp only
    split
    next zero =>
      apply idle
      intro t x st sx
      by_cases live : x.start ≤ t
      · have := (bound t x st sx live).1
        omega
      · simp [LoopLayer.loadAt,live]
    next pos =>
      let u := max span.start (starts.start + peak.1)
      have time : span.active u := by simp [Window.active,u]; omega
      have start : starts.active (u-peak.1) := by simp [Window.active,u]; omega
      refine ⟨time,start,?_,fun t x st sx => ?_⟩
      · have late : peak.1 ≤ u := by unfold u; omega
        change layer.loadAt ⟨u-peak.1,u+1⟩ u = peak.2
        simp only [layer,LoopLayer.loadAt,loopLayer,ite_eq_left (Nat.sub_le _ _),
          show u-(u-peak.1) = peak.1 by omega,show u+1-(u-peak.1) = peak.1+1 by omega]
        exact eq.symm
      · by_cases live : x.start ≤ t
        · obtain ⟨le,tie⟩ := bound t x st sx live
          refine ⟨le,fun same => ?_⟩
          have := tie same
          simp [Window.active] at st sx
          dsimp only
          omega
        · simp [LoopLayer.loadAt,live,Ne.symm pos]
  next h =>
    apply idle
    intro t x st sx
    simp [Window.active] at st sx
    simp [LoopLayer.loadAt,show ¬ x.start ≤ t by omega]

/-- Reserve a constant load and allow each copy its own start within the
same window. All copies may start together. Only ticks in span count. -/
def launchCopyLimitIn (starts span : Window) (reserved budget : Nat) : CopyLimit :=
  capacity reserved (launchPeakIn w markers templates cost starts span).load budget

theorem launchCopyLimitIn_iff (starts span : Window) (reserved budget n : Nat) :
    (launchCopyLimitIn w markers templates cost starts span reserved budget).allows n ↔
      ∀ (xs : List Launch) t, xs.length = n → (∀ x ∈ xs, starts.active x.start) →
        span.active t → reserved +
          (xs.map fun x => (loopLayer w markers templates cost).loadAt x t).sum ≤ budget := by
  rw [launchCopyLimitIn,capacity_iff]
  let r := launchPeakIn w markers templates cost starts span
  obtain ⟨time,start,attained,bound⟩ := launchPeakIn_spec w markers templates cost starts span
  constructor
  · intro ok xs t size valid active
    apply Nat.le_trans _ ok
    apply Nat.add_le_add_left
    rw [← size]
    clear size
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm (xs.length * _)]
      exact Nat.add_le_add (bound t x active (valid x (by simp))).1
        (ih fun y mem => valid y (List.mem_cons_of_mem _ mem))
  · intro safe
    have h := safe (List.replicate n r.launch) r.tick (by simp)
      (fun x mem => (List.mem_replicate.mp mem).2.symm ▸ start) time
    simpa [r,List.sum_replicate_nat,attained] using h

end Gamelib.Particle
