import Gamelib.Presentation.ParticlePlayback
import Gamelib.Presentation.ParticlePeak
import Gamelib.Presentation.ParticleReport.CopyLimit
import Gamelib.Presentation.ParticleReport.Contributions
import Gamelib.Presentation.ParticleReport.Layers

namespace Gamelib.Particle

variable {E I : Type}

variable (w : Window) (markers : Timeline Nat E) (templates : E → List (Emitter I))
  (cost : I → Nat)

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
  CopyLimit.ofLoads reserved (launchPeakIn w markers templates cost starts span).load budget

private theorem copies_le (layer : LoopLayer) (starts : Window) (t v : Nat)
    (bound : ∀ x : Launch, starts.active x.start → layer.loadAt x t ≤ v)
    (xs : List Launch) (valid : ∀ x ∈ xs, starts.active x.start) :
    (xs.map fun x => layer.loadAt x t).sum ≤ xs.length * v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (xs.length * _)]
    exact Nat.add_le_add (bound x (valid x (by simp)))
      (ih fun y mem => valid y (List.mem_cons_of_mem _ mem))

theorem launchCopyLimitIn_iff (starts span : Window) (reserved budget n : Nat) :
    (launchCopyLimitIn w markers templates cost starts span reserved budget).allows n ↔
      ∀ (xs : List Launch) t, xs.length = n → (∀ x ∈ xs, starts.active x.start) →
        span.active t → reserved +
          (xs.map fun x => (loopLayer w markers templates cost).loadAt x t).sum ≤ budget := by
  rw [launchCopyLimitIn,CopyLimit.ofLoads_iff]
  let r := launchPeakIn w markers templates cost starts span
  obtain ⟨time,start,attained,bound⟩ := launchPeakIn_spec w markers templates cost starts span
  constructor
  · intro ok xs t size valid active
    apply Nat.le_trans _ ok
    apply Nat.add_le_add_left
    rw [← size]
    exact copies_le _ starts t _ (fun x sx => (bound t x active sx).1) xs valid
  · intro safe
    have h := safe (List.replicate n r.launch) r.tick (by simp)
      (fun x mem => (List.mem_replicate.mp mem).2.symm ▸ start) time
    simpa [r,List.sum_replicate_nat,attained] using h

/-- One launch repeated by every copy reproduces the reported total.
The total includes the constant reservation. -/
structure LaunchOverload where
  tick : Nat
  launch : Launch
  total : Nat
  deriving Repr, DecidableEq

private def firstRisk (starts span : Window) (reserved budget n : Nat) : Option Nat :=
  if budget < reserved then some span.start
  else if n = 0 then none
  else if h : starts.start < span.stop then
    (firstLoopOverloadIn w markers templates cost (ages starts span h)
      ((budget-reserved)/n)).map fun age => max span.start (starts.start+age)
  else none

private theorem firstRisk_spec (starts span : Window) (reserved budget n : Nat) :
    let risky := fun t => ∃ x : Launch, starts.active x.start ∧
      budget < reserved + n * (loopLayer w markers templates cost).loadAt x t
    match firstRisk w markers templates cost starts span reserved budget n with
    | none => ∀ t, span.active t → ¬risky t
    | some t => span.active t ∧ risky t ∧ ∀ u, span.active u → risky u → t ≤ u := by
  have hs := starts.ordered
  have ht := span.ordered
  unfold firstRisk
  dsimp only
  by_cases high : budget < reserved
  · simp only [high,↓reduceIte]
    refine ⟨by simp [Window.active,ht],⟨⟨starts.start,0⟩,by simp [Window.active,hs],?_⟩,?_⟩
    · exact Nat.lt_of_lt_of_le high (Nat.le_add_right _ _)
    · simp [Window.active]; grind
  · have ok := high
    by_cases zero : n = 0
    · simp [zero,ok]
    · have pos := zero
      simp only [ok,pos,↓reduceIte]
      have enough (v : Nat) :
          budget < reserved + n*v ↔ (budget-reserved)/n < v := by
        rw [← Nat.not_le,← Nat.not_le (a := v),Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero pos),
          Nat.mul_comm v n]
        omega
      have localRisk (t : Nat) (x : Launch) (st : span.active t) (sx : starts.active x.start)
          (hit : budget < reserved + n * (loopLayer w markers templates cost).loadAt x t) :
          x.start ≤ t ∧ span.start+1-starts.stop ≤ t-x.start ∧ t-x.start < span.stop-starts.start ∧
            (budget-reserved)/n < loopLoadAt w markers templates cost (t-x.start) := by
        have live : x.start ≤ t := by
          apply Nat.le_of_not_lt
          intro before
          have bad := Nat.not_le_of_lt before
          simp [LoopLayer.loadAt,bad,ok] at hit
        simp [Window.active] at st sx
        exact ⟨live,by omega,by omega,Nat.lt_of_lt_of_le ((enough _).mp hit)
          (launched_le w markers templates cost x t live)⟩
      by_cases h : starts.start < span.stop
      · simp only [h,↓reduceDIte]
        have spec := firstLoopOverloadIn_spec w markers templates cost (ages starts span h)
          ((budget-reserved)/n)
        cases found : firstLoopOverloadIn w markers templates cost (ages starts span h)
            ((budget-reserved)/n) with
        | none =>
          rw [found] at spec
          rintro t st ⟨x,sx,hit⟩
          obtain ⟨_,lo,hi,bad⟩ := localRisk t x st sx hit
          exact Nat.not_le_of_lt bad (spec _ lo hi)
        | some age =>
          rw [found] at spec
          obtain ⟨lo,hi,high,early⟩ := spec
          simp only [ages] at lo hi early
          let t := max span.start (starts.start+age)
          have late : age ≤ t := by unfold t; omega
          have start : starts.active (t-age) := by simp [Window.active,t]; omega
          refine ⟨by simp [Window.active]; omega,⟨⟨t-age,t+1⟩,start,?_⟩,?_⟩
          · rw [enough]
            change _ < (loopLayer w markers templates cost).loadAt ⟨t-age,t+1⟩ t
            simp only [LoopLayer.loadAt,loopLayer,ite_eq_left (Nat.sub_le _ _),
              show t-(t-age) = age by omega,show t+1-(t-age) = age+1 by omega]
            exact high
          · rintro u st ⟨x,sx,hit⟩
            obtain ⟨live,left,_,bad⟩ := localRisk u x st sx hit
            have minAge : age ≤ u-x.start :=
              Nat.le_of_not_lt fun lt => Nat.not_le_of_lt bad (early _ left lt)
            simp [Window.active] at st sx
            change max span.start (starts.start+age) ≤ u
            omega
      · simp only [h,↓reduceDIte]
        rintro t st ⟨x,sx,hit⟩
        have := (localRisk t x st sx hit).2.2.1
        omega

/-- Find the earliest possible excess. At that tick report the largest
attainable total, using the same launch for all n copies. -/
def firstLaunchOverloadIn (starts span : Window) (reserved budget n : Nat) :=
  (firstRisk w markers templates cost starts span reserved budget n).map fun t =>
    let peak := launchPeakIn w markers templates cost starts ⟨t,t+1,Nat.lt_succ_self _⟩
    LaunchOverload.mk t peak.launch (reserved + n * peak.load)

/-- Every schedule is safe before the reported tick. At that tick, the
reported total bounds all schedules and repeating the witness attains it. -/
theorem firstLaunchOverloadIn_spec (starts span : Window) (reserved budget n : Nat) :
    let layer := loopLayer w markers templates cost
    let bounded := fun t cap => ∀ xs : List Launch, xs.length = n →
      (∀ x ∈ xs, starts.active x.start) →
      reserved + (xs.map fun x => layer.loadAt x t).sum ≤ cap
    match firstLaunchOverloadIn w markers templates cost starts span reserved budget n with
    | none => ∀ t, span.active t → bounded t budget
    | some r => span.active r.tick ∧ starts.active r.launch.start ∧
        budget < r.total ∧ r.total = reserved + n * layer.loadAt r.launch r.tick ∧
        bounded r.tick r.total ∧ ∀ t, span.active t → t < r.tick → bounded t budget := by
  let layer := loopLayer w markers templates cost
  have safe (t : Nat) (ok : ∀ x : Launch, starts.active x.start →
      reserved + n * layer.loadAt x t ≤ budget)
      (xs : List Launch) (size : xs.length = n) (valid : ∀ x ∈ xs, starts.active x.start) :
      reserved + (xs.map fun x => layer.loadAt x t).sum ≤ budget := by
    have enough := ok ⟨starts.start,0⟩ (by simp [Window.active,starts.ordered])
    by_cases zero : n = 0
    · simp [zero] at size enough
      simp [size,enough]
    have bound (x : Launch) (valid : starts.active x.start) :
        layer.loadAt x t ≤ (budget-reserved)/n := by
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero),Nat.mul_comm]
      have := ok x valid
      omega
    have le := copies_le layer starts t _ bound xs valid
    rw [size,Nat.mul_comm] at le
    have := Nat.le_trans le (Nat.div_mul_le_self (budget-reserved) n)
    omega
  have spec := firstRisk_spec w markers templates cost starts span reserved budget n
  unfold firstLaunchOverloadIn
  cases h : firstRisk w markers templates cost starts span reserved budget n with
  | none =>
    rw [h] at spec
    dsimp only [Option.map]
    intro t st
    exact safe t fun x sx => Nat.le_of_not_lt fun hit => spec t st ⟨x,sx,hit⟩
  | some t =>
    rw [h] at spec
    obtain ⟨st,⟨x,sx,hit⟩,early⟩ := spec
    let one : Window := ⟨t,t+1,Nat.lt_succ_self _⟩
    have peakSpec := launchPeakIn_spec w markers templates cost starts one
    generalize peakEq : launchPeakIn w markers templates cost starts one = r at peakSpec
    obtain ⟨atTime,start,eq,best⟩ := peakSpec
    have time : r.tick = t := by simp [Window.active,one] at atTime; omega
    rw [time] at eq
    have bound (y : Launch) (sy : starts.active y.start) :=
      (best t y (by simp [Window.active,one]) sy).1
    dsimp only [Option.map]
    unfold one at peakEq
    rw [peakEq]
    refine ⟨st,start,Nat.lt_of_lt_of_le hit (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (bound x sx)) _),by rw [eq],?_,?_⟩
    · intro xs size valid
      have le := copies_le layer starts t _ bound xs valid
      rw [size] at le
      exact Nat.add_le_add_left le _
    · intro u su lt
      exact safe u fun y sy => Nat.le_of_not_lt fun bad =>
        Nat.not_le_of_lt lt (early u su ⟨y,sy,bad⟩)

theorem firstLaunchOverloadIn_total (starts span : Window) (reserved budget n : Nat)
    {r : LaunchOverload}
    (hit : firstLaunchOverloadIn w markers templates cost starts span reserved budget n = some r) :
    r.total = reserved +
      ((launchContributions w markers templates cost r.launch r.tick n).map Contribution.load).sum := by
  have spec := firstLaunchOverloadIn_spec w markers templates cost starts span reserved budget n
  rw [hit] at spec
  rw [launchContributions_sum]
  exact spec.2.2.2.1

end Gamelib.Particle
