import Gamelib.Time.WindowPeak
import Gamelib.Presentation.ParticleBounds

namespace Gamelib.Particle

variable {I E : Type} (w : Window)

private def finish (p : Nat × Emitter I) := p.1 + p.2.birthStop + p.2.lifetime - 1

private theorem faded (p : Nat × Emitter I) (t : Nat) (done : finish p ≤ t) :
    (p.2.shift p.1).live t = 0 := by
  rw [Emitter.shift_live]
  split
  · rfl
  · exact p.2.live_expired _ (by unfold finish at done; omega)

/-- Every marker contributes the same load one period later once its first copy has faded. -/
theorem Emitter.markerLive_periodic (e : Emitter I) (k t : Nat)
    (done : k + e.birthStop + e.lifetime - 1 ≤ t) :
    e.markerLive w k (t+(w.stop-w.start)) = e.markerLive w k t := by
  have zero (u : Nat) (le : t ≤ u) := faded (k,e) u (Nat.le_trans done le)
  unfold markerLive
  split
  · exact (zero _ (by omega)).trans (zero _ (by omega)).symm
  split
  · let c : Cycle := ⟨k,w.stop-w.start,Nat.sub_pos_of_lt w.ordered⟩
    exact (e.cycleLive_step c t).trans (by
      change e.cycleLive c t + (e.shift k).live (t+c.period) = _
      rw [show (e.shift k).live (t+c.period) = 0 from zero _ (by omega), Nat.add_zero])
  · rfl

-- If an intro cue can lose particles over the next period, inspect the current tick.
private def lossRange (p : Nat × Emitter I) :=
  if p.1 < w.start then
    let a := p.1 + p.2.start + p.2.lifetime - (w.stop-w.start)
    (a,finish p - a)
  else (0,0)

private def lossTicks (p : Nat × Emitter I) :=
  List.range' (lossRange w p).1 (lossRange w p).2

private theorem rising (p : Nat × Emitter I) (t : Nat) (safe : t ∉ lossTicks w p) :
    p.2.markerLive w p.1 t ≤ p.2.markerLive w p.1 (t+(w.stop-w.start)) := by
  unfold Emitter.markerLive
  split
  · rename_i introCue
    by_cases done : finish p ≤ t
    · rw [faded p t done]
      exact Nat.zero_le _
    simp only [lossTicks, lossRange, introCue, ↓reduceIte, List.mem_range'_1] at safe
    have early : t+(w.stop-w.start)+1-p.2.lifetime ≤ p.1+p.2.start := by omega
    have none : (p.2.shift p.1).birthsBefore (t+(w.stop-w.start)+1-p.2.lifetime) = 0 := by
      rw [Emitter.birthsBefore, ite_eq_right (by simp only [Emitter.shift]; omega)]
    simp only [Emitter.live, show (p.2.shift p.1).lifetime = p.2.lifetime by rfl, none,
      Nat.sub_zero]
    exact Nat.le_trans (Nat.sub_le _ _) ((p.2.shift p.1).birthsBefore_mono (by omega))
  split
  · let c : Cycle := ⟨p.1,w.stop-w.start,Nat.sub_pos_of_lt w.ordered⟩
    change p.2.cycleLive c t ≤ p.2.cycleLive c (t+c.period)
    rw [Emitter.cycleLive_step]
    exact Nat.le_add_right _ _
  · exact Nat.le_refl _

private def settled (ps : List (Nat × Emitter I)) :=
  (0 :: ps.map finish).max (by simp)

variable (markers : Timeline Nat E) (templates : E → List (Emitter I)) (cost : I → Nat)

/-- After the first copies have expired the entire load repeats, including any
delayed effects from markers near the end of the loop. -/
theorem loopLoadAt_periodic (t : Nat)
    (done : ∀ p ∈ sources markers templates, p.1 + p.2.birthStop + p.2.lifetime - 1 ≤ t) :
    loopLoadAt w markers templates cost (t+(w.stop-w.start)) =
      loopLoadAt w markers templates cost t := by
  rw [loopLoadAt_sources, loopLoadAt_sources]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p mem
  rw [Emitter.markerLive_periodic w _ _ _ (done p mem)]

private theorem load_rising (t : Nat)
    (safe : t ∉ (sources markers templates).flatMap (lossTicks w)) :
    loopLoadAt w markers templates cost t ≤
      loopLoadAt w markers templates cost (t+(w.stop-w.start)) := by
  rw [loopLoadAt_sources, loopLoadAt_sources]
  generalize sources markers templates = ps at *
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at safe
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (rising w p t safe.1)) (ih safe.2)

/-- Weighted count of particles whose lifetimes intersect [a,b), counting each
particle once. Empty and reversed intervals have no demand. -/
def loopWindowLoad (a b : Nat) :=
  if a < b then
    ((sources markers templates).map fun p =>
      cost p.2.id * (p.2.markerBirthsBefore w p.1 b -
        p.2.markerBirthsBefore w p.1 (a+1-p.2.lifetime))).sum
  else 0

theorem loopWindowLoad_single (t : Nat) :
    loopWindowLoad w markers templates cost t (t+1) = loopLoadAt w markers templates cost t := by
  simp only [loopWindowLoad, Nat.lt_succ_self, ↓reduceIte, loopLoadAt_sources,
    Emitter.markerLive_eq]

-- A repeating source reaches at least the same load at the matching phase
-- of the final period. Intro sources can lose particles before then.
private def tailStart (k a b : Nat) :=
  if k < w.start then a else max a (b-(w.stop-w.start))

private theorem tail_dominates (p : Nat × Emitter I) (a b t : Nat) (lo : a ≤ t) (hi : t < b) :
    ∃ u, tailStart w p.1 a b ≤ u ∧ u < b ∧
      p.2.markerLive w p.1 t ≤ p.2.markerLive w p.1 u := by
  by_cases introCue : p.1 < w.start
  · exact ⟨t, by simpa [tailStart, introCue], hi, Nat.le_refl _⟩
  generalize dist : b-t = n
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    have pos := w.ordered
    by_cases near : b ≤ t+(w.stop-w.start)
    · exact ⟨t, by simp only [tailStart, introCue, ↓reduceIte]; omega, hi, Nat.le_refl _⟩
    obtain ⟨u,lower,upper,le⟩ := ih (b-(t+(w.stop-w.start))) (by omega)
      (t+(w.stop-w.start)) (by omega) (by omega) rfl
    exact ⟨u,lower,upper,Nat.le_trans (rising w p t (by simp [lossTicks, lossRange, introCue])) le⟩

/-- Cap each source by its live bound and the births that can contribute to
its peak. Different sources can attain their maxima at different ticks. -/
def loopPeakBound (a b : Nat) :=
  if a < b then
    ((sources markers templates).map fun p =>
      cost p.2.id * min (p.2.markerLiveBound w p.1)
        (p.2.markerBirthsBefore w p.1 b -
          p.2.markerBirthsBefore w p.1 (tailStart w p.1 a b+1-p.2.lifetime))).sum
  else 0

theorem loopPeakBound_le_window (a b : Nat) :
    loopPeakBound w markers templates cost a b ≤ loopWindowLoad w markers templates cost a b := by
  unfold loopPeakBound loopWindowLoad
  split
  · generalize sources markers templates = ps
    induction ps with
    | nil => exact Nat.le_refl _
    | cons p ps ih =>
      refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.min_le_right _ _) ?_)) ih
      exact Nat.sub_le_sub_left (p.2.markerBirthsBefore_mono w p.1
        (show a+1-p.2.lifetime ≤ tailStart w p.1 a b+1-p.2.lifetime by
          unfold tailStart; split <;> omega)) _
  · exact Nat.le_refl _

theorem loopLoadAt_le_peakBound (a b t : Nat) (lo : a ≤ t) (hi : t < b) :
    loopLoadAt w markers templates cost t ≤ loopPeakBound w markers templates cost a b := by
  rw [loopPeakBound, ite_eq_left (by omega), loopLoadAt_sources]
  generalize sources markers templates = ps
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_min.mpr
      ⟨p.2.markerLive_le_bound w p.1 t, ?_⟩)) ih
    obtain ⟨u,left,right,le⟩ := tail_dominates w p a b t lo hi
    apply Nat.le_trans le
    rw [Emitter.markerLive_eq]
    have upper := p.2.markerBirthsBefore_mono w p.1 (show u+1 ≤ b by omega)
    have lower := p.2.markerBirthsBefore_mono w p.1
      (show tailStart w p.1 a b+1-p.2.lifetime ≤ u+1-p.2.lifetime by omega)
    omega

theorem loopWindowLoad_bound (a b t : Nat) (lo : a ≤ t) (hi : t < b) :
    loopLoadAt w markers templates cost t ≤ loopWindowLoad w markers templates cost a b :=
  Nat.le_trans (loopLoadAt_le_peakBound w markers templates cost a b t lo hi)
    (loopPeakBound_le_window w markers templates cost a b)

private def sampleWindow (span : Window) : Window where
  start := span.start
  stop := min span.stop (max span.start (settled (sources markers templates)) + (w.stop-w.start))
  ordered := by have := span.ordered; have := w.ordered; omega

private theorem repeats_after (t : Nat) (late : settled (sources markers templates) ≤ t) :
    loopLoadAt w markers templates cost (t+(w.stop-w.start)) =
      loopLoadAt w markers templates cost t := by
  apply loopLoadAt_periodic
  intro p mem
  have hit : finish p ∈ 0 :: (sources markers templates).map finish :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem mem)
  exact Nat.le_trans (List.le_max_of_mem hit) late

-- Every later tick has an earlier representative with the same load.
private theorem sample_tick (span : Window) (t : Nat) (lo : span.start ≤ t) (hi : t < span.stop) :
    ∃ u, span.start ≤ u ∧ u < (sampleWindow w markers templates span).stop ∧ u ≤ t ∧
      loopLoadAt w markers templates cost u = loopLoadAt w markers templates cost t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases within : t < (sampleWindow w markers templates span).stop
    · exact ⟨t,lo,within,Nat.le_refl _,rfl⟩
    simp only [sampleWindow] at within
    have := w.ordered
    let u := t-(w.stop-w.start)
    obtain ⟨v,left,right,le,eq⟩ := ih u (by unfold u; omega) (by unfold u; omega) (by unfold u; omega)
    have same := repeats_after w markers templates cost u (by unfold u; omega)
    rw [show u+(w.stop-w.start) = t by unfold u; omega] at same
    exact ⟨v,left,right,Nat.le_trans le (Nat.sub_le _ _),eq.trans same.symm⟩

/-- Earliest maximum in an elapsed playback window. Earlier repeats still contribute. -/
def loopPeakIn (span : Window) :=
  (sampleWindow w markers templates span).peakBy (loopLoadAt w markers templates cost)
    (loopPeakBound w markers templates cost) (loopLoadAt_le_peakBound w markers templates cost)

theorem loopPeakIn_spec (span : Window) :
    let peak := loopPeakIn w markers templates cost span
    span.start ≤ peak.1 ∧ peak.1 < span.stop ∧
      peak.2 = loopLoadAt w markers templates cost peak.1 ∧
      ∀ t, span.start ≤ t → t < span.stop →
        loopLoadAt w markers templates cost t ≤ peak.2 ∧
        (loopLoadAt w markers templates cost t = peak.2 → peak.1 ≤ t) := by
  obtain ⟨lo,hi,eq,top⟩ := (sampleWindow w markers templates span).peakBy_spec
    (loopLoadAt w markers templates cost) (loopPeakBound w markers templates cost)
    (loopLoadAt_le_peakBound w markers templates cost)
  refine ⟨lo,Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _),eq,?_⟩
  intro t left right
  obtain ⟨u,start,stop,le,same⟩ := sample_tick w markers templates cost span t left right
  rw [← same]
  have best := top u start stop
  exact ⟨best.1,fun h => Nat.le_trans (best.2 h) le⟩

private def search (score : Nat → Nat) (cap : Nat → Nat → Nat)
    (bound : ∀ a b t, a ≤ t → t < b → score t ≤ cap a b)
    (best : Nat × Nat) (ps : List (Nat × Emitter I)) :=
  ps.foldl (fun b p => Window.improvePeak score cap bound b (lossRange w p).1 (lossRange w p).2) best

private theorem search_spec (score : Nat → Nat) (cap : Nat → Nat → Nat)
    (bound : ∀ a b t, a ≤ t → t < b → score t ≤ cap a b) (best : Nat × Nat)
    (valid : best.2 = score best.1) (ps : List (Nat × Emitter I)) :
    let r := search w score cap bound best ps
    r.2 = score r.1 ∧ best.2 ≤ r.2 ∧ ∀ t ∈ ps.flatMap (lossTicks w), score t ≤ r.2 := by
  induction ps generalizing best with
  | nil => simp [search, valid]
  | cons p ps ih =>
    have h := Window.improvePeak_spec score cap bound best valid (lossRange w p).1 (lossRange w p).2
    have rest := ih _ h.1
    refine ⟨rest.1, Nat.le_trans h.2.1 rest.2.1, ?_⟩
    intro t mem
    rw [List.flatMap_cons, List.mem_append] at mem
    exact mem.elim (fun m => Nat.le_trans (h.2.2 t m) rest.2.1) (rest.2.2 t)

/-- A tick attaining the all-time peak and its load, without a cutoff.
The witness need not be the first peak. -/
def loopPeak : Nat × Nat :=
  let ps := sources markers templates
  let score := fun t => loopLoadAt w markers templates cost t
  let cap := loopPeakBound w markers templates cost
  let bound := loopLoadAt_le_peakBound w markers templates cost
  let steady := Window.improvePeak score cap bound (0,score 0) (settled ps) (w.stop-w.start)
  if ps.isEmpty then (0,0) else search w score cap bound steady ps

private theorem bounded (f : Nat → Nat) (base period limit : Nat) (pos : 0 < period)
    (steady : ∀ t ≥ base, f (t+period) = f t)
    (periodBound : ∀ t ∈ List.range' base period, f t ≤ limit)
    (early : ∀ t, f t ≤ limit ∨ f t ≤ f (t+period)) (t : Nat) : f t ≤ limit := by
  have late (u : Nat) (ge : base ≤ u) : f u ≤ limit := by
    induction u using Nat.strongRecOn with
    | ind u ih =>
      by_cases near : u < base+period
      · exact periodBound u (List.mem_range'_1.mpr ⟨ge,near⟩)
      have eq := steady (u-period) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at eq
      rw [eq]
      exact ih _ (by omega) (by omega)
  generalize dist : base-t = d
  induction d using Nat.strongRecOn generalizing t with
  | ind d ih =>
    by_cases ge : base ≤ t
    · exact late t ge
    exact (early t).elim id (fun le => Nat.le_trans le
      (ih (base-(t+period)) (by omega) (t+period) rfl))

theorem loopPeak_spec :
    let peak := loopPeak w markers templates cost
    peak.2 = loopLoadAt w markers templates cost peak.1 ∧
      ∀ t, loopLoadAt w markers templates cost t ≤ peak.2 := by
  let ps := sources markers templates
  let score := fun t => loopLoadAt w markers templates cost t
  let cap := loopPeakBound w markers templates cost
  have bound := loopLoadAt_le_peakBound w markers templates cost
  have first := Window.improvePeak_spec score cap bound (0,score 0) rfl (settled ps) (w.stop-w.start)
  have last := search_spec w score cap bound _ first.1 ps
  change (loopPeak w markers templates cost).2 = score (loopPeak w markers templates cost).1 ∧
    ∀ t, score t ≤ (loopPeak w markers templates cost).2
  unfold loopPeak
  dsimp only
  split
  · rename_i empty
    have z (u : Nat) : score u = 0 := by
      unfold score
      rw [loopLoadAt_sources, List.isEmpty_iff.mp empty]
      rfl
    simp [z]
  refine ⟨last.1, bounded score (settled ps) (w.stop-w.start) _
    (Nat.sub_pos_of_lt w.ordered) ?_ ?_ ?_⟩
  · exact repeats_after w markers templates cost
  · exact fun t mem => Nat.le_trans (first.2.2 t mem) last.2.1
  · intro t
    by_cases hit : t ∈ ps.flatMap (lossTicks w)
    · exact Or.inl (last.2.2 t hit)
    · exact Or.inr (load_rising w markers templates cost t hit)

theorem loopPeak_le_iff (limit : Nat) :
    (loopPeak w markers templates cost).2 ≤ limit ↔
      ∀ t, loopLoadAt w markers templates cost t ≤ limit := by
  have h := loopPeak_spec w markers templates cost
  exact ⟨fun ok t => Nat.le_trans (h.2 t) ok, fun ok => h.1.symm ▸ ok _⟩

/-- A shared cutoff can suppress births but can never raise the peak. -/
theorem loopPeak_cuts_iff (limit : Nat) :
    (loopPeak w markers templates cost).2 ≤ limit ↔
      ∀ t cut, loopLoadAt w markers templates cost t cut ≤ limit := by
  rw [loopPeak_le_iff]
  refine ⟨fun ok t cut => Nat.le_trans ?_ (ok t), fun ok t => ok t (t+1)⟩
  rw [loopLoadAt_eq, loopLoadAt_uncut]
  exact (loadAt_stopAt _ _ _ _).1

/-- Earliest strict budget excess in a half-open playback window. Capping
scores at limit + 1 makes every excess a tie for the maximum. -/
def firstLoopOverloadIn (span : Window) (limit : Nat) : Option Nat :=
  (sampleWindow w markers templates span).firstAbove (loopLoadAt w markers templates cost)
    (loopPeakBound w markers templates cost) (loopLoadAt_le_peakBound w markers templates cost) limit

theorem firstLoopOverloadIn_spec (span : Window) (limit : Nat) :
    match firstLoopOverloadIn w markers templates cost span limit with
    | none => ∀ t, span.start ≤ t → t < span.stop → loopLoadAt w markers templates cost t ≤ limit
    | some t => span.start ≤ t ∧ t < span.stop ∧ limit < loopLoadAt w markers templates cost t ∧
        ∀ u, span.start ≤ u → u < t → loopLoadAt w markers templates cost u ≤ limit := by
  have spec := (sampleWindow w markers templates span).firstAbove_spec
    (loopLoadAt w markers templates cost) (loopPeakBound w markers templates cost)
    (loopLoadAt_le_peakBound w markers templates cost) limit
  unfold firstLoopOverloadIn
  cases h : Window.firstAbove _ _ _ _ _ <;> rw [h] at spec
  · intro t left right
    obtain ⟨u,start,stop,_,same⟩ := sample_tick w markers templates cost span t left right
    rw [← same]
    exact spec u start stop
  · exact ⟨spec.1,Nat.lt_of_lt_of_le spec.2.1 (Nat.min_le_left _ _),spec.2.2⟩

/-- Earliest strict excess across the intro and all repeats. The unrestricted
peak supplies a finite search endpoint if the budget ever fails. -/
def firstLoopOverload (limit : Nat) : Option Nat :=
  let peak := loopPeak w markers templates cost
  if limit < peak.2 then
    firstLoopOverloadIn w markers templates cost ⟨0,peak.1+1,Nat.succ_pos _⟩ limit
  else none

theorem firstLoopOverload_spec (limit : Nat) :
    match firstLoopOverload w markers templates cost limit with
    | none => ∀ t, loopLoadAt w markers templates cost t ≤ limit
    | some t => limit < loopLoadAt w markers templates cost t ∧
        ∀ u < t, loopLoadAt w markers templates cost u ≤ limit := by
  have top := loopPeak_spec w markers templates cost
  let peak := loopPeak w markers templates cost
  let span : Window := ⟨0,peak.1+1,Nat.succ_pos _⟩
  unfold firstLoopOverload
  dsimp only
  by_cases high : limit < peak.2
  · rw [ite_eq_left high]
    have h := firstLoopOverloadIn_spec w markers templates cost span limit
    cases hit : firstLoopOverloadIn w markers templates cost span limit with
    | none =>
      rw [hit] at h
      have le := h peak.1 (Nat.zero_le _) (Nat.lt_succ_self _)
      exact False.elim (Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_eq top.1) le) high)
    | some t =>
      rw [hit] at h
      exact ⟨h.2.2.1,fun u hu => h.2.2.2 u (Nat.zero_le _) hu⟩
  · rw [ite_eq_right high]
    exact (loopPeak_le_iff w markers templates cost limit).mp (Nat.le_of_not_gt high)

/-- Stop all births at cut. The first excess, if any, precedes the cut. -/
def firstLoopOverloadUntil (cut limit : Nat) : Option Nat :=
  if h : 0 < cut then firstLoopOverloadIn w markers templates cost ⟨0,cut,h⟩ limit
  else none

theorem firstLoopOverloadUntil_spec (cut limit : Nat) :
    match firstLoopOverloadUntil w markers templates cost cut limit with
    | none => ∀ t, loopLoadAt w markers templates cost t cut ≤ limit
    | some t => t < cut ∧ limit < loopLoadAt w markers templates cost t cut ∧
        ∀ u < t, loopLoadAt w markers templates cost u cut ≤ limit := by
  unfold firstLoopOverloadUntil
  by_cases pos : 0 < cut
  · rw [dite_eq_left pos]
    let span : Window := ⟨0,cut,pos⟩
    have h := firstLoopOverloadIn_spec w markers templates cost span limit
    cases hit : firstLoopOverloadIn w markers templates cost span limit with
    | none =>
      rw [hit] at h
      intro t
      let a := min t (cut-1)
      have early : a < cut := by unfold a; omega
      by_cases before : t < cut
      · rw [loopLoadAt_before_cut _ _ _ _ before]
        exact h t (Nat.zero_le _) before
      have tail := loopLoadAt_tail w markers templates cost
        (show cut ≤ a+1 by unfold a; omega) (show a ≤ t by unfold a; omega)
      rw [loopLoadAt_before_cut _ _ _ _ early] at tail
      exact Nat.le_trans tail (h a (Nat.zero_le _) early)
    | some t =>
      rw [hit] at h
      have early : t < cut := h.2.1
      refine ⟨early, ?_, ?_⟩
      · rw [loopLoadAt_before_cut _ _ _ _ early]
        exact h.2.2.1
      · intro u hu
        rw [loopLoadAt_before_cut _ _ _ _ (Nat.lt_trans hu early)]
        exact h.2.2.2 u (Nat.zero_le _) hu
  · rw [dite_eq_right pos]
    intro t
    simp [show cut = 0 by omega, loopLoadAt_cut_sources, List.map_const', List.sum_replicate_nat]

end Gamelib.Particle
