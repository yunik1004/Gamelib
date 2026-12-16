import Gamelib.Core.Slider
import Gamelib.Core.Threshold
import Gamelib.Time.Fade

namespace Gamelib

namespace Fade

private theorem progress_step (d n : Nat) :
    progress d n + progress d (n+2) ≤ progress d (n+1) + progress d (n+1) := by
  by_cases full : d ≤ n+1
  · have := (progress_bounds d n).2
    have mid : progress d (n+1) = 1 := by simp [progress,full]
    have last : progress d (n+2) = 1 := by simp [progress,show d ≤ n+2 by omega]
    grind
  have last : progress d (n+2) = ((n+2 : Nat) : Rat) / d := by
    unfold progress
    split
    · rw [show n+2 = d by omega,Rat.div_def,Rat.mul_inv_cancel]
      exact Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
    · rfl
  rw [last,progress,ite_eq_right (by omega),progress,ite_eq_right full]
  simp only [Rat.div_def,Rat.natCast_add,Rat.add_mul]
  grind

private theorem falling (stop d t : Nat) (len : d ≤ stop) (on : t < stop) :
    (if d = 0 then (1 : Rat) else 1 - progress d (t - (stop-d))) =
      progress d (stop-t) := by
  by_cases zero : d = 0
  · simp [zero,progress]
  rw [ite_eq_right zero]
  by_cases early : t ≤ stop-d
  · simp [progress,show t-(stop-d) = 0 by omega,show d ≤ stop-t by omega,
      show ¬d ≤ 0 by omega,Rat.div_def,Rat.zero_mul,show (1 : Rat) - 0 = 1 by decide +kernel]
  rw [progress,ite_eq_right (by omega),progress,ite_eq_right (by omega)]
  have sum : (((t-(stop-d) : Nat) : Rat) + ((stop-t : Nat) : Rat)) = (d : Rat) := by
    rw [← Rat.natCast_add,show t-(stop-d)+(stop-t) = d by omega]
  have eq := congrArg (fun x : Rat => x * (d : Rat)⁻¹) sum
  have nz : (d : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
  simp only [Rat.add_mul,Rat.mul_inv_cancel _ nz] at eq
  simp only [Rat.div_def]
  grind

theorem ramps (f : Fade) (w : Window) (t : Nat) (a : w.start ≤ t) (b : t < w.stop) :
    f.gain w t = min (progress (min f.rise (w.stop-w.start)) (t-w.start))
      (progress (min f.fall (w.stop-w.start)) (w.stop-t)) := by
  rw [gain,ite_eq_left (by simp [Window.active,a,b])]
  exact congrArg (min _) (falling _ _ _ (by omega) b)

/-- On three consecutive active ticks, the second gain increment cannot exceed the first. -/
theorem gain_concave (f : Fade) (w : Window) (t : Nat) (a : w.start ≤ t) (b : t+2 < w.stop) :
    f.gain w t + f.gain w (t+2) ≤ f.gain w (t+1) + f.gain w (t+1) := by
  rw [ramps f w t a (by omega),ramps f w (t+2) (by omega) b,
    ramps f w (t+1) (by omega) (by omega)]
  have up := progress_step (min f.rise (w.stop-w.start)) (t-w.start)
  have down := progress_step (min f.fall (w.stop-w.start)) (w.stop-(t+2))
  rw [show t-w.start+2 = t+2-w.start by omega,show t-w.start+1 = t+1-w.start by omega] at up
  rw [show w.stop-(t+2)+2 = w.stop-t by omega,
    show w.stop-(t+2)+1 = w.stop-(t+1) by omega] at down
  simp only [Rat.min_def]
  grind

end Fade

namespace GainMix

private def peakOf (f : Nat → Rat) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if f mid < f (mid+1) then peakOf f (mid+1) hi else peakOf f lo mid
  else lo
termination_by hi-lo
decreasing_by all_goals omega

private def Best (f : Nat → Rat) (lo hi p : Nat) :=
  lo ≤ p ∧ p ≤ hi ∧ ∀ t, lo ≤ t → t ≤ hi → f t ≤ f p ∧ (f t = f p → p ≤ t)

private theorem peakOf_spec (f : Nat → Rat) (lo hi : Nat) (bounds : lo ≤ hi)
    (curve : ∀ t, lo ≤ t → t+2 ≤ hi → f t + f (t+2) ≤ f (t+1) + f (t+1)) :
    Best f lo hi (peakOf f lo hi) := by
  rw [peakOf]
  split
  · let mid := (lo+hi)/2
    have left : lo ≤ mid := by unfold mid; omega
    have right : mid < hi := by unfold mid; omega
    dsimp only
    split
    · rename_i up
      let rec rising (t : Nat) (a : lo ≤ t) (b : t ≤ mid) : f t < f (t+1) := by
        by_cases eq : t = mid
        · exact eq ▸ up
        have step := rising (t+1) (by omega) (by omega)
        have := curve t a (by omega)
        grind
      termination_by hi-t
      decreasing_by omega
      let rec strict (t : Nat) (a : lo ≤ t) (b : t ≤ mid) : f t < f (mid+1) := by
        have step := rising t a b
        by_cases eq : t = mid
        · subst t; exact up
        exact Std.lt_trans step (strict (t+1) (by omega) (by omega))
      termination_by hi-t
      decreasing_by omega
      obtain ⟨low,high,best⟩ := peakOf_spec f (mid+1) hi right
        (fun t a b => curve t (by omega) b)
      refine ⟨Nat.le_trans (by omega) low,high,?_⟩
      intro t a b
      by_cases early : t ≤ mid
      · have := strict t a early
        have bound := (best (mid+1) (Nat.le_refl _) right).1
        change f t ≤ f (peakOf f (mid+1) hi) ∧ _
        grind
      exact best t (by omega) b
    · rename_i down
      let rec falling (t : Nat) (a : mid ≤ t) (b : t < hi) : f (t+1) ≤ f t := by
        by_cases eq : t = mid
        · exact eq ▸ Rat.not_lt.mp down
        have step := falling (t-1) (by omega) (by omega)
        have c := curve (t-1) (by omega) (by omega)
        rw [show t-1+1 = t by omega] at step c
        rw [show t-1+2 = t+1 by omega] at c
        grind
      termination_by t
      decreasing_by omega
      let rec weak (t : Nat) (a : mid ≤ t) (b : t ≤ hi) : f t ≤ f mid := by
        by_cases eq : t = mid
        · exact eq ▸ Rat.le_refl
        have step := falling (t-1) (by omega) (by omega)
        rw [show t-1+1 = t by omega] at step
        exact Rat.le_trans step (weak (t-1) (by omega) (by omega))
      termination_by t
      decreasing_by omega
      obtain ⟨low,high,best⟩ := peakOf_spec f lo mid left
        (fun t a b => curve t a (by omega))
      refine ⟨low,Nat.le_trans high (by omega),?_⟩
      intro t a b
      by_cases early : t ≤ mid
      · exact best t a early
      exact ⟨Rat.le_trans (weak t (by omega) b) (best mid left (Nat.le_refl _)).1,
        fun _ => Nat.le_trans high (by omega)⟩
  · exact ⟨Nat.le_refl _,bounds,fun t a b => by grind⟩
termination_by hi-lo
decreasing_by all_goals omega

private def search (f : Nat → Rat) (lo hi : Nat) : List Nat → Nat
  | [] => peakOf f lo hi
  | t :: ts =>
    if lo < t ∧ t ≤ hi then
      let l := search f lo (t-1) ts
      let r := search f t hi ts
      if f l < f r then r else l
    else search f lo hi ts

private theorem search_spec (f : Nat → Rat) (lo hi : Nat) (cuts : List Nat) (bound : lo ≤ hi)
    (curve : ∀ t, lo ≤ t → t+2 ≤ hi → t+1 ∉ cuts → t+2 ∉ cuts →
      f t + f (t+2) ≤ f (t+1) + f (t+1)) :
    Best f lo hi (search f lo hi cuts) := by
  induction cuts generalizing lo hi with
  | nil => exact peakOf_spec f lo hi bound (fun t a b => curve t a b (by simp) (by simp))
  | cons x xs ih =>
    rw [search]
    split
    · rename_i inside
      obtain ⟨l1,l2,left⟩ := ih lo (x-1) (by omega) (fun t a b c d =>
        curve t a (by omega) (by simp [c]; omega) (by simp [d]; omega))
      obtain ⟨r1,r2,right⟩ := ih x hi inside.2 (fun t a b c d =>
        curve t (by omega) b (by simp [c]; omega) (by simp [d]; omega))
      dsimp only
      split
      · refine ⟨by omega,r2,?_⟩
        intro t a b
        by_cases early : t < x
        · have := (left t a (by omega)).1
          grind
        exact right t (by omega) b
      · refine ⟨l1,by omega,?_⟩
        intro t a b
        by_cases early : t < x
        · exact left t a (by omega)
        have := (right t (by omega) b).1
        grind
    · apply ih lo hi bound
      intro t a b c d
      exact curve t a b (by simp [c]; omega) (by simp [d]; omega)

open VoicePool
variable {T : Type} (ds : List (Voice T × Nat)) (fade : Voice T → Fade) (volume : Voice T → Rat)

private def stop (p : Voice T × Nat) := min p.1.slot.stop (p.1.slot.start + p.2)

private def sample (p : Voice T × Nat) (t : Nat) :=
  if p.1.slot.start ≤ t ∧ t < stop p then
    (fade p.1).scaledGain p.1.slot (volume p.1) t
  else 0

/-- Sum of nonnegative linear gains, with each voice cut at its actual end. -/
def total (tick : Nat) := (ds.map fun p => sample fade volume p tick).sum

theorem total_cons (p : Voice T × Nat) (t : Nat) :
    total (p :: ds) fade volume t =
      (if p.1.slot.start ≤ t ∧ t < min p.1.slot.stop (p.1.slot.start+p.2) then
        (fade p.1).scaledGain p.1.slot (volume p.1) t else 0) + total ds fade volume t := by
  simp only [total,List.map_cons,List.sum_cons]
  congr 1

private def edges := ds.flatMap fun p => [p.1.slot.start,stop p]

private theorem curve (t : Nat) (a : t+1 ∉ edges ds) (b : t+2 ∉ edges ds) :
    total ds fade volume t + total ds fade volume (t+2) ≤
      total ds fade volume (t+1) + total ds fade volume (t+1) := by
  induction ds with
  | nil => simp [total]
  | cons p ps ih =>
    simp only [edges,List.flatMap_cons,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false,not_or] at a b
    have tail := ih a.2 b.2
    have head : sample fade volume p t + sample fade volume p (t+2) ≤
        sample fade volume p (t+1) + sample fade volume p (t+1) := by
      unfold sample
      by_cases on : p.1.slot.start ≤ t ∧ t < stop p
      · rw [ite_eq_left on,ite_eq_left (by omega),ite_eq_left (by omega)]
        unfold Fade.scaledGain
        split
        · rename_i pos
          rw [← Rat.add_mul,← Rat.add_mul]
          apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt pos)
          apply Fade.gain_concave _ _ _ on.1
          have := Nat.min_le_left p.1.slot.stop (p.1.slot.start + p.2)
          change stop p ≤ _ at this
          omega
        · exact Rat.le_refl
      · rw [ite_eq_right on,ite_eq_right (by omega),ite_eq_right (by omega)]
        exact Rat.le_refl
    simp only [total,List.map_cons,List.sum_cons] at tail ⊢
    grind

/-- Earliest peak in a nonempty query window, including between starts. -/
def peakTick (w : Window) := search (total ds fade volume) w.start (w.stop-1) (edges ds)

theorem peakTick_spec (w : Window) :
    let peak := peakTick ds fade volume w
    w.active peak ∧ ∀ t, w.active t →
      total ds fade volume t ≤ total ds fade volume peak ∧
      (total ds fade volume t = total ds fade volume peak → peak ≤ t) := by
  have := w.ordered
  obtain ⟨lo,hi,best⟩ := search_spec (total ds fade volume) w.start (w.stop-1) (edges ds)
    (by omega) (fun t _ _ => curve ds fade volume t)
  refine ⟨?_,?_⟩
  · simp [Window.active,peakTick]
    exact ⟨decide_eq_true lo,decide_eq_true (by omega)⟩
  · intro t on
    simp [Window.active] at on
    exact best t on.1 (by omega)

def peak (w : Window) := total ds fade volume (peakTick ds fade volume w)

theorem peak_le_iff (w : Window) (limit : Rat) :
    peak ds fade volume w ≤ limit ↔ ∀ t, w.active t → total ds fade volume t ≤ limit := by
  obtain ⟨on,best⟩ := peakTick_spec ds fade volume w
  exact ⟨fun h t active => Rat.le_trans (best t active).1 h,fun h => h _ on⟩

open scoped Classical in
theorem total_trace {I : Type} [DecidableEq I] (bus : I) (bookings : List (Booking I T))
    {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
    (tick : Nat) :
    total (traceDurations bus bookings trace) fade volume tick =
      ((requests bus bookings).map fun v => if v ∈ snapshot trace tick then
        (fade v).scaledGain v.slot (volume v) tick else 0).sum := by
  rw [← traceDurations_order bus bookings trace,List.map_map]
  unfold total
  congr 1
  apply List.map_congr_left
  rintro ⟨v,n⟩ m
  have bound := (traceDuration_spec bus bookings trace (fun f h u lost =>
    path.source (by simp) f h u (List.mem_append_right _ lost)) m).2.1
  have := v.slot.ordered
  simp only [Function.comp_apply,sample,stop,path.duration_iff bus bookings m]
  by_cases active : v.slot.start ≤ tick ∧ tick < v.slot.start + n
  · exact (ite_eq_left (by omega)).trans (ite_eq_left active).symm
  · exact (ite_eq_right (by omega)).trans (ite_eq_right active).symm

theorem total_nonneg (t : Nat) : 0 ≤ total ds fade volume t := by
  induction ds with
  | nil => simp [total]
  | cons p ps ih =>
    have nonneg : 0 ≤ sample fade volume p t := by
      unfold sample Fade.scaledGain
      split
      · split
        · rename_i pos
          exact Rat.mul_nonneg ((fade p.1).gain_bounds _ _).1 (Rat.le_of_lt pos)
        · exact Rat.le_refl
      · exact Rat.le_refl
    change 0 ≤ sample fade volume p t + total ps fade volume t
    grind

/-- Apply the same nonnegative multiplier to every occurrence, including muted voices. -/
theorem total_scale (t : Nat) {k : Rat} (lo : 0 ≤ k) :
    total ds fade (fun v => volume v * k) t = total ds fade volume t * k := by
  induction ds with
  | nil => simp [total,Rat.zero_mul]
  | cons p ps ih =>
    have scaled : sample fade (fun v => volume v * k) p t = sample fade volume p t * k := by
      unfold sample Fade.scaledGain
      split
      · by_cases pos : 0 < volume p.1
        · rcases Std.le_iff_lt_or_eq.mp lo with hk | hk
          · simp [Rat.mul_pos pos hk,pos,Rat.mul_assoc]
          · subst k; simp [Rat.mul_zero]
        · have neg := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.mp pos) lo
          rw [Rat.zero_mul] at neg
          simp [Rat.not_lt.mpr neg,pos,Rat.zero_mul]
      · exact (Rat.zero_mul _).symm
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [scaled,ih,Rat.add_mul]

/-- Largest master multiplier in [0,1] that fits the linear gain budget.
A negative budget is infeasible even for silence. -/
def fit (w : Window) (limit : Rat) : Option Rat :=
  if limit < 0 then none else
    let p := peak ds fade volume w
    some (if p ≤ limit then 1 else limit / p)

theorem fit_spec (w : Window) (limit : Rat) :
    let safe := fun k : Rat => ∀ t, w.active t →
      total ds fade (fun v => volume v * k) t ≤ limit
    match fit ds fade volume w limit with
    | none => ∀ k, ¬ safe k
    | some k => 0 ≤ k ∧ k ≤ 1 ∧ safe k ∧
        ∀ x, k < x → x ≤ 1 →
          limit < total ds fade (fun v => volume v * x) (peakTick ds fade volume w) := by
  unfold fit
  dsimp only
  by_cases neg : limit < 0
  · rw [ite_eq_left neg]
    intro k h
    have low := total_nonneg ds fade (fun v => volume v * k) w.start
    have high := h w.start (by simp [Window.active,w.ordered])
    grind
  rw [ite_eq_right neg]
  let p := peak ds fade volume w
  by_cases enough : p ≤ limit
  · rw [ite_eq_left enough]
    refine ⟨by decide,Rat.le_refl,?_,by grind⟩
    simpa only [Rat.mul_one] using (peak_le_iff ds fade volume w limit).mp enough
  rw [ite_eq_right enough]
  have pos : 0 < p := by grind
  have lo : 0 ≤ limit / p := by
    rw [← Rat.not_lt,Rat.div_lt_iff pos,Rat.zero_mul]
    exact neg
  have hi : limit / p < 1 := by
    rw [Rat.div_lt_iff pos,Rat.one_mul]
    exact Rat.not_le.mp enough
  refine ⟨lo,Rat.le_of_lt hi,?_,?_⟩
  · intro t h
    rw [total_scale _ _ _ _ lo]
    have bound : total ds fade volume t ≤ p := ((peakTick_spec ds fade volume w).2 t h).1
    have scaled := Rat.mul_le_mul_of_nonneg_right bound lo
    rwa [Rat.mul_comm p,Rat.div_mul_cancel (Rat.ne_of_gt pos)] at scaled
  · intro x bigger _
    rw [total_scale _ _ _ _ (show 0 ≤ x by grind),Rat.mul_comm]
    exact (Rat.div_lt_iff pos).mp bigger

/-- Find the first strict excess for a gain curve that is concave between cuts. -/
def firstAbove (f : Nat → Rat) (cuts : List Nat) (w : Window) (limit : Rat) : Option Nat :=
  let over := fun n => decide (limit < f (search f w.start (w.start+n) cuts))
  (Threshold.find? over (w.stop - w.start - 1)).map (w.start + ·)

theorem firstAbove_spec (f : Nat → Rat) (cuts : List Nat)
    (concave : ∀ t, t+1 ∉ cuts → t+2 ∉ cuts → f t + f (t+2) ≤ f (t+1) + f (t+1))
    (w : Window) (limit : Rat) :
    match firstAbove f cuts w limit with
    | none => ∀ t, w.active t → f t ≤ limit
    | some t => w.active t ∧ limit < f t ∧ ∀ u, w.active u → u < t → f u ≤ limit := by
  let top := fun n => f (search f w.start (w.start+n) cuts)
  have top_iff (n) : top n ≤ limit ↔ ∀ t, w.start ≤ t → t ≤ w.start+n → f t ≤ limit := by
    obtain ⟨lo,hi,best⟩ := search_spec f w.start (w.start+n) cuts (by omega)
      (fun t _ _ => concave t)
    exact ⟨fun h t a b => Rat.le_trans (best t a b).1 h,fun h => h _ lo hi⟩
  let P := fun n => ∃ t, w.start ≤ t ∧ t ≤ w.start+n ∧ limit < f t
  let over := fun n => decide (limit < top n)
  have check (n) : over n ↔ P n := by
    simp only [over,decide_eq_true_eq,← Rat.not_le,top_iff]
    unfold P
    grind
  have mono : ∀ {a b}, P a → a ≤ b → P b := by
    rintro a b ⟨t,lo,hi,bad⟩ ab
    exact ⟨t,lo,by omega,bad⟩
  have spec := Threshold.find_spec over P check mono (w.stop - w.start - 1)
  have ordered := w.ordered
  unfold firstAbove
  dsimp only
  cases h : Threshold.find? over (w.stop-w.start-1) with
  | none =>
    rw [h] at spec
    intro t on
    simp [Window.active] at on
    exact Rat.not_lt.mp fun bad =>
      spec (t-w.start) (by omega) ⟨t,on.1,by omega,bad⟩
  | some n =>
    rw [h] at spec
    obtain ⟨⟨t,lo,hi,bad⟩,bound,minimal⟩ := spec
    have le := minimal (t-w.start) ⟨t,lo,by omega,bad⟩
    have eq : w.start+n = t := by omega
    simp only [Option.map_some,eq]
    refine ⟨by simp [Window.active]; omega,bad,?_⟩
    intro u on lt
    simp [Window.active] at on
    apply Rat.not_lt.mp
    intro excess
    have := minimal (u-w.start) ⟨u,on.1,by omega,excess⟩
    omega

/-- Locate the first strict excess, even when the gain later falls and rises again. -/
def firstExcess (w : Window) (limit : Rat) : Option Nat :=
  firstAbove (total ds fade volume) (edges ds) w limit

theorem firstExcess_spec (w : Window) (limit : Rat) :
    match firstExcess ds fade volume w limit with
    | none => ∀ t, w.active t → total ds fade volume t ≤ limit
    | some t => w.active t ∧ limit < total ds fade volume t ∧
        ∀ u, w.active u → u < t → total ds fade volume u ≤ limit :=
  firstAbove_spec _ _ (curve ds fade volume) w limit

/-- Raising per-voice volumes cannot lower the gain sum on a fixed playback trace. -/
theorem total_mono {other : Voice T → Rat} (le : ∀ v, volume v ≤ other v) (t : Nat) :
    total ds fade volume t ≤ total ds fade other t := by
  induction ds with
  | nil => exact Rat.le_refl
  | cons p ps ih =>
    have head : sample fade volume p t ≤ sample fade other p t := by
      unfold sample
      split
      · exact (fade p.1).scaledGain_mono _ (le p.1) t
      · exact Rat.le_refl
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind

variable (fixed : Voice T → Bool) (steps : Nat)

/-- Keep fixed voices unchanged. Other voices scale from silence to their
original volume over the inclusive range 0 through steps. Zero steps means mute. -/
def sliderVolume (setting : Nat) (v : Voice T) :=
  if fixed v then volume v
  else if steps = 0 then 0
  else max 0 (volume v) * ((min setting steps : Nat) / (steps : Rat))

theorem sliderVolume_unit (setting : Nat) (v : Voice T) :
    sliderVolume volume fixed steps setting v =
      if fixed v then volume v else max 0 (volume v) * (Slider.unit steps).value setting := by
  rw [Slider.value_unit,sliderVolume]
  by_cases zero : steps = 0 <;> simp [zero,Rat.mul_zero]

theorem sliderVolume_zero :
    sliderVolume volume fixed steps 0 = fun v => if fixed v then volume v else 0 := by
  funext v
  simp [sliderVolume,Rat.div_def,Rat.zero_mul,Rat.mul_zero]

theorem sliderVolume_fixed (setting : Nat) {v : Voice T} (keep : fixed v) :
    sliderVolume volume fixed steps setting v = volume v := by
  simp [sliderVolume,keep]

theorem sliderVolume_mono {a b : Nat} (le : a ≤ b) (v : Voice T) :
    sliderVolume volume fixed steps a v ≤ sliderVolume volume fixed steps b v := by
  unfold sliderVolume
  split
  · exact Rat.le_refl
  split
  · exact Rat.le_refl
  · rename_i nz
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
    have pos := Rat.natCast_pos.mpr (show 0 < steps by omega)
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.div_mul_cancel (Rat.ne_of_gt pos),
      Rat.natCast_le_natCast]
    omega

/-- Return the highest safe setting or a tick where the fixed voices alone
exceed the budget. All settings use the same admission decisions. -/
def fitSlider (w : Window) (limit : Rat) : Except Nat Nat :=
  let adjusted := sliderVolume volume fixed steps
  match Threshold.greatest? (fun n => decide (peak ds fade (adjusted n) w ≤ limit)) steps with
  | some n => .ok n
  | none => .error (peakTick ds fade (adjusted 0) w)

theorem fitSlider_spec (w : Window) (limit : Rat) :
    let output := fun n => total ds fade (sliderVolume volume fixed steps n)
    match fitSlider ds fade volume fixed steps w limit with
    | .error t => w.active t ∧ ∀ n, limit < output n t
    | .ok n => n ≤ steps ∧ ∀ k, k ≤ steps →
        ((∀ t, w.active t → output k t ≤ limit) ↔ k ≤ n) := by
  let adjusted := sliderVolume volume fixed steps
  let safe := fun n => ∀ t, w.active t → total ds fade (adjusted n) t ≤ limit
  have mono {a b : Nat} (le : a ≤ b) (t : Nat) :
      total ds fade (adjusted a) t ≤ total ds fade (adjusted b) t :=
    total_mono ds fade _ (sliderVolume_mono volume fixed steps le) t
  have down {a b : Nat} (ok : safe b) (le : a ≤ b) : safe a :=
    fun t on => Rat.le_trans (mono le t) (ok t on)
  let test := fun n => decide (peak ds fade (adjusted n) w ≤ limit)
  have check (n) : test n ↔ safe n := by
    exact decide_eq_true_iff.trans (peak_le_iff ds fade (adjusted n) w limit)
  have spec := Threshold.greatest_spec test safe check down steps
  unfold fitSlider
  dsimp only
  cases h : Threshold.greatest? test steps with
  | some n =>
    rw [h] at spec
    obtain ⟨ok,bound,best⟩ := spec
    exact ⟨bound,fun k le => ⟨best k le,down ok⟩⟩
  | none =>
    rw [h] at spec
    have bad := Rat.not_le.mp (fun ok => spec 0 (Nat.zero_le _)
      ((peak_le_iff ds fade (adjusted 0) w limit).mp ok))
    refine ⟨(peakTick_spec ds fade (adjusted 0) w).1,fun n => ?_⟩
    exact Std.lt_of_lt_of_le bad (mono (Nat.zero_le n) _)

/-- A closed interval or a witness explaining why no setting works. -/
inductive SliderRange where
  | range (low high : Nat)
  | overBudget (tick : Nat)
  | tooQuiet (high index : Nat) (nextExcess : Option Nat)
  deriving Repr, DecidableEq

variable (threshold : Voice T → Rat) (need : Voice T → Nat)

/-- Count over the full played occurrence, independently of the peak query window. -/
def qualifying (setting : Nat) (p : Voice T × Nat) :=
  (fade p.1).outputTicks p.1.slot (sliderVolume volume fixed steps setting p.1)
    (threshold p.1) p.2

def Enough (setting : Nat) : Prop :=
  ∀ p ∈ ds, need p.1 ≤ qualifying fade volume fixed steps threshold setting p

/-- Find all settings that respect the gain budget and every duration requirement. -/
def sliderRange (w : Window) (limit : Rat) : SliderRange :=
  let count := qualifying fade volume fixed steps threshold
  match fitSlider ds fade volume fixed steps w limit with
  | .error t => .overBudget t
  | .ok high =>
    match ds.find? (fun p => decide (count high p < need p.1)) with
    | some p => .tooQuiet high p.1.index (if high < steps then
        some (peakTick ds fade (sliderVolume volume fixed steps (high+1)) w) else none)
    | none => .range (Threshold.least (fun k =>
        ds.all fun p => decide (need p.1 ≤ count k p)) high) high

theorem sliderRange_spec (w : Window) (limit : Rat) :
    let output := fun n => total ds fade (sliderVolume volume fixed steps n)
    let safe := fun n => ∀ t, w.active t → output n t ≤ limit
    let enough := Enough ds fade volume fixed steps threshold need
    match sliderRange ds fade volume fixed steps threshold need w limit with
    | .range lo hi => lo ≤ hi ∧ hi ≤ steps ∧ ∀ k, k ≤ steps →
        ((safe k ∧ enough k) ↔ lo ≤ k ∧ k ≤ hi)
    | .overBudget t => w.active t ∧ ∀ n, limit < output n t
    | .tooQuiet hi index next => hi ≤ steps ∧ (∀ k, k ≤ steps → (safe k ↔ k ≤ hi)) ∧
        (∃ p ∈ ds, p.1.index = index ∧ ∀ k, k ≤ hi →
          qualifying fade volume fixed steps threshold k p < need p.1) ∧
        match next with
        | none => hi = steps
        | some t => hi < steps ∧ w.active t ∧ limit < output (hi+1) t := by
  let count := qualifying fade volume fixed steps threshold
  have mono {a b : Nat} (le : a ≤ b) (p) : count a p ≤ count b p :=
    (fade p.1).outputTicks_mono _ (sliderVolume_mono volume fixed steps le p.1) _ _
  have spec := fitSlider_spec ds fade volume fixed steps w limit
  unfold sliderRange
  dsimp only
  cases h : fitSlider ds fade volume fixed steps w limit with
  | error t => rw [h] at spec; exact spec
  | ok hi =>
    rw [h] at spec
    obtain ⟨bound,best⟩ := spec
    dsimp only
    cases found : ds.find? (fun p => decide (count hi p < need p.1)) with
    | some p =>
      have fail := List.find?_some found
      have bad : count hi p < need p.1 := of_decide_eq_true fail
      refine ⟨bound,best,⟨p,List.mem_of_find?_eq_some found,rfl,fun k le =>
        Nat.lt_of_le_of_lt (mono le p) bad⟩,?_⟩
      by_cases lt : hi < steps
      · rw [ite_eq_left lt]
        let adjusted := sliderVolume volume fixed steps (hi+1)
        refine ⟨lt,(peakTick_spec ds fade adjusted w).1,Rat.not_le.mp fun ok => ?_⟩
        have := (best (hi+1) lt).mp ((peak_le_iff ds fade adjusted w limit).mp ok)
        omega
      · rw [ite_eq_right lt]
        exact Nat.le_antisymm bound (Nat.le_of_not_lt lt)
    | none =>
      let enough := Enough ds fade volume fixed steps threshold need
      let test := fun k => ds.all fun p => decide (need p.1 ≤ count k p)
      have check (k) : test k ↔ enough k := by simp [test,enough,Enough,count]
      have up {a b : Nat} (ok : enough a) (le : a ≤ b) : enough b :=
        fun p mem => Nat.le_trans (ok p mem) (mono le p)
      have ok : enough hi := by
        intro p mem
        exact Nat.le_of_not_lt fun bad => List.find?_eq_none.mp found p mem (decide_eq_true bad)
      obtain ⟨good,least⟩ := Threshold.least_spec test enough check up hi ok
      exact ⟨least hi ok,bound,fun k le =>
        ⟨fun h => ⟨least k h.2,(best k le).mp h.1⟩,
         fun h => ⟨(best k le).mpr h.2,up good h.1⟩⟩⟩

end GainMix
end Gamelib
