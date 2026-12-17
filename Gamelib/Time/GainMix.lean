import Gamelib.Core.Slider
import Gamelib.Core.Threshold.Basic
import Gamelib.Time.Fade.Voices
import Gamelib.Time.GainMix.Peak
import Gamelib.Time.GainMix.Playback

/-! Choose volume settings that meet gain limits and playback requirements. -/

namespace Gamelib

namespace GainMix

open VoicePool
variable {T : Type} (ds : List (Voice T × Nat)) (fade : Voice T → Fade) (volume : Voice T → Rat)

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
