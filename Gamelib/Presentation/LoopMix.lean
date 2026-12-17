import Gamelib.Core.Foundation.Lists
import Gamelib.Interaction.Loop
import Gamelib.Time.Fade.Basic

namespace Gamelib

/-- A channel can need two playback voices while its owner changes. -/
inductive LoopRamp where
  | steady
  | outgoing
  | incoming
  deriving Repr, DecidableEq

/-- Gain for an allocated voice. An incoming voice starts at zero gain. -/
def LoopRamp.gain (w : Window) (tick : Nat) : LoopRamp → Option Rat
  | .steady => some 1
  | .outgoing =>
    if tick < w.stop then some (1 - Fade.progress (w.stop - w.start) (tick - w.start))
    else none
  | .incoming =>
    if tick < w.start then none
    else some (Fade.progress (w.stop - w.start) (tick - w.start))

structure LoopMix (C K : Type) where
  window : Window
  voices : List (C × K × LoopRamp)
  deriving Repr

namespace LoopMix
variable {C K : Type} (mix : LoopMix C K)

/-- Allocate a separate voice for each changed key. A common key keeps its voice. -/
def channel [DecidableEq K] (c : C) (before after : Option K) : List (C × K × LoopRamp) :=
  if before = after then before.toList.map fun key => (c,key,.steady)
  else before.toList.map (fun key => (c,key,.outgoing)) ++
    after.toList.map (fun key => (c,key,.incoming))

/-- Include silent allocated voices so the count can be used for budgeting. -/
def sample (tick : Nat) : List (C × K × Rat) :=
  mix.voices.filterMap fun (c,k,r) => (r.gain mix.window tick).map (fun level => (c,k,level))

theorem sample_bound (tick : Nat) : (mix.sample tick).length ≤ mix.voices.length :=
  List.length_filterMap_le ..

theorem peak_at (tick : Nat) (left : mix.window.start ≤ tick) (right : tick < mix.window.stop) :
    (mix.sample tick).length = mix.voices.length := by
  unfold sample
  simp [LoopRamp.gain,right,Nat.not_lt.mpr left]
  intro c k r _
  cases r <;> rfl

/-- All voices coexist on the first tick of the fade. -/
theorem fits_iff (limit : Nat) :
    mix.voices.length ≤ limit ↔ ∀ tick, (mix.sample tick).length ≤ limit := by
  constructor
  · exact fun h tick => Nat.le_trans (mix.sample_bound tick) h
  · intro h
    rw [← mix.peak_at mix.window.start (Nat.le_refl _) mix.window.ordered]
    exact h _

theorem sample_bounds (tick : Nat) {c : C} {k : K} {level : Rat}
    (hit : (c,k,level) ∈ mix.sample tick) : 0 ≤ level ∧ level ≤ 1 := by
  obtain ⟨⟨_,_,r⟩,_,h⟩ := List.mem_filterMap.mp hit
  have bounds := Fade.progress_bounds (mix.window.stop - mix.window.start) (tick - mix.window.start)
  cases r <;> simp [LoopRamp.gain] at h <;> grind

/-- The linear gains for a channel with an owner in both scenes sum to one,
including before and after the overlap. -/
theorem channel_sum [DecidableEq K] (w : Window) (c : C) (a b : K) (tick : Nat) :
    let plan : LoopMix C K := ⟨w,channel c (some a) (some b)⟩
    ((plan.sample tick).map (fun row => row.2.2)).sum = 1 := by
  have pos := w.ordered
  by_cases same : a = b
  · simp [Rat.add_zero,same,channel,sample,LoopRamp.gain]
  by_cases early : tick < w.start
  · have zero : Fade.progress (w.stop - w.start) (tick - w.start) = 0 := by
      simp [Fade.progress,show tick - w.start = 0 by omega,show ¬w.stop - w.start ≤ 0 by omega,
        Rat.div_def,Rat.zero_mul]
    simp [Rat.add_zero,channel,sample,LoopRamp.gain,same,early,show tick < w.stop by omega,zero,show (1 : Rat) - 0 = 1 by decide +kernel]
  by_cases overlap : tick < w.stop
  · simp [Rat.add_zero,channel,sample,LoopRamp.gain,same,early,overlap,Rat.sub_add_cancel]
  · have full : Fade.progress (w.stop - w.start) (tick - w.start) = 1 :=
      ite_eq_left (by omega)
    simp [Rat.add_zero,channel,sample,LoopRamp.gain,same,early,overlap,full]

end LoopMix

/-- Compile a fade for all channels in first occurrence order across both scenes. -/
def LoopScene.crossfade {C K : Type} [DecidableEq C] [DecidableEq K]
    (scene next : LoopScene C K) (window : Window) : LoopMix C K :=
  let channels := ((scene.entries ++ next.entries).map Prod.fst).eraseDups
  ⟨window,channels.flatMap fun c => LoopMix.channel c (scene.owner c) (next.owner c)⟩

namespace LoopMix
variable {C K : Type} [DecidableEq C] [DecidableEq K]

/-- Isolate one logical channel, retaining both voices during a replacement. -/
def isolate (mix : LoopMix C K) (c : C) : LoopMix C K :=
  {mix with voices := mix.voices.filter fun row => row.1 == c}

private theorem isolate_rows (cs : List C) (nd : cs.Nodup) (c : C)
    (before after : C → Option K) :
    ((cs.flatMap fun d => channel d (before d) (after d)).filter fun row => row.1 == c) =
      if c ∈ cs then channel c (before c) (after c) else [] := by
  induction cs with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.filter_append,ih unique]
    by_cases eq : d = c
    · subst d
      cases before c <;> cases after c <;> simp [channel,absent] <;> split <;> simp <;> grind
    · cases before d <;> cases after d <;>
        simp [channel,Ne.symm eq,show (d == c) = false by simp [eq]] <;> split <;> simp_all <;> grind

theorem isolate_crossfade (scene next : LoopScene C K) (w : Window) (c : C) :
    (scene.crossfade next w).isolate c = ⟨w,channel c (scene.owner c) (next.owner c)⟩ := by
  simp only [LoopScene.crossfade,isolate,isolate_rows _ (eraseDups_nodup _)]
  split
  · rfl
  · rename_i missing
    simp [List.mem_eraseDups] at missing
    have a : scene.owner c = none := by
      simp [LoopScene.owner,List.find?_eq_none]
      grind
    have b : next.owner c = none := by
      simp [LoopScene.owner,List.find?_eq_none]
      grind
    simp [a,b,channel]

/-- Every channel occupied in both scenes keeps unit total linear gain. -/
theorem crossfade_sum (scene next : LoopScene C K) (w : Window) (c : C)
    {a b : K} (fromKey : scene.owner c = some a) (toKey : next.owner c = some b) (tick : Nat) :
    ((((scene.crossfade next w).isolate c).sample tick).map (fun row => row.2.2)).sum = 1 := by
  rw [isolate_crossfade,fromKey,toKey]
  exact channel_sum w c a b tick

end LoopMix
/-- Look up one voice in a sampled mix. An absent voice contributes zero gain. -/
def LoopMix.level {C K : Type} [DecidableEq C] [DecidableEq K]
    (rows : List (C × K × Rat)) (key : C × K) : Rat :=
  ((rows.find? fun row => (row.1,row.2.1) == key).map (·.2.2)).getD 0

/-- A replacement fade starts from a snapshot, including any partially
audible voices from earlier transitions. -/
structure LoopBlend (C K : Type) where
  private mk ::
  window : Window
  source : List (C × K × Rat)
  target : LoopScene C K
  bounded : ∀ c k g, (c,k,g) ∈ source → 0 ≤ g ∧ g ≤ 1

def LoopMix.retarget {C K : Type} (mix : LoopMix C K) (target : LoopScene C K) (w : Window) :
    LoopBlend C K :=
  ⟨w,mix.sample w.start,target,fun _ _ _ h => mix.sample_bounds w.start h⟩

namespace LoopBlend
variable {C K : Type} [DecidableEq C] [DecidableEq K] (plan : LoopBlend C K)

private def wanted (key : C × K) := plan.target.owner key.1 == some key.2

/-- Hold the starting snapshot before the new window. At its end only
the first key of each destination channel remains at full gain. -/
def gain (tick : Nat) (key : C × K) : Rat :=
  let p := Fade.progress (plan.window.stop - plan.window.start) (tick - plan.window.start)
  let x := LoopMix.level plan.source key
  if plan.wanted key then x + (1 - x) * p else x * (1 - p)

@[simp] theorem gain_start (key : C × K) :
    plan.gain plan.window.start key = LoopMix.level plan.source key := by
  have pos := plan.window.ordered
  simp [gain,Fade.progress,show ¬plan.window.stop - plan.window.start ≤ 0 by omega,
    Rat.div_def,Rat.zero_mul,Rat.mul_zero,Rat.add_zero,show (1 : Rat) - 0 = 1 by decide +kernel,
    Rat.mul_one]

theorem gain_finish (tick : Nat) (done : plan.window.stop ≤ tick) (key : C × K) :
    plan.gain tick key = if plan.target.owner key.1 = some key.2 then 1 else 0 := by
  simp [gain,Fade.progress,show plan.window.stop - plan.window.start ≤ tick - plan.window.start by omega,
    wanted,Rat.mul_one,show (1 : Rat) - 1 = 0 by decide +kernel,Rat.mul_zero]
  grind

theorem gain_bounds (tick : Nat) (key : C × K) :
    0 ≤ plan.gain tick key ∧ plan.gain tick key ≤ 1 := by
  have start : 0 ≤ LoopMix.level plan.source key ∧ LoopMix.level plan.source key ≤ 1 := by
    unfold LoopMix.level
    cases h : plan.source.find? (fun row => (row.1,row.2.1) == key) with
    | none => change (0 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 1; decide
    | some row => exact plan.bounded _ _ _ (List.mem_of_find?_eq_some h)
  have ramp := Fade.progress_bounds (plan.window.stop - plan.window.start) (tick - plan.window.start)
  have product (x y : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y ∧ y ≤ 1) :
      0 ≤ x*y ∧ x*y ≤ x := by
    refine ⟨Rat.mul_nonneg hx hy.1,?_⟩
    simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hy.2 hx
  let p := Fade.progress (plan.window.stop - plan.window.start) (tick - plan.window.start)
  have rise := product (1 - LoopMix.level plan.source key) p (by grind) ramp
  have fall := product (LoopMix.level plan.source key) (1-p) start.1 (by unfold p; grind)
  unfold gain
  dsimp only
  unfold p at rise fall
  split <;> grind

/-- Reserve each channel/key pair once. Drop abandoned zero-gain voices. -/
def voices : List (C × K) :=
  let keys := plan.source.map (fun row => (row.1,row.2.1)) ++ plan.target.entries
  keys.eraseDups.filter fun key => plan.wanted key || LoopMix.level plan.source key != 0

private def allocated (tick : Nat) :=
  if tick < plan.window.stop then plan.voices else plan.voices.filter plan.wanted

def sample (tick : Nat) : List (C × K × Rat) :=
  (plan.allocated tick).map fun key => (key.1,key.2,plan.gain tick key)

theorem sample_nodup (tick : Nat) :
    ((plan.sample tick).map fun row => (row.1,row.2.1)).Nodup := by
  have unique : plan.voices.Nodup := (eraseDups_nodup _).filter _
  simp only [sample,List.map_map,Function.comp_def]
  change ((plan.allocated tick).map id).Nodup
  rw [List.map_id]
  unfold allocated
  split
  · exact unique
  · exact unique.filter _

theorem fits_iff (limit : Nat) :
    plan.voices.length ≤ limit ↔ ∀ tick, (plan.sample tick).length ≤ limit := by
  simp only [sample,List.length_map,allocated]
  constructor
  · intro h t
    split
    · exact h
    · exact Nat.le_trans (List.length_filter_le ..) h
  · intro h
    simpa [plan.window.ordered] using h plan.window.start

theorem sample_bounds (tick : Nat) {c : C} {k : K} {level : Rat}
    (hit : (c,k,level) ∈ plan.sample tick) : 0 ≤ level ∧ level ≤ 1 := by
  obtain ⟨key,_,eq⟩ := List.mem_map.mp hit
  have h : plan.gain tick key = level := congrArg (fun row => row.2.2) eq
  rw [← h]
  exact plan.gain_bounds tick key

def retarget (target : LoopScene C K) (w : Window) : LoopBlend C K :=
  ⟨w,plan.sample w.start,target,fun _ _ _ h => plan.sample_bounds w.start h⟩

private theorem unallocated (tick : Nat) (key : C × K) (miss : key ∉ plan.allocated tick) :
    plan.gain tick key = 0 := by
  have target : plan.wanted key = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hit : plan.target.owner key.1 = some key.2 := by simpa [wanted] using h
    unfold LoopScene.owner at hit
    obtain ⟨row,found,eq⟩ := Option.map_eq_some_iff.mp hit
    have first : row.1 = key.1 := by simpa using List.find?_some found
    have member : key ∈ plan.target.entries :=
      (Prod.ext first eq : row = key) ▸ List.mem_of_find?_eq_some found
    apply miss
    have present : key ∈ plan.voices := by simp [voices,member,h]
    unfold allocated
    split <;> simp [present,h]
  by_cases early : tick < plan.window.stop
  · have zero : LoopMix.level plan.source key = 0 := by
      unfold LoopMix.level
      cases hx : plan.source.find? (fun row => (row.1,row.2.1) == key) with
      | none => rfl
      | some row =>
        have same : (row.1,row.2.1) = key := by simpa using List.find?_some hx
        have member : key ∈ plan.source.map (fun r => (r.1,r.2.1)) :=
          List.mem_map.mpr ⟨row,List.mem_of_find?_eq_some hx,same⟩
        simpa [allocated,early,voices,member,target,LoopMix.level,hx] using miss
    simp [gain,target,zero,Rat.zero_mul]
  · rw [gain_finish _ _ (by omega)]
    simp [wanted] at target
    simp [target]

theorem level_sample (tick : Nat) (key : C × K) :
    LoopMix.level (plan.sample tick) key = plan.gain tick key := by
  unfold LoopMix.level sample
  rw [List.find?_map]
  simp only [Function.comp_def]
  cases h : (plan.allocated tick).find? (fun k => k == key) with
  | none =>
    have absent : key ∉ plan.allocated tick := fun mem =>
      List.find?_eq_none.mp h key mem (by simp)
    exact (plan.unallocated tick key absent).symm
  | some k =>
    have same : k = key := by simpa using List.find?_some h
    subst k
    rfl

/-- Repeated interruptions preserve the sampled gain of every channel/key pair. -/
theorem retarget_start (next : LoopScene C K) (w : Window) (key : C × K) :
    LoopMix.level ((plan.retarget next w).sample w.start) key = plan.gain w.start key := by
  rw [level_sample]
  exact ((plan.retarget next w).gain_start key).trans (plan.level_sample w.start key)

end LoopBlend

theorem LoopMix.retarget_start {C K : Type} [DecidableEq C] [DecidableEq K]
    (mix : LoopMix C K) (next : LoopScene C K) (w : Window) (key : C × K) :
    LoopMix.level ((mix.retarget next w).sample w.start) key =
      LoopMix.level (mix.sample w.start) key := by
  rw [LoopBlend.level_sample]
  exact (mix.retarget next w).gain_start key

theorem LoopMix.key_at {C K : Type} (mix : LoopMix C K) (key : C × K) {t : Nat}
    (h : mix.window.start ≤ t) :
    key ∈ (mix.sample t).map (fun row => (row.1,row.2.1)) ↔
      ∃ r, (key.1,key.2,r) ∈ mix.voices ∧ (r ≠ .outgoing ∨ t < mix.window.stop) := by
  rw [sample,List.map_filterMap,List.mem_filterMap]
  constructor
  · rintro ⟨⟨c,k,r⟩,mem,eq⟩
    cases r <;> simp [LoopRamp.gain,Nat.not_lt.mpr h] at eq <;> grind
  · rintro ⟨r,mem,live⟩
    refine ⟨_,mem,?_⟩
    cases r <;> simp_all [LoopRamp.gain,Nat.not_lt.mpr h]

theorem LoopBlend.key_at {C K : Type} [DecidableEq C] [DecidableEq K]
    (plan : LoopBlend C K) (key : C × K) (t : Nat) :
    key ∈ (plan.sample t).map (fun row => (row.1,row.2.1)) ↔
      key ∈ plan.voices ∧ (plan.target.owner key.1 = some key.2 ∨ t < plan.window.stop) := by
  simp only [sample,List.map_map,Function.comp_def]
  change key ∈ (plan.allocated t).map id ↔ _
  rw [List.map_id]
  unfold allocated
  split <;> simp_all [wanted] <;> omega

end Gamelib
