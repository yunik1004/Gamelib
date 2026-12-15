import Gamelib.Presentation.CaptionGain
import Gamelib.Time.Ducking

namespace Gamelib.Caption
open VoicePool

variable {I T C S : Type} [DecidableEq I] (rows : List (Caption C)) (bus : I)
  (bookings : List (Booking I T)) (trace : List (Frame T))
  (fade : Voice T → Fade) (level : Voice T → Rat)
  (ducks : Voice T → List (Duck.Request S)) (cap : Voice T → Rat)
  (required : Voice T → Bool)

private def gapFor (v : Voice T) (n : Nat) :=
  let start := v.slot.start + (fade v).riseTicks v.slot (level v)
  let ws := (rows.filter fun c => c.booking == v.index).map Caption.slot
  Duck.firstUncovered (ducks v) (cap v) ws start (start+n)

/-- First missing caption per required occurrence. A tick needs text when the
fade reaches its level and attenuation stays at or below the chosen dB cap. -/
def duckGaps : List (Nat × Nat) :=
  (traceGainDurations bus bookings fade level trace).filterMap fun (v,n) =>
    if required v then (gapFor rows fade level ducks cap v n).map (v.index,·) else none

variable (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
include path

private theorem gapFor_spec {v : Voice T} {n : Nat}
    (mem : (v,n) ∈ traceGainDurations bus bookings fade level trace) :
    let live := fun t => v ∈ snapshot trace t ∧ level v ≤ (fade v).gain v.slot t ∧
      Duck.attenuation (ducks v) t ≤ cap v
    let covered := fun t => ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t
    match gapFor rows fade level ducks cap v n with
    | none => ∀ t, live t → covered t
    | some t => live t ∧ ¬covered t ∧ ∀ u, u < t → live u → covered u := by
  let start := v.slot.start + (fade v).riseTicks v.slot (level v)
  let ws := (rows.filter fun c => c.booking == v.index).map Caption.slot
  have hit (t : Nat) : (∃ w ∈ ws, w.active t) ↔
      ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t := by
    simp [ws]
    grind
  have interval (t : Nat) : start ≤ t ∧ t < start + n ↔
      v ∈ snapshot trace t ∧ level v ≤ (fade v).gain v.slot t :=
    path.gainDurations_iff bus bookings fade level mem t
  have spec := Duck.firstUncovered_spec (ducks v) (cap v) ws start (start+n)
  unfold gapFor
  dsimp only
  cases h : Duck.firstUncovered (ducks v) (cap v) ws start (start+n) with
  | none =>
    rw [h] at spec
    rintro t ⟨a,b,c⟩
    obtain ⟨lo,hi⟩ := (interval t).mpr ⟨a,b⟩
    exact (hit t).mp (spec t lo hi c)
  | some t =>
    rw [h] at spec
    obtain ⟨lo,hi,ok,miss,prev⟩ := spec
    obtain ⟨a,b⟩ := (interval t).mp ⟨lo,hi⟩
    refine ⟨⟨a,b,ok⟩,?_,?_⟩
    · intro present
      obtain ⟨w,m,on⟩ := (hit t).mpr present
      exact miss w m on
    · rintro u lt ⟨x,y,z⟩
      exact (hit u).mp (prev u ((interval u).mpr ⟨x,y⟩).1 lt z)

theorem duckGap_spec {i t : Nat}
    (h : (i,t) ∈ duckGaps rows bus bookings trace fade level ducks cap required) :
    ∃ v ∈ requests bus bookings, v.index = i ∧ required v ∧
      (v ∈ snapshot trace t ∧ level v ≤ (fade v).gain v.slot t ∧
        Duck.attenuation (ducks v) t ≤ cap v) ∧
      (¬∃ c ∈ rows, c.booking = i ∧ c.slot.active t) ∧
      ∀ u, u < t → (v ∈ snapshot trace u ∧ level v ≤ (fade v).gain v.slot u ∧
        Duck.attenuation (ducks v) u ≤ cap v) →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u := by
  obtain ⟨⟨v,n⟩,mem,eq⟩ := List.mem_filterMap.mp h
  dsimp only at eq
  split at eq
  · rename_i req
    obtain ⟨u,hit,same⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have spec := gapFor_spec rows bus bookings trace fade level ducks cap path mem
    rw [← traceGainDurations_order bus bookings fade level trace]
    exact ⟨v,List.mem_map.mpr ⟨_,mem,rfl⟩,rfl,req,by simpa only [hit] using spec⟩
  · contradiction

theorem duckGaps_empty_iff :
    duckGaps rows bus bookings trace fade level ducks cap required = [] ↔
    ∀ v ∈ requests bus bookings, required v → ∀ t, v ∈ snapshot trace t →
      level v ≤ (fade v).gain v.slot t → Duck.attenuation (ducks v) t ≤ cap v →
      ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t := by
  rw [duckGaps,List.filterMap_eq_nil_iff,← traceGainDurations_order bus bookings fade level trace,
    List.forall_mem_map]
  apply forall_congr'
  rintro ⟨v,n⟩
  apply forall_congr'
  intro mem
  have spec := gapFor_spec rows bus bookings trace fade level ducks cap path mem
  dsimp only
  cases h : gapFor rows fade level ducks cap v n with
  | none =>
    simp only [h] at spec
    simp
    exact fun _ t a b c => spec t ⟨a,b,c⟩
  | some t =>
    simp only [h] at spec
    obtain ⟨⟨a,b,c⟩,miss,_⟩ := spec
    cases req : required v <;> simp
    exact ⟨t,a,b,c,by simpa using miss⟩

end Gamelib.Caption
