import Gamelib.Time.Runs.Duration
import Gamelib.Time.Settings.Windows
import Gamelib.Time.GainMix.Peak

namespace Gamelib.GainMix
open VoicePool

variable {T S : Type} (ds : List (Voice T × Nat)) (fade : Voice T → Fade)
  (volume : S → Voice T → Rat) (initial : S) (changes : Timeline Nat S)

/-- A volume change affects every playing voice at the assigned tick.
Fades and interruptions still use the original playback clock. -/
def liveTotal (t : Nat) :=
  total ds fade (volume (Timed.valueAt initial changes t)) t

/-- The cap may change alongside the individual voice levels. -/
def liveFirstExcess (w : Window) (cap : S → Rat) :=
  let edges := Internal.playbackEdges ds
  Timed.firstFailureWithin? initial changes
    (fun s part => firstAbove (total ds fade (volume s)) edges part (cap s)) w
    (fun _ _ _ hit => firstAbove_active _ _ _ _ hit)

theorem liveFirstExcess_spec (w : Window) (cap : S → Rat) :
    match liveFirstExcess ds fade volume initial changes w cap with
    | none => ∀ t, w.active t →
        liveTotal ds fade volume initial changes t ≤ cap (Timed.valueAt initial changes t)
    | some t => w.active t ∧
        cap (Timed.valueAt initial changes t) < liveTotal ds fade volume initial changes t ∧
        ∀ u, w.active u → u < t →
          liveTotal ds fade volume initial changes u ≤ cap (Timed.valueAt initial changes u) := by
  have h := Timed.firstFailure_spec initial changes
    (fun s part => firstExcess ds fade (volume s) part (cap s))
    (fun s t => total ds fade (volume s) t ≤ cap s)
    (fun s part => by
      have r := firstExcess_spec ds fade (volume s) part (cap s)
      cases eq : firstExcess ds fade (volume s) part (cap s) <;>
        rw [eq] at r <;> simpa only [Rat.not_le] using r) w
  unfold firstExcess at h
  simp only [liveFirstExcess,Timed.firstFailureWithin?,liveTotal]
  split <;> rename_i eq <;> rw [eq] at h <;> simpa only [Rat.not_le] using h

private def better (a b : Nat × Rat) :=
  if a.2 < b.2 ∨ (a.2 = b.2 ∧ b.1 < a.1) then b else a

private def Beats (a b : Nat × Rat) :=
  b.2 ≤ a.2 ∧ (b.2 = a.2 → a.1 ≤ b.1)

private theorem chain {a b c : Nat × Rat} (ab : Beats a b) (bc : Beats b c) : Beats a c := by
  unfold Beats at *
  grind

private theorem best (a : Nat × Rat) (xs : List (Nat × Rat)) :
    xs.foldl better a ∈ a :: xs ∧ ∀ b ∈ a :: xs, Beats (xs.foldl better a) b := by
  induction xs generalizing a with
  | nil => simp [Beats]
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨m,h⟩ := ih (better a x)
    simp only [List.forall_mem_cons] at h ⊢
    simp only [List.mem_cons] at m ⊢
    have step : Beats (better a x) a ∧ Beats (better a x) x := by
      unfold better Beats
      split <;> grind
    refine ⟨?_,chain h.1 step.1,chain h.1 step.2,h.2⟩
    rcases m with m | m
    · rw [m]; unfold better; split <;> simp
    · exact .inr (.inr m)

private def peaks (w : Window) :=
  let index := Timed.prepare initial changes
  (w.partition (changes.map (·.atTime))).map fun part =>
    let levels := volume (index.lookup part.start).value
    let tick := peakTick ds fade levels part
    (tick,total ds fade levels tick)

/-- Earliest maximum over a half-open window, including a jump at a setting change. -/
def livePeak (w : Window) :=
  (peaks ds fade volume initial changes w).foldl better
    (w.start,liveTotal ds fade volume initial changes w.start)

theorem livePeak_spec (w : Window) :
    let p := livePeak ds fade volume initial changes w
    w.active p.1 ∧ p.2 = liveTotal ds fade volume initial changes p.1 ∧
      ∀ t, w.active t → liveTotal ds fade volume initial changes t ≤ p.2 ∧
        (liveTotal ds fade volume initial changes t = p.2 → p.1 ≤ t) := by
  let state := Timed.valueAt initial changes
  let cuts := changes.map (·.atTime)
  let value := liveTotal ds fade volume initial changes
  let candidate := fun s : Window =>
    let k := peakTick ds fade (volume (state s.start)) s
    (k,total ds fade (volume (state s.start)) k)
  have eq : peaks ds fade volume initial changes w = (w.partition cuts).map candidate := by
    simp only [peaks,Timed.prepare_eq]
    rfl
  have same (s : Window) (m : s ∈ w.partition cuts) (t : Nat) (on : s.active t) :
      value t = total ds fade (volume (state s.start)) t := by
    have stable : state t = state s.start :=
      Timed.valueAt_stable initial changes fun c hc =>
        Window.partition_stable m on c.atTime (List.mem_map_of_mem hc)
    change total ds fade (volume (state t)) t = _
    rw [stable]
  have valid (s : Window) (m : s ∈ w.partition cuts) :
      w.active (candidate s).1 ∧ (candidate s).2 = value (candidate s).1 := by
    have on := (peakTick_spec ds fade (volume (state s.start)) s).1
    exact ⟨(w.active_partition cuts _).mpr ⟨s,m,on⟩,(same s m _ on).symm⟩
  let p := livePeak ds fade volume initial changes w
  have h : p ∈ (w.start,value w.start) :: peaks ds fade volume initial changes w ∧
      ∀ b ∈ (w.start,value w.start) :: peaks ds fade volume initial changes w, Beats p b :=
    best _ _
  rw [eq] at h
  have v : w.active p.1 ∧ p.2 = value p.1 := by
    rcases List.mem_cons.mp h.1 with e | m
    · rw [e]; simp [Window.active,w.ordered]
    · obtain ⟨s,m,e⟩ := List.mem_map.mp m
      rw [← e]
      exact valid s m
  refine ⟨v.1,v.2,?_⟩
  intro t on
  obtain ⟨s,m,active⟩ := (w.active_partition cuts t).mp on
  have localBest : Beats (candidate s) (t,value t) := by
    rw [same s m t active]
    exact (peakTick_spec ds fade (volume (state s.start)) s).2 t active
  exact chain (h.2 _ (.tail _ (List.mem_map_of_mem m))) localBest

variable (p : Voice T × Nat) (threshold : Rat)

/-- The voice must still be playing, even when the threshold is zero. -/
def qualifies (t : Nat) :=
  p.1.slot.active t && t < p.1.slot.start + p.2 &&
    threshold ≤ (fade p.1).scaledGain p.1.slot (volume (Timed.valueAt initial changes t) p.1) t

private def segment (state : S) (s : Window) : Option Window :=
  let f := fade p.1
  let v := volume state p.1
  let first := p.1.slot.start + f.riseTicks p.1.slot (Fade.levelFor v threshold)
  let a := max s.start first
  let b := min s.stop (first + f.outputTicks p.1.slot v threshold p.2)
  if h : a < b then some ⟨a,b,h⟩ else none

private theorem segment_iff (state : S) (s : Window) (t : Nat) :
    (∃ x, segment fade volume p threshold state s = some x ∧ x.active t) ↔
      s.active t ∧ p.1.slot.active t ∧ t < p.1.slot.start + p.2 ∧
        threshold ≤ (fade p.1).scaledGain p.1.slot (volume state p.1) t := by
  have h := (fade p.1).gainTicks_iff p.1.slot (Fade.levelFor (volume state p.1) threshold) p.2 t
  dsimp only at h
  rw [← Fade.levelFor_iff,← h]
  simp only [segment,Fade.outputTicks]
  have clip (a b : Nat) : (∃ x : Window, (if h : max s.start a < min s.stop b then
      some (Window.mk (max s.start a) (min s.stop b) h) else none) = some x ∧ x.active t) ↔
      s.active t ∧ a ≤ t ∧ t < b := by
    by_cases lt : max s.start a < min s.stop b <;> simp [lt,Window.active] <;> omega
  exact clip _ _

/-- Maximal uninterrupted runs at or above the requested output gain. -/
def liveRuns (w : Window) :=
  let index := Timed.prepare initial changes
  Window.runs ((w.partition (changes.map (·.atTime))).filterMap fun s =>
    segment fade volume p threshold (index.lookup s.start).value s)

theorem liveRuns_spec (w : Window) :
    let ws := liveRuns fade volume initial changes p threshold w
    ws.Pairwise (fun a b => a.stop < b.start) ∧
      ∀ t, (∃ s ∈ ws, s.active t) ↔
        w.active t ∧ qualifies fade volume initial changes p threshold t := by
  simp only [liveRuns,Timed.prepare_eq]
  refine ⟨(Window.runs_spec _).1,?_⟩
  intro t
  rw [(Window.runs_spec _).2]
  let cuts := changes.map (·.atTime)
  have same (s : Window) (m : s ∈ w.partition cuts) (on : s.active t) :
      Timed.valueAt initial changes t = Timed.valueAt initial changes s.start :=
    Timed.valueAt_stable initial changes fun c hc =>
      Window.partition_stable m on c.atTime (List.mem_map_of_mem hc)
  simp only [qualifies,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨x,m,h⟩
    obtain ⟨s,ms,eq⟩ := List.mem_filterMap.mp m
    obtain ⟨on,rest⟩ := (segment_iff ..).mp ⟨x,eq,h⟩
    rw [same s ms on]
    exact ⟨(w.active_partition cuts t).mpr ⟨s,ms,on⟩,rest⟩
  · rintro ⟨on,rest⟩
    obtain ⟨s,m,active⟩ := (w.active_partition cuts t).mp on
    rw [same s m active] at rest
    obtain ⟨x,eq,h⟩ := (segment_iff ..).mpr ⟨active,rest⟩
    exact ⟨x,List.mem_filterMap.mpr ⟨s,m,eq⟩,h⟩

theorem liveTicks_eq (w : Window) :
    Window.totalTicks (liveRuns fade volume initial changes p threshold w) =
      ((List.range' w.start (w.stop-w.start)).filter
        (qualifies fade volume initial changes p threshold)).length :=
  Window.totalTicks_eq _ (liveRuns_spec ..).1 _ _ (liveRuns_spec ..).2

theorem liveContinuous_iff (w : Window) (need : Nat) :
    Window.continuous (liveRuns fade volume initial changes p threshold w) need ↔
      ∃ start, ∀ t, start ≤ t → t < start+need →
        w.active t ∧ qualifies fade volume initial changes p threshold t := by
  have h := liveRuns_spec fade volume initial changes p threshold w
  simp only [Window.continuous_iff _ h.1,h.2]

end Gamelib.GainMix
