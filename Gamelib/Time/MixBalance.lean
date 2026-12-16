import Gamelib.Core.LinearLimit
import Gamelib.Time.LiveMix

namespace Gamelib.Fade

private theorem progress_mono (d a b : Nat) (h : a ≤ b) :
    progress d a ≤ progress d b := by
  by_cases full : d ≤ b
  · rw [show progress d b = 1 by simp [progress,full]]
    exact (progress_bounds _ _).2
  simp only [progress,ite_eq_right full,ite_eq_right (show ¬d ≤ a by omega)]
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))

private theorem straight (d n : Nat) (cut : d ≠ n+1) (next : d ≠ n+2) :
    progress d n + progress d (n+2) = progress d (n+1) + progress d (n+1) := by
  by_cases full : d ≤ n
  · simp [progress,full,show d ≤ n+1 by omega,show d ≤ n+2 by omega]
  simp only [progress,ite_eq_right full,ite_eq_right (show ¬d ≤ n+1 by omega),
    ite_eq_right (show ¬d ≤ n+2 by omega),Rat.div_def,Rat.natCast_add,Rat.add_mul]
  grind

variable (f : Fade) (w : Window)

private def Down (t : Nat) :=
  progress (min f.fall (w.stop-w.start)) (w.stop-t) ≤
    progress (min f.rise (w.stop-w.start)) (t-w.start)

private def switchTick :=
  Threshold.find? (fun t => decide (progress (min f.fall (w.stop-w.start)) (w.stop-t) ≤
    progress (min f.rise (w.stop-w.start)) (t-w.start))) w.stop

private theorem switch_spec :
    match switchTick f w with
    | none => ∀ n, n ≤ w.stop → ¬Down f w n
    | some n => Down f w n ∧ n ≤ w.stop ∧ ∀ k, Down f w k → n ≤ k := by
  apply Threshold.find_spec _ _ (fun _ => decide_eq_true_iff)
  intro a b h le
  exact Rat.le_trans (progress_mono _ _ _ (Nat.sub_le_sub_left le _))
    (Rat.le_trans h (progress_mono _ _ _ (Nat.sub_le_sub_right le _)))

/-- Candidate ticks where the active ramp or its slope can change. -/
def knots :=
  [w.start + min f.rise (w.stop-w.start),w.stop - min f.fall (w.stop-w.start)+1] ++
    (switchTick f w).toList

theorem gain_linear (t : Nat) (lo : w.start ≤ t) (hi : t+2 < w.stop)
    (a : t+1 ∉ f.knots w) (b : t+2 ∉ f.knots w) :
    f.gain w t + f.gain w (t+2) = f.gain w (t+1) + f.gain w (t+1) := by
  rw [ramps f w t lo (by omega),ramps f w (t+2) (by omega) hi,
    ramps f w (t+1) (by omega) (by omega)]
  simp only [knots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at a b
  have mono {u v} (h : Down f w u) (le : u ≤ v) : Down f w v :=
    Rat.le_trans (progress_mono _ _ _ (Nat.sub_le_sub_left le _))
      (Rat.le_trans h (progress_mono _ _ _ (Nat.sub_le_sub_right le _)))
  have min_eq_left {x y : Rat} (h : x ≤ y) : min x y = x := by grind
  have min_eq_right {x y : Rat} (h : y ≤ x) : min x y = y := by grind
  by_cases falling : Down f w (t+2)
  · have start : Down f w t := by
      have spec := switch_spec f w
      cases eq : switchTick f w with
      | none => rw [eq] at spec; exact False.elim (spec _ (by omega) falling)
      | some n =>
        rw [eq] at spec
        have bound := spec.2.2 _ falling
        have h1 := a.2
        have h2 := b.2
        simp [eq] at h1 h2
        exact mono spec.1 (by omega)
    rw [min_eq_right start,min_eq_right falling,min_eq_right (mono start (Nat.le_succ t))]
    have step := straight (min f.fall (w.stop-w.start)) (w.stop-(t+2)) (by omega) (by omega)
    rw [show w.stop-(t+2)+2 = w.stop-t by omega,
      show w.stop-(t+2)+1 = w.stop-(t+1) by omega,Rat.add_comm] at step
    exact step
  · have rising (n : Nat) (le : n ≤ t+2) := Rat.le_of_lt (Rat.not_le.mp
      (show ¬Down f w n from fun h => falling (mono h le)))
    rw [min_eq_left (rising t (by omega)),min_eq_left (rising (t+2) (by omega)),
      min_eq_left (rising (t+1) (by omega))]
    have step := straight (min f.rise (w.stop-w.start)) (t-w.start) (by omega) (by omega)
    rwa [show t-w.start+2 = t+2-w.start by omega,show t-w.start+1 = t+1-w.start by omega] at step

end Gamelib.Fade

namespace Gamelib.GainMix
open VoicePool
variable {T S : Type} (ds : List (Voice T × Nat)) (fade : Voice T → Fade)

private def cuts := ds.flatMap fun p =>
  p.1.slot.start :: min p.1.slot.stop (p.1.slot.start+p.2) :: (fade p.1).knots p.1.slot

private theorem linear (vol : Voice T → Rat) (t : Nat)
    (a : t+1 ∉ cuts ds fade) (b : t+2 ∉ cuts ds fade) :
    total ds fade vol t + total ds fade vol (t+2) =
      total ds fade vol (t+1) + total ds fade vol (t+1) := by
  induction ds with
  | nil => simp [total]
  | cons p ps ih =>
    simp only [cuts,List.flatMap_cons,List.mem_append,List.mem_cons,not_or] at a b
    have tail := ih a.2 b.2
    simp only [total_cons]
    by_cases on : p.1.slot.start ≤ t ∧ t < min p.1.slot.stop (p.1.slot.start+p.2)
    · rw [ite_eq_left on,ite_eq_left (by omega),ite_eq_left (by omega)]
      unfold Fade.scaledGain
      split
      · have step := (fade p.1).gain_linear p.1.slot t on.1 (by omega) a.1.2.2 b.1.2.2
        have e := congrArg (fun x => x * vol p.1) step
        simp only [Rat.add_mul] at e
        grind
      · grind
    · rw [ite_eq_right on,ite_eq_right (by omega),ite_eq_right (by omega)]
      grind

/-- Minimum foreground gain is floor plus ratio times the background gain. -/
structure Balance where
  ratio : Rat := 1
  floor : Rat := 0
  deriving Repr, DecidableEq

variable (foreground background : List (Voice T × Nat)) (volume : S → Voice T → Rat)
  (initial : S) (changes : Timeline Nat S) (rule : S → Balance)

/-- Positive values measure the shortfall in linear gain. -/
def deficit (s : S) (t : Nat) :=
  (rule s).floor + (rule s).ratio * total background fade (volume s) t -
    total foreground fade (volume s) t

/-- Search the entire requested window, including gaps and interrupted voices. -/
def firstDeficit (w : Window) :=
  Timed.firstFailure? initial changes (fun s part =>
    firstAbove (deficit fade foreground background volume rule s)
      (cuts foreground fade ++ cuts background fade) part 0) w

theorem firstDeficit_spec (w : Window) :
    let gap := fun t =>
      deficit fade foreground background volume rule (Timed.valueAt initial changes t) t
    match firstDeficit fade foreground background volume initial changes rule w with
    | none => ∀ t, w.active t → gap t ≤ 0
    | some t => w.active t ∧ 0 < gap t ∧ ∀ u, w.active u → u < t → gap u ≤ 0 := by
  let f := deficit fade foreground background volume rule
  let edges := cuts foreground fade ++ cuts background fade
  have curve (s : S) (t : Nat) (a : t+1 ∉ edges) (b : t+2 ∉ edges) :
      f s t + f s (t+2) ≤ f s (t+1) + f s (t+1) := by
    simp only [edges,List.mem_append,not_or] at a b
    have fg := linear foreground fade (volume s) t a.1 b.1
    have bg := congrArg (fun x => (rule s).ratio*x) (linear background fade (volume s) t a.2 b.2)
    simp only [Rat.mul_add] at bg
    unfold f deficit
    grind
  have h := Timed.firstFailure_spec initial changes
    (fun s part => firstAbove (f s) edges part 0) (fun s t => f s t ≤ 0)
    (fun s part => by
      have r := firstAbove_spec _ _ (curve s) part 0
      cases eq : firstAbove (f s) edges part 0 <;>
        rw [eq] at r <;> simpa only [Rat.not_le] using r) w
  simp only [firstDeficit]
  split <;> rename_i eq <;> rw [eq] at h <;> simpa only [Rat.not_le] using h

private theorem endpoints (g : Nat → Rat) (s : Window)
    (line : ∀ t, s.start ≤ t → t+2 < s.stop →
      g t + g (t+2) = g (t+1) + g (t+1))
    (left : g s.start ≤ 0) (right : g (s.stop-1) ≤ 0) (u : Nat) (on : s.active u) :
    g u ≤ 0 := by
  have ord := s.ordered
  simp [Window.active] at on
  by_cases up : g s.start ≤ g (s.start+1)
  · have mono (t : Nat) (lo : s.start ≤ t) (hi : t+1 < s.stop) : g t ≤ g (t+1) := by
      induction lo with
      | refl => exact up
      | @step t lo ih =>
        have eq := line t lo (by omega)
        have prev := ih (by omega)
        change g (t+1) ≤ g (t+2)
        grind
    suffices ∀ k, u ≤ k → k < s.stop → g u ≤ g k from
      Rat.le_trans (this (s.stop-1) (by omega) (by omega)) right
    intro k h
    induction h with
    | refl => exact fun _ => Rat.le_refl
    | @step k h ih => exact fun hi => Rat.le_trans (ih (by omega)) (mono k (Nat.le_trans on.1 h) hi)
  · have down (t : Nat) (lo : s.start ≤ t) (hi : t+1 < s.stop) :
        g t ≤ 0 ∧ g (t+1) ≤ g t := by
      induction lo with
      | refl => exact ⟨left,by grind⟩
      | @step t lo ih =>
        obtain ⟨a,b⟩ := ih (by omega)
        have eq := line t lo (by omega)
        change g (t+1) ≤ 0 ∧ g (t+2) ≤ g (t+1)
        grind
    by_cases last : u = s.stop-1
    · rwa [last]
    exact (down u on.1 (by omega)).1

private def row (s : S) (t : Nat) : LinearLimit Nat :=
  ⟨t,(rule s).ratio * total background fade (volume s) t,
    total foreground fade (volume s) t - (rule s).floor⟩

private def breaks := cuts foreground fade ++ cuts background fade ++ changes.map (·.atTime)

def balanceLimits (w : Window) :=
  let index := Timed.prepare initial changes
  (w.partition (breaks fade foreground background changes)).flatMap fun part =>
    let atTick := row fade foreground background volume rule (index.lookup part.start).value
    [atTick part.start,atTick (part.stop-1)]

/-- Apply a single multiplier to the background bus across all settings. -/
def BalancedAt (k : Rat) (t : Nat) : Prop :=
  let s := Timed.valueAt initial changes t
  (rule s).floor + (rule s).ratio * total background fade (fun v => volume s v * k) t ≤
    total foreground fade (volume s) t

private theorem row_iff (k : Rat) (pos : 0 ≤ k) (t : Nat) :
    (row fade foreground background volume rule (Timed.valueAt initial changes t) t).Holds k ↔
    BalancedAt fade foreground background volume initial changes rule k t := by
  simp only [BalancedAt,row,LinearLimit.Holds,total_scale _ _ _ _ pos,Rat.mul_assoc]
  grind

private theorem stable {w s : Window}
    (m : s ∈ w.partition (breaks fade foreground background changes))
    {t : Nat} (on : s.active t) :
    Timed.valueAt initial changes t = Timed.valueAt initial changes s.start :=
  Timed.valueAt_stable initial changes fun c hc =>
    Window.partition_stable m on c.atTime (List.mem_append_right _ (List.mem_map_of_mem hc))

theorem balanceLimit_spec (w : Window) (r : LinearLimit Nat)
    (mem : r ∈ balanceLimits fade foreground background volume initial changes rule w) :
    w.active r.id ∧ ∀ k, 0 ≤ k → (r.Holds k ↔
      BalancedAt fade foreground background volume initial changes rule k r.id) := by
  simp only [balanceLimits,Timed.prepare_eq,List.mem_flatMap] at mem
  obtain ⟨s,m,h⟩ := mem
  have ord := s.ordered
  have aux (t : Nat) (on : s.active t) :
      w.active t ∧ ∀ k, 0 ≤ k →
        ((row fade foreground background volume rule (Timed.valueAt initial changes s.start) t).Holds k ↔
         BalancedAt fade foreground background volume initial changes rule k t) := by
    refine ⟨(w.active_partition _ t).mpr ⟨s,m,on⟩,?_⟩
    intro k pos
    rw [← stable fade foreground background initial changes m on]
    exact row_iff _ _ _ _ _ _ _ _ pos _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact aux s.start (by simp [Window.active,ord])
  · exact aux (s.stop-1) (by simp [Window.active]; omega)

theorem balanceLimits_iff (w : Window) (k : Rat) (pos : 0 ≤ k) :
    (∀ r ∈ balanceLimits fade foreground background volume initial changes rule w, r.Holds k) ↔
    ∀ t, w.active t → BalancedAt fade foreground background volume initial changes rule k t := by
  refine ⟨?_,fun ok r m => ?_⟩
  · intro all t on
    obtain ⟨s,m,active⟩ := (w.active_partition (breaks fade foreground background changes) t).mp on
    let state := Timed.valueAt initial changes s.start
    let f := fun n => row fade foreground background volume rule state n
    let g := fun n => (f n).coefficient * k - (f n).cap
    have good (n) (edge : n = s.start ∨ n = s.stop-1) : g n ≤ 0 := by
      have mem : f n ∈ balanceLimits fade foreground background volume initial changes rule w := by
        simp only [balanceLimits,Timed.prepare_eq,List.mem_flatMap]
        exact ⟨s,m,by rcases edge with rfl | rfl <;> simp [f,state]⟩
      have h := all _ mem
      unfold LinearLimit.Holds at h
      unfold g
      grind
    have line (u) (lo : s.start ≤ u) (hi : u+2 < s.stop) :
        g u + g (u+2) = g (u+1) + g (u+1) := by
      have no (v) (a : s.start < v) (b : v < s.stop) :
          v ∉ cuts foreground fade ∧ v ∉ cuts background fade := by
        have h : v ∉ breaks fade foreground background changes := by
          intro mv
          have eq := Window.partition_stable m (t := v) (by simp [Window.active]; omega) v mv
          omega
        simp [breaks] at h
        exact ⟨h.1,h.2.1⟩
      have a := no (u+1) (by omega) (by omega)
      have b := no (u+2) (by omega) hi
      have fg := linear foreground fade (volume state) u a.1 b.1
      have bg := congrArg (fun x => (rule state).ratio*x*k)
        (linear background fade (volume state) u a.2 b.2)
      simp only [Rat.mul_add,Rat.add_mul] at bg
      simp only [g,f,row]
      grind
    have result := endpoints g s line (good _ (.inl rfl)) (good _ (.inr rfl)) t active
    rw [← row_iff _ _ _ _ _ _ _ _ pos,stable fade foreground background initial changes m active]
    change (f t).coefficient * k ≤ (f t).cap
    unfold g at result
    grind
  · have h := balanceLimit_spec _ _ _ _ _ _ _ _ _ m
    exact (h.2 k pos).mpr (ok _ h.1)

/-- All safe background multipliers from mute to full volume, or incompatible ticks. -/
def backgroundRange (w : Window) : Except (Nat × Nat) (Interval Rat) :=
  let rows := balanceLimits fade foreground background volume initial changes rule w
  match LinearLimit.solve ⟨0,1,by decide⟩ rows with
  | .ok range => .ok range
  | .error (a,b) => .error (a.id,b.id)

theorem backgroundRange_spec (w : Window) :
    let safe := BalancedAt fade foreground background volume initial changes rule
    match backgroundRange fade foreground background volume initial changes rule w with
    | .ok range => ∀ k, range.contains k ↔ (0 ≤ k ∧ k ≤ 1) ∧ ∀ t, w.active t → safe k t
    | .error (a,b) => w.active a ∧ w.active b ∧
        ∀ k, 0 ≤ k → k ≤ 1 → ¬(safe k a ∧ safe k b) := by
  let rows := balanceLimits fade foreground background volume initial changes rule w
  let unit : Interval Rat := ⟨0,1,by decide⟩
  have h := LinearLimit.solve_spec unit rows
  simp only [backgroundRange]
  cases eq : LinearLimit.solve unit rows with
  | ok range =>
    rw [eq] at h
    change ∀ k, range.contains k ↔ _
    intro k
    rw [h]
    exact and_congr_right fun inside => balanceLimits_iff _ _ _ _ _ _ _ w k inside.1
  | error pair =>
    obtain ⟨a,b⟩ := pair
    rw [eq] at h
    obtain ⟨ma,mb,bad⟩ := h
    have x := balanceLimit_spec _ _ _ _ _ _ _ _ _ ma
    have y := balanceLimit_spec _ _ _ _ _ _ _ _ _ mb
    refine ⟨x.1,y.1,?_⟩
    rintro k lo hi ⟨ha,hb⟩
    exact bad k ⟨lo,hi⟩ ⟨(x.2 k lo).mpr ha,(y.2 k lo).mpr hb⟩

inductive BackgroundSlider where
  | positions (first last : Nat)
  | between (low high : Rat)
  | conflict (a b : Nat)
  deriving Repr, DecidableEq

/-- Distinguish a missing menu position from incompatible mix constraints. -/
def backgroundSlider (w : Window) (steps : Nat) : BackgroundSlider :=
  match backgroundRange fade foreground background volume initial changes rule w with
  | .error (a,b) => .conflict a b
  | .ok range =>
    match (Slider.unit steps).positions range with
    | none => .between range.first range.last
    | some r => .positions r.first r.last

theorem backgroundSlider_spec (w : Window) (steps : Nat) :
    let safe := BalancedAt fade foreground background volume initial changes rule
    let fits := fun k => ∀ t, w.active t → safe k t
    let slider := Slider.unit steps
    match backgroundSlider fade foreground background volume initial changes rule w steps with
    | .positions lo hi => lo ≤ hi ∧ hi ≤ steps ∧ ∀ n,
        lo ≤ n ∧ n ≤ hi ↔ n ≤ steps ∧ fits (slider.value n)
    | .between low high => low ≤ high ∧
        (∀ k, low ≤ k ∧ k ≤ high ↔ (0 ≤ k ∧ k ≤ 1) ∧ fits k) ∧
        ∀ n, n ≤ steps → ¬fits (slider.value n)
    | .conflict a b => w.active a ∧ w.active b ∧
        ∀ k, 0 ≤ k → k ≤ 1 → ¬(safe k a ∧ safe k b) := by
  have h := backgroundRange_spec fade foreground background volume initial changes rule w
  simp only [backgroundSlider]
  cases eq : backgroundRange fade foreground background volume initial changes rule w with
  | error pair => cases pair; rw [eq] at h; exact h
  | ok r =>
    rw [eq] at h
    have menu := (Slider.unit steps).positions_spec r
    simp only
    cases selected : (Slider.unit steps).positions r with
    | none =>
      rw [selected] at menu
      refine ⟨r.ordered,h,?_⟩
      intro n le fits
      exact menu n le ((h _).mpr ⟨Slider.unit_bounds _ _,fits⟩)
    | some bounds =>
      rw [selected] at menu
      refine ⟨bounds.ordered,((menu _).mp ⟨bounds.ordered,Nat.le_refl _⟩).1,?_⟩
      intro n
      exact (menu n).trans (and_congr_right fun _ =>
        (h _).trans (and_iff_right (Slider.unit_bounds steps n)))

end Gamelib.GainMix
