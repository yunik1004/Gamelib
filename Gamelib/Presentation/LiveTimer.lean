import Gamelib.Time.Spacetime.Delivery
import Gamelib.Time.Spacetime.Order
import Gamelib.Presentation.TimerCue

namespace Gamelib.TimerFormat

/-- Pending timestamps count active ticks from the timer's start. -/
structure Live (E : Type) where
  wall : Nat
  active : Nat
  pending : Timeline Nat E
  deriving Repr, DecidableEq

variable {E : Type} (fmt : TimerFormat) (start duration : Nat) (cues : List (Cue E))

private def localCue (c : Cue E) : Timed Nat E :=
  ⟨fmt.atMost duration c.threshold,c.event⟩

private def queue := (cues.map (fmt.localCue duration)).mergeSort Timed.noLater

/-- Return the live state and events already due at the start timestamp. -/
def beginLive : Live E × Timeline Nat E :=
  let (due,pending) := Timed.drain (fmt.queue duration cues) 0
  (⟨start,0,pending⟩,due.map fun x => ⟨start,x.event⟩)

/-- Advance an interval of constant pause status. Split a frame at each toggle. -/
def Live.advance (live : Live E) (delta : Nat) (paused : Bool) : Live E × Timeline Nat E :=
  if paused then ({ live with wall := live.wall + delta },[])
  else
    let (due,pending) := Timed.drain live.pending (live.active+delta)
    (⟨live.wall+delta,live.active+delta,pending⟩,
      due.map fun x => ⟨live.wall + x.atTime - live.active,x.event⟩)

variable {plan : PausePlan} (idx : PausePlan.Index plan)

/-- Reconstruct the state after delivering all events through a wall timestamp.
Earlier timestamps return the state just after initialization. -/
def liveAt (wall : Nat) : Live E :=
  let active := idx.elapsed wall - idx.elapsed start
  ⟨max start wall,active,(Timed.drain (fmt.queue duration cues) active).2⟩

theorem beginLive_spec :
    fmt.beginLive start duration cues =
      (fmt.liveAt start duration cues idx start,
        (fmt.scheduleCues idx start duration cues).filter (·.atTime == start)) := by
  have order : (fmt.queue duration cues).Pairwise (fun a b => a.atTime ≤ b.atTime) :=
    Timed.sort_ordered _
  simp only [beginLive,liveAt,Nat.max_self,Nat.sub_self,Timed.drain_spec _ order]
  congr 1
  unfold queue scheduleCues
  rw [Timed.sort_at_tick,Timed.filter_sort,List.filter_map,List.filter_map]
  have filt : (fun x : Timed Nat E => decide (x.atTime ≤ 0)) ∘ fmt.localCue duration =
      (fun x => x.atTime == start) ∘ fmt.scheduleCue idx start duration := by
    funext c
    have h := fmt.cueTime_iff idx start duration c.threshold start
    have lo : start ≤ fmt.cueTime idx start duration c.threshold := Nat.le_max_left _ _
    simp [countdown,remaining] at h
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,decide_eq_true_eq,beq_iff_eq,localCue,scheduleCue,atMost_iff]
    simp [remaining]
    omega
  rw [filt,List.mergeSort_of_pairwise]
  · rw [List.map_map]
    apply List.map_congr_left
    intro c mem
    have eq := beq_iff_eq.mp (List.mem_filter.mp mem).2
    exact congrArg (fun t => Timed.mk t c.event) eq.symm
  · apply List.pairwise_of_forall_mem_list
    simp only [List.mem_map,List.mem_filter]
    rintro _ ⟨a,⟨_,ha⟩,rfl⟩ _ ⟨b,⟨_,hb⟩,rfl⟩
    rw [← filt] at ha hb
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true ha) (Nat.zero_le _))

private theorem elapsed_le {a b : Nat} (le : a ≤ b) : idx.elapsed a ≤ idx.elapsed b := by
  rw [idx.elapsed_eq,← plan.due_le_iff]
  exact Nat.le_trans ((plan.due_le_iff _ a).mpr (Nat.le_refl _)) le

private theorem due_iff (threshold t : Nat) (le : start ≤ t) :
    fmt.cueTime idx start duration threshold ≤ t ↔
      fmt.atMost duration threshold ≤ idx.elapsed t - idx.elapsed start := by
  rw [cueTime_iff,atMost_iff,and_iff_right le,countdown]
  have := elapsed_le idx le
  unfold remaining
  rw [show idx.elapsed start + duration - idx.elapsed t =
    duration - (idx.elapsed t - idx.elapsed start) by omega]

private theorem running (wall delta : Nat) (started : start ≤ wall)
    (ticks : ∀ k, k ≤ delta → idx.elapsed (wall+k) = idx.elapsed wall + k) :
    let active := idx.elapsed wall - idx.elapsed start
    ((Timed.between (fmt.queue duration cues) active (active+delta)).map fun x =>
      Timed.mk (wall+x.atTime-active) x.event) =
      Timed.between (fmt.scheduleCues idx start duration cues) wall (wall+delta) := by
  let a := idx.elapsed wall - idx.elapsed start
  have le := elapsed_le idx started
  have due (c : Cue E) (k : Nat) (bound : k ≤ delta) :
      fmt.cueTime idx start duration c.threshold ≤ wall+k ↔
        fmt.atMost duration c.threshold ≤ a+k := by
    rw [due_iff _ _ _ _ _ _ (by omega),ticks k bound]
    unfold a
    rw [show idx.elapsed wall+k-idx.elapsed start = idx.elapsed wall-idx.elapsed start+k by omega]
  let keep := fun x : Timed Nat E => decide (a < x.atTime) && decide (x.atTime ≤ a+delta)
  let shift := fun x : Timed Nat E => Timed.mk (wall+x.atTime-a) x.event
  let frame := fun x : Timed Nat E => decide (wall < x.atTime) && decide (x.atTime ≤ wall+delta)
  have filt : frame ∘ fmt.scheduleCue idx start duration = keep ∘ fmt.localCue duration := by
    funext c
    have := due c 0 (by omega)
    have := due c delta (by omega)
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,frame,keep,Bool.and_eq_true,decide_eq_true_eq]
    dsimp only [scheduleCue,localCue]
    omega
  change (List.filter keep ((cues.map (fmt.localCue duration)).mergeSort Timed.noLater)).map shift =
    List.filter frame ((cues.map (fmt.scheduleCue idx start duration)).mergeSort Timed.noLater)
  rw [Timed.filter_sort,Timed.filter_sort,List.filter_map,List.filter_map,filt,
    List.map_mergeSort (s := Timed.noLater),List.map_map]
  · congr 1
    apply List.map_congr_left
    intro c mem
    have hit := (List.mem_filter.mp mem).2
    simp only [Function.comp_apply,keep,Bool.and_eq_true,decide_eq_true_eq] at hit
    dsimp only [localCue] at hit
    let k := fmt.atMost duration c.threshold - a
    have first := due c k (by unfold k; omega)
    have prev := due c (k-1) (by unfold k; omega)
    simp only [Function.comp_apply,shift,localCue,scheduleCue,Timed.mk.injEq,and_true]
    unfold k at first prev
    omega
  · intro x hx y hy
    have inside (z : Timed Nat E)
        (mem : z ∈ (cues.filter (keep ∘ fmt.localCue duration)).map (fmt.localCue duration)) :
        a < z.atTime := by
      obtain ⟨c,m,rfl⟩ := List.mem_map.mp mem
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1
    have := inside x hx
    have := inside y hy
    apply Bool.eq_iff_iff.mpr
    simp [Timed.noLater,shift]
    omega

/-- For any matching history of pauses, a live interval delivers the same
timestamps and event order as the offline schedule and restores the same queue. -/
theorem advance_spec (wall delta : Nat) (paused : Bool) (started : start ≤ wall)
    (status : ∀ t, wall ≤ t → t < wall+delta → plan.paused t = paused) :
    (fmt.liveAt start duration cues idx wall).advance delta paused =
      (fmt.liveAt start duration cues idx (wall+delta),
        Timed.between (fmt.scheduleCues idx start duration cues) wall (wall+delta)) := by
  have later : start ≤ wall + delta := by omega
  cases paused with
  | true =>
    have hold : idx.elapsed (wall+delta) = idx.elapsed wall := by
      rw [idx.elapsed_eq]
      exact plan.elapsed_hold _ _ (by omega) status
    have eq := fmt.scheduleCues_between idx start duration cues wall (wall+delta) started
    have empty (n : Nat) : (cues.filter fun c => n ≤ c.threshold && c.threshold < n) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c _
      simp
    have same : fmt.countdown idx (idx.elapsed start + duration) (wall+delta) =
        fmt.countdown idx (idx.elapsed start + duration) wall := by simp [countdown,hold]
    dsimp only at eq
    rw [same,empty] at eq
    simp at eq
    simp [Live.advance,liveAt,hold,eq,Nat.max_eq_right started,Nat.max_eq_right later]
  | false =>
    have ticks (k : Nat) (le : k ≤ delta) : idx.elapsed (wall+k) = idx.elapsed wall+k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have step := plan.elapsed_step (wall+k)
        rw [← idx.elapsed_eq,status (wall+k) (by omega) (by omega)] at step
        rw [Nat.add_succ,step,ih (by omega)]
        simp [Nat.add_assoc]
    have order : (fmt.queue duration cues).Pairwise (fun a b => a.atTime ≤ b.atTime) :=
      Timed.sort_ordered _
    have elapsed : idx.elapsed (wall+delta) - idx.elapsed start =
        idx.elapsed wall - idx.elapsed start + delta := by
      rw [ticks delta (by omega)]
      have := elapsed_le idx started
      omega
    have frame := fmt.running start duration cues idx wall delta started ticks
    simp only [liveAt,Live.advance,elapsed,Nat.max_eq_right started,Nat.max_eq_right later,
      Bool.false_eq_true,ite_false,
      Timed.drain_next _ order _ _ (Nat.le_add_right _ delta)]
    exact congrArg (fun ys => (_,ys)) frame

end Gamelib.TimerFormat
