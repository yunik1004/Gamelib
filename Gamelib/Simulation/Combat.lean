import Gamelib.Core.Grouping.Distinct
import Gamelib.Space.Rect
import Gamelib.Time.Order
import Gamelib.Time.Schedule.Window
import Gamelib.Time.Spacetime.Basic

/-! Resolve sampled combat contacts for a single action, including cancellation and ties. -/

namespace Gamelib.Combat

/-- Durations and cancel windows use ticks from the start of one action.
A zero duration skips that phase. -/
structure Action where
  startup : Nat
  active : Nat
  recovery : Nat
  cancels : List Window := []
  deriving DecidableEq, Repr

inductive Phase where
  | startup | active | recovery | done
  deriving DecidableEq, Repr

/-- A candidate pair of boxes in the same grid at the sample tick.
Several pairs can name the same target. -/
structure Contact (T : Type) where
  target : T
  hitbox : Rect
  hurtbox : Rect
  deriving DecidableEq, Repr

namespace Action
variable (action : Action)

/-- The first tick after normal recovery. -/
def duration := action.startup + action.active + action.recovery

/-- Any declared half-open window permits cancellation while the action lasts. -/
def canCancel (tick : Nat) : Bool :=
  tick < action.duration && action.cancels.any (·.active tick)

theorem canCancel_iff (tick : Nat) :
    action.canCancel tick ↔ tick < action.duration ∧
      ∃ w ∈ action.cancels, w.start ≤ tick ∧ tick < w.stop := by
  simp [canCancel,Window.active]

/-- A legal cancellation ends the action before contacts at that tick.
Ignore a request outside the cancel windows or after the action. -/
def stop (cancel : Option Nat) : Nat :=
  match cancel with
  | some t => if action.canCancel t then t else action.duration
  | none => action.duration

theorem stop_le_duration (cancel : Option Nat) : action.stop cancel ≤ action.duration := by
  cases cancel with
  | none => exact Nat.le_refl _
  | some t =>
    rw [stop]
    split
    · exact Nat.le_of_lt ((action.canCancel_iff t).mp (by assumption)).1
    · exact Nat.le_refl _

private def phaseBefore (limit tick : Nat) : Phase :=
  if limit ≤ tick then .done
  else if tick < action.startup then .startup
  else if tick < action.startup + action.active then .active
  else .recovery

/-- Read the phase at an elapsed tick. Normal completion and cancellation both give done. -/
def phase (tick : Nat) (cancel : Option Nat := none) : Phase :=
  action.phaseBefore (action.stop cancel) tick

theorem phase_startup_iff (t : Nat) (cancel : Option Nat) :
    action.phase t cancel = .startup ↔ t < action.startup ∧ t < action.stop cancel := by
  unfold phase phaseBefore
  grind

theorem phase_active_iff (t : Nat) (cancel : Option Nat) :
    action.phase t cancel = .active ↔
      action.startup ≤ t ∧ t < action.startup + action.active ∧ t < action.stop cancel := by
  unfold phase phaseBefore
  grind

theorem phase_recovery_iff (t : Nat) (cancel : Option Nat) :
    action.phase t cancel = .recovery ↔
      action.startup + action.active ≤ t ∧ t < action.stop cancel := by
  unfold phase phaseBefore
  grind

theorem phase_done_iff (t : Nat) (cancel : Option Nat) :
    action.phase t cancel = .done ↔ action.stop cancel ≤ t := by
  unfold phase phaseBefore
  grind

variable {T : Type}

private def connectsBefore (limit : Nat) (sample : Timed Nat (Contact T)) : Bool :=
  action.phaseBefore limit sample.atTime == .active &&
    sample.event.hitbox.overlaps sample.event.hurtbox

/-- Test a sampled overlap during the active phase. Edge contact and empty boxes miss.
The caller supplies motion samples and decides which targets are vulnerable. -/
def connects (sample : Timed Nat (Contact T)) (cancel : Option Nat := none) : Bool :=
  action.connectsBefore (action.stop cancel) sample

theorem connects_iff (sample : Timed Nat (Contact T)) (cancel : Option Nat) :
    action.connects sample cancel ↔
      action.startup ≤ sample.atTime ∧ sample.atTime < action.startup + action.active ∧
      sample.atTime < action.stop cancel ∧
      ∃ p, sample.event.hitbox.contains p ∧ sample.event.hurtbox.contains p := by
  change (action.phase sample.atTime cancel == .active && sample.event.hitbox.overlaps sample.event.hurtbox) = true ↔ _
  simp [phase_active_iff,Rect.overlaps_iff,and_assoc]

/-- A valid cancel at tick t preserves all earlier contacts and removes the rest. -/
theorem connects_cancel_iff (sample : Timed Nat (Contact T)) {t : Nat}
    (allowed : action.canCancel t) :
    action.connects sample (some t) ↔ action.connects sample ∧ sample.atTime < t := by
  have lt := ((action.canCancel_iff t).mp allowed).1
  rw [connects_iff,connects_iff]
  simp only [stop,allowed,↓reduceIte]
  grind

variable [DecidableEq T] [Hashable T] (samples : Timeline Nat (Contact T))

/-- Resolve one activation. Take the earliest connecting sample per target,
preserving input order at equal ticks. Pass a fresh timeline for the next activation. -/
def hits (cancel : Option Nat := none) : Timeline Nat (Contact T) :=
  distinctFirstBy (fun x => x.event.target)
    (TimeOrder.sort Timed.atTime (samples.filter (action.connectsBefore (action.stop cancel))))

private theorem first_cons {V : Type} (key : V → T) (x : V) (xs : List V) :
    distinctFirstBy key (x :: xs) =
      x :: (distinctFirstBy key xs).filter ((· != key x) ∘ key) := by
  obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp (distinctFirstBy_head? key (x :: xs))
  have nd := distinctFirstBy_nodup key (x :: xs)
  rw [eq, List.map_cons, List.nodup_cons] at nd
  have kept : tail.filter ((· != key x) ∘ key) = tail := by
    apply List.filter_eq_self.mpr
    intro y hy
    exact bne_iff_ne.mpr fun h => nd.1 (List.mem_map.mpr ⟨y, hy, h⟩)
  have drop := distinctFirstBy_filter key (· != key x) (x :: xs)
  rw [eq, List.filter_cons_of_neg (by simp), distinctFirstBy_filter,
    List.filter_cons_of_neg (by simp), kept] at drop
  rw [eq, drop]

private theorem first_before {V : Type} (key : V → T) (tick : V → Nat) (t : Nat)
    (xs : List V) (order : xs.Pairwise fun a b => tick a ≤ tick b) :
    distinctFirstBy key (xs.filter (fun x => tick x < t)) =
      (distinctFirstBy key xs).filter (fun x => tick x < t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp order
    rw [first_cons]
    by_cases early : tick x < t
    · simp only [List.filter_cons, early, decide_true, ↓reduceIte, first_cons, ih tail,
        List.filter_filter]
      simp only [Bool.and_comm]
    · have late (ys : List V) (sub : ys ⊆ xs) :
          ys.filter (fun y => tick y < t) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y mem lt
        exact early (Nat.lt_of_le_of_lt (before y (sub mem)) (of_decide_eq_true lt))
      rw [List.filter_cons_of_neg (by simp [early]), late xs (by exact fun _ h => h),
        List.filter_cons_of_neg (by simp [early]),
        late _ (List.filter_sublist.subset.trans (distinctFirstBy_subset key xs))]
      rfl

theorem hits_of_invalid_cancel {t : Nat} (denied : action.canCancel t = false) :
    action.hits samples (some t) = action.hits samples := by
  simp [hits,stop,denied]

theorem hits_nodup (cancel : Option Nat) :
    ((action.hits samples cancel).map (·.event.target)).Nodup :=
  distinctFirstBy_nodup _ _

theorem hits_ordered (cancel : Option Nat) :
    (action.hits samples cancel).Pairwise fun x y => x.atTime ≤ y.atTime :=
  (TimeOrder.sort_ordered Timed.atTime _).sublist (distinctFirstBy_sublist _ _)

/-- Reuse the resolved hits after a legal cancellation. Drop every hit at the
cancel tick or later, preserving the winning contact and tie order for earlier hits. -/
theorem hits_of_valid_cancel {t : Nat} (allowed : action.canCancel t) :
    action.hits samples (some t) =
      (action.hits samples).takeWhile (fun x => x.atTime < t) := by
  have cut := TimeOrder.takeWhile_eq_filter (fun x : Timed Nat (Contact T) => x.atTime + 1)
    (action.hits samples) t ((action.hits_ordered samples none).imp fun h => Nat.succ_le_succ h)
  simp only [Nat.succ_le_iff] at cut
  rw [cut]
  unfold hits
  rw [← first_before _ _ _ _ (TimeOrder.sort_ordered Timed.atTime _),
    TimeOrder.filter_sort, List.filter_filter]
  have eq : action.connectsBefore (action.stop (some t)) =
      fun x : Timed Nat (Contact T) =>
        decide (x.atTime < t) && action.connectsBefore (action.stop none) x := by
    funext x
    change action.connects x (some t) = (decide (x.atTime < t) && action.connects x)
    apply Bool.eq_iff_iff.mpr
    simp [action.connects_cancel_iff x allowed, and_comm]
  rw [eq]

theorem hit_target_iff (cancel : Option Nat) (target : T) :
    target ∈ (action.hits samples cancel).map (·.event.target) ↔
      ∃ x ∈ samples, action.connects x cancel ∧ x.event.target = target := by
  rw [hits,distinctFirstBy_keys,List.mem_eraseDups,List.mem_map]
  simp only [TimeOrder.mem_sort,List.mem_filter,and_assoc]
  rfl

/-- A target's retained row is the head of its connecting samples in stable time order. -/
theorem find_hit (cancel : Option Nat) (target : T) :
    (action.hits samples cancel).find? (fun x => x.event.target == target) =
      (TimeOrder.sort Timed.atTime
        (samples.filter fun x => x.event.target == target && action.connects x cancel)).head? := by
  unfold hits
  refine (find_distinctFirstBy (fun x : Timed Nat (Contact T) => x.event.target) (· == target) _).trans ?_
  rw [← List.head?_filter,TimeOrder.filter_sort,List.filter_filter]
  rfl

/-- No eligible sample for this target occurs earlier. At the winning tick
the retained pair is the first eligible one in the original recording. -/
theorem find_hit_first (cancel : Option Nat) (target : T) {hit : Timed Nat (Contact T)}
    (found : (action.hits samples cancel).find? (fun x => x.event.target == target) = some hit) :
    (∀ x ∈ samples, x.event.target = target → action.connects x cancel → hit.atTime ≤ x.atTime) ∧
      samples.find? (fun x => x.atTime == hit.atTime && x.event.target == target &&
        action.connects x cancel) = some hit := by
  rw [action.find_hit samples cancel target] at found
  let eligible := samples.filter fun x => x.event.target == target && action.connects x cancel
  obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp found
  change TimeOrder.sort Timed.atTime eligible = hit :: tail at eq
  constructor
  · intro x mem same ok
    have m : x ∈ TimeOrder.sort Timed.atTime eligible := by simp [eligible,mem,same,ok]
    have order := TimeOrder.sort_ordered Timed.atTime eligible
    rw [eq] at m order
    rcases List.mem_cons.mp m with rfl | later
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp order).1 _ later
  · have stable := TimeOrder.sort_at_tick Timed.atTime eligible hit.atTime
    rw [eq] at stable
    rw [← List.head?_filter]
    unfold eligible at stable
    rw [List.filter_filter] at stable
    simp only [Bool.and_assoc,← stable]
    simp

end Action
end Gamelib.Combat
