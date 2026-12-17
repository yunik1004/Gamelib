import Gamelib.Time.TickGrid.Basic
import Gamelib.Time.Order

/-! Convert absolute event times to exact tick offsets from a shared origin. -/

namespace Gamelib.TickGrid

variable (g : TickGrid) {E : Type}

/-- Recover the absolute time of each event without reordering the list. -/
def times (ticks : Timeline Nat E) : Timeline Rat E :=
  ticks.map fun x => ⟨g.timeAt x.atTime,x.event⟩

/-- Convert each event in input order. One negative or fractional tick offset
rejects the entire list. Use `frame?` to check order and the end time as well. -/
def ticks? (events : Timeline Rat E) : Option (Timeline Nat E) :=
  events.mapM fun x => (g.tick? x.atTime).map fun n => ⟨n,x.event⟩

/-- Return the frame duration and its events in ticks. The end time and all
events must fall on ticks. Accept ties and both endpoints, including a
zero-duration frame. Reject descending timestamps or events past the end. -/
def frame? (stop : Rat) (events : Timeline Rat E) : Option (Nat × Timeline Nat E) := do
  let duration ← g.tick? stop
  let ticks ← g.ticks? events
  guard (TimeOrder.check Timed.atTime ticks && ticks.all (·.atTime ≤ duration))
  return (duration,ticks)

variable (events : Timeline Rat E) (ticks : Timeline Nat E)

/-- Exact conversion preserves the event payloads, multiplicity and input order. -/
theorem ticks?_eq_some_iff :
    g.ticks? events = some ticks ↔ g.times ticks = events := by
  unfold ticks? times
  induction events generalizing ticks with
  | nil => cases ticks <;> simp
  | cons x xs ih =>
    cases ticks with
    | nil => simp [List.mapM_cons,Option.bind_eq_some_iff]
    | cons y ys =>
      cases x
      cases y
      simp [List.mapM_cons,Option.bind_eq_some_iff,Option.map_eq_some_iff,ih,
        tick?_eq_some_iff]
      grind

@[simp] theorem ticks?_times : g.ticks? (g.times ticks) = some ticks :=
  (g.ticks?_eq_some_iff _ _).mpr rfl

/-- The returned duration and offsets reconstruct the entire input. -/
theorem frame?_eq_some_iff (stop : Rat) (duration : Nat) :
    g.frame? stop events = some (duration,ticks) ↔
      g.timeAt duration = stop ∧ g.times ticks = events ∧
      ticks.Pairwise (fun x y => x.atTime ≤ y.atTime) ∧
      ∀ x ∈ ticks, x.atTime ≤ duration := by
  simp [frame?,Option.bind_eq_some_iff,guard,TimeOrder.check_iff,
    tick?_eq_some_iff,ticks?_eq_some_iff,List.all_eq_true]
  grind

/-- A timeline converts exactly when every timestamp converts. -/
theorem ticks?_isSome_iff :
    (g.ticks? events).isSome ↔ ∀ e ∈ events, (g.tick? e.atTime).isSome := by
  unfold ticks?
  induction events with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons,List.forall_mem_cons]
    rw [← ih]
    cases g.tick? x.atTime <;> simp [Option.isSome_iff_exists,Option.bind_eq_some_iff] <;> grind

/-- Check feasibility in absolute time, without constructing tick witnesses.
The end time must itself be exact even if the event list is empty. -/
theorem frame?_isSome_iff (stop : Rat) :
    (g.frame? stop events).isSome ↔
      (g.tick? stop).isSome ∧ (∀ e ∈ events, (g.tick? e.atTime).isSome) ∧
      events.Pairwise (fun x y => x.atTime ≤ y.atTime) ∧
      ∀ e ∈ events, e.atTime ≤ stop := by
  rw [← g.ticks?_isSome_iff]
  cases h : g.tick? stop with
  | none => simp [frame?,h]
  | some d =>
    cases k : g.ticks? events with
    | none => simp [frame?,h,k]
    | some xs =>
      have hs := (g.tick?_eq_some_iff _ _).mp h
      have he := (g.ticks?_eq_some_iff _ _).mp k
      subst stop events
      simp [frame?,h,k,guard,TimeOrder.check_iff,List.all_eq_true]
      simp [times,
        List.pairwise_map,timeAt_le_iff]
      split <;> simp_all [failure] <;> grind

end Gamelib.TickGrid
