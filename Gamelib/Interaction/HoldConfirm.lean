import Gamelib.Simulation.Dynamics.Pipe
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Interaction.TimedRun
import Gamelib.Core.Ramp
import Gamelib.Interaction.Hold.Timing
import Gamelib.Interaction.Interface

namespace Gamelib.HoldConfirm

/-- Keep physical downs separate from the current target, including on release. -/
structure Frame (K I : Type) where
  down : List K
  target : K → Option I

structure Capture (K I : Type) where
  owner : K
  widget : I
  start : Nat
  deriving Repr, DecidableEq

structure State (K I : Type) where
  now : Nat := 0
  down : List K := []
  pending : Option (Capture K I) := none
  deriving Repr, DecidableEq

variable {K I C B A : Type}

/-- Resolve a pointer position or a focused widget against the current panel.
Return no location on focus loss. Keep reporting keys that remain down. -/
def panelFrame [DecidableEq I] (panel : Panel I C B A) (ctx : C)
    (down : List K) (location : K → Option (Point2 ⊕ I)) : Frame K I :=
  ⟨down,fun key => do
    match ← location key with
    | .inl point => panel.hit ctx point
    | .inr widget =>
      guard ((panel.focusOrder ctx).contains widget)
      return widget⟩

variable (config : I → Hold)

/-- The confirmation ring is empty after cancellation or completion. -/
def progress (s : State K I) : Rat :=
  match s.pending with
  | none => 0
  | some c =>
    let delay := (config c.widget).delay
    (min (s.now - c.start) delay : Nat) / (delay : Rat)

theorem progress_pending {s : State K I} {c : Capture K I} (active : s.pending = some c) :
    progress config s = Ramp.fraction (config c.widget).delay (s.now - c.start) := by
  rw [progress,active,Ramp.fraction_of_pos (config c.widget).positive]

theorem progress_bounds (s : State K I) :
    0 ≤ progress config s ∧ progress config s ≤ 1 := by
  cases h : s.pending with
  | none => simp [progress,h]; decide
  | some c => rw [progress_pending config h]; exact Ramp.fraction_bounds _ _

/-- Current segment count and the next absolute tick to sample if input stays
unchanged. An idle controller has no scheduled sample. -/
def indicator (segments : Nat) (s : State K I) : Option (Nat × Nat) :=
  s.pending.map fun c =>
    let h := config c.widget
    let elapsed := s.now - c.start
    (h.filled segments elapsed, c.start + h.nextSample segments elapsed)

variable [DecidableEq K] [DecidableEq I]

private def fresh (s : State K I) (f : Timed Nat (Frame K I)) :=
  f.event.down.findSome? fun k =>
    if s.down.contains k then none
    else (f.event.target k).map fun i => Capture.mk k i f.atTime

/-- Confirm once. Revalidate the target before accepting a release at the deadline.
Only a fresh press can acquire an idle control. -/
def advance (s : State K I) (f : Timed Nat (Frame K I)) :
    Change (State K I) (Timed Nat (K × I)) :=
  let next := fun pending => State.mk f.atTime f.event.down pending
  match s.pending with
  | none => ⟨next (fresh s f),[]⟩
  | some c =>
    if f.event.target c.owner ≠ some c.widget then ⟨next (fresh s f),[]⟩
    else if c.start + (config c.widget).delay ≤ f.atTime then
      ⟨next none,[⟨f.atTime,c.owner,c.widget⟩]⟩
    else if f.event.down.contains c.owner then ⟨next (some c),[]⟩
    else ⟨next (fresh s f),[]⟩

def system : System (State K I) (Timed Nat (Frame K I)) (Timed Nat (K × I)) where
  initial := {}
  step s f := if f.atTime < s.now then none else some (advance config s f)

theorem confirmed_iff (s : State K I) (f : Timed Nat (Frame K I))
    (e : Timed Nat (K × I)) :
    e ∈ (advance config s f).signals ↔
      ∃ c, s.pending = some c ∧ f.event.target c.owner = some c.widget ∧
        c.start + (config c.widget).delay ≤ f.atTime ∧ e = ⟨f.atTime,c.owner,c.widget⟩ := by
  cases h : s.pending with
  | none => simp [advance,h]
  | some c =>
    simp only [advance,h,Option.some.injEq]
    split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all <;> omega

theorem after_confirmation (s : State K I) (f : Timed Nat (Frame K I))
    (emitted : (advance config s f).signals ≠ []) :
    (advance config s f).state = ⟨f.atTime,f.event.down,none⟩ := by
  unfold advance at *
  split at emitted <;> simp_all
  split at emitted <;> simp_all
  split at emitted <;> simp_all
  split at emitted <;> simp_all

theorem pending_valid (s : State K I) (f : Timed Nat (Frame K I)) (c : Capture K I)
    (h : (advance config s f).state.pending = some c) :
    c.owner ∈ f.event.down ∧ f.event.target c.owner = some c.widget ∧
    f.atTime < c.start + (config c.widget).delay ∧
    (s.pending = some c ∨ (c.owner ∉ s.down ∧ c.start = f.atTime)) := by
  have new (eq : fresh s f = some c) :
      c.owner ∈ f.event.down ∧ f.event.target c.owner = some c.widget ∧
      f.atTime < c.start + (config c.widget).delay ∧
      (s.pending = some c ∨ (c.owner ∉ s.down ∧ c.start = f.atTime)) := by
    obtain ⟨k,m,hit⟩ := List.exists_of_findSome?_eq_some eq
    split at hit
    · contradiction
    · rename_i before
      obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp [m,hi,(config i).positive] at before ⊢
      exact .inr before
  simp only [advance] at h
  split at h
  · exact new h
  · split at h
    · exact new h
    · split at h
      · contradiction
      · split at h
        · simp_all
        · exact new h

private theorem advance_now (s : State K I) (f : Timed Nat (Frame K I)) :
    (advance config s f).state.now = f.atTime := by
  unfold advance
  repeat' first | rfl | split

theorem step_isSome (s : State K I) (i : Timed Nat (Frame K I)) :
    ((system config).step s i).isSome ↔ s.now ≤ i.atTime := by
  simp [system]

theorem step_now {s : State K I} {i : Timed Nat (Frame K I)}
    {out : Change (State K I) (Timed Nat (K × I))}
    (ok : (system config).step s i = some out) : out.state.now = i.atTime := by
  simp [system] at ok
  obtain ⟨_,rfl⟩ := ok
  exact advance_now config s i

theorem runFrom_isSome (s : State K I) (xs : Timeline Nat (Frame K I)) :
    ((system config).runFrom s xs).isSome ↔
      (∀ i ∈ xs, s.now ≤ i.atTime) ∧ xs.Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  (system config).runFrom_timed_iff State.now
    (step_isSome config) (step_now config) s xs

theorem replay_isSome (xs : Timeline Nat (Frame K I)) :
    ((system config).replay xs).isSome ↔ xs.Pairwise (fun a b => a.atTime ≤ b.atTime) := by
  rw [System.replay,runFrom_isSome]
  exact and_iff_right (fun _ _ => Nat.zero_le _)

theorem pending_time {s : State K I} (reach : (system config).Reachable s)
    {c : Capture K I} (active : s.pending = some c) :
    c.start ≤ s.now ∧ s.now < c.start + (config c.widget).delay := by
  induction reach with
  | start => contradiction
  | @next before f out prior step ih =>
    simp only [system] at step
    split at step
    · contradiction
    · rename_i ordered
      cases step
      obtain ⟨_,_,early,old | fresh⟩ := pending_valid config before f c active
      · have := ih old
        rw [advance_now]
        omega
      · rw [advance_now]
        exact ⟨Nat.le_of_eq fresh.2,early⟩

/-- A reachable hold never displays a full ring before confirmation. -/
theorem progress_active {s : State K I} (reach : (system config).Reachable s)
    {c : Capture K I} (active : s.pending = some c) :
    progress config s = ((s.now - c.start : Nat) : Rat) / (config c.widget).delay ∧
    progress config s < 1 := by
  have := pending_time config reach active
  have lt : s.now - c.start < (config c.widget).delay := by omega
  simp only [progress,active,Nat.min_eq_left (Nat.le_of_lt lt)]
  rw [Rat.div_lt_iff (Rat.natCast_pos.mpr (config c.widget).positive),Rat.one_mul,
    Rat.natCast_lt_natCast]
  exact ⟨trivial,lt⟩

theorem indicator_bounds {s : State K I} (reach : (system config).Reachable s)
    {c : Capture K I} (active : s.pending = some c) (segments : Nat)
    {count wake : Nat} (display : indicator config segments s = some (count,wake)) :
    (segments = 0 ∨ count < segments) ∧ s.now < wake ∧
      wake ≤ c.start + (config c.widget).delay := by
  have := pending_time config reach active
  have lt : s.now - c.start < (config c.widget).delay := by omega
  simp [indicator,active] at display
  obtain ⟨rfl,rfl⟩ := display
  have := (config c.widget).nextSample_bounds segments _ lt
  refine ⟨?_,by omega⟩
  by_cases pos : segments = 0
  · exact .inl pos
  · exact .inr ((config c.widget).filled_lt (by omega) lt)

/-- No new hold can start until a new down edge appears. -/
def NoPress (down : List K) : Timeline Nat (Frame K I) → Prop
  | [] => True
  | f :: fs => f.event.down ⊆ down ∧ NoPress f.event.down fs

theorem idle_run (now : Nat) (down : List K) (fs : Timeline Nat (Frame K I))
    (quiet : NoPress down fs) {out : Change (State K I) (Timed Nat (K × I))}
    (run : (system config).runFrom ⟨now,down,none⟩ fs = some out) :
    out.signals = [] ∧ out.state.pending = none := by
  induction fs generalizing now down with
  | nil => simp [System.runFrom] at run; subst out; exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨subset,tail⟩ := quiet
    have no : fresh (State.mk now down none) f = none := by
      apply List.findSome?_eq_none_iff.mpr
      intro k m
      simp [subset m]
    by_cases late : f.atTime < now
    · simp [System.runFrom,system,late] at run
    · have step : (system config).step (State.mk now down none) f =
          some ⟨⟨f.atTime,f.event.down,none⟩,[]⟩ := by simp [system,late,advance,no]
      rw [System.runFrom,step] at run
      cases e : (system config).runFrom ⟨f.atTime,f.event.down,none⟩ fs with
      | none => simp [e] at run
      | some result =>
        simp [e] at run
        subst out
        exact ih _ _ tail e

/-- After a confirmation, frames without a fresh press leave the consumer
unchanged and silent. Invalid timestamps still fail in the controller. -/
theorem no_retry (consumer : System C (Timed Nat (K × I)) A) (current : C)
    (s : State K I) (f : Timed Nat (Frame K I))
    (emitted : (advance config s f).signals ≠ [])
    (fs : Timeline Nat (Frame K I)) (quiet : NoPress f.event.down fs) :
    ((system config).pipe consumer).runFrom ((advance config s f).state,current) fs =
      ((system config).endpoint (advance config s f).state fs).map
        (fun last => ⟨(last,current),[]⟩) := by
  rw [System.pipe_runFrom,System.endpoint_eq,after_confirmation config s f emitted]
  cases run : (system config).runFrom ⟨f.atTime,f.event.down,none⟩ fs with
  | none => rfl
  | some out =>
    have silent := (idle_run config _ _ fs quiet run).1
    simp [silent,System.runFrom]

end Gamelib.HoldConfirm
