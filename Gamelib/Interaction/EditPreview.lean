import Gamelib.Simulation.Dynamics.Audit
import Gamelib.Interaction.EditSession

namespace Gamelib.EditSession

/-- A temporary display override. The draft remains editable after rollback. -/
structure Preview (V T : Type) where
  editor : State V T
  remaining : Nat := 0
  deriving Repr, DecidableEq, Hashable

namespace Preview

inductive Decision where
  | wait
  | cancel
  | keep
  deriving Repr, DecidableEq, Hashable

inductive Action (T E : Type) where
  | editor (input : Input T E)
  | respond (elapsed : Nat) (decision : Decision)
  deriving Repr, DecidableEq, Hashable

variable {V T E : Type}

def displayed (s : Preview V T) : V :=
  if s.remaining > 0 ∨ s.editor.phase = .pending then s.editor.draft else s.editor.saved

def advance (s : Preview V T) (elapsed : Nat) : Preview V T :=
  {s with remaining := s.remaining - elapsed}

theorem advance_add (s : Preview V T) (a b : Nat) :
    (s.advance a).advance b = s.advance (a+b) := by
  simp [advance,Nat.sub_sub]

theorem expired (s : Preview V T) (editing : s.editor.phase = .editing)
    {elapsed : Nat} (late : s.remaining ≤ elapsed) :
    (s.advance elapsed).displayed = s.editor.saved := by
  simp [displayed,advance,Nat.sub_eq_zero_of_le late,editing]

variable [DecidableEq V] (plan : EditSession V T E)

private def submit (s : Preview V T) (input : Input T E) :
    Option (Change (Preview V T) (Event V)) :=
  (plan.step s.editor input).map fun c => ⟨⟨c.state,0⟩,c.signals⟩

/-- Apply starts a preview. Charge elapsed ticks before deciding whether
to accept a response. Expiry wins a tie and emits no persistence event. -/
def step (duration : Nat) (s : Preview V T) (a : Action T E) :
    Option (Change (Preview V T) (Event V)) :=
  match a with
  | .editor input =>
    if s.remaining > 0 then none else
    match input with
    | .apply =>
      if duration > 0 && plan.canApply s.editor then some ⟨{s with remaining := duration},[]⟩
      else none
    | other => submit plan s other
  | .respond elapsed decision =>
    if elapsed ≥ s.remaining then some ⟨s.advance elapsed,[]⟩ else
    match decision with
    | .wait => some ⟨s.advance elapsed,[]⟩
    | .cancel => some ⟨{s with remaining := 0},[]⟩
    | .keep => submit plan s .apply

def system (duration : Nat) (saved : V) (tab : T) (ticket : Nat := 0) :
    System (Preview V T) (Action T E) (Event V) :=
  ⟨⟨(plan.system saved tab ticket).initial,0⟩,step plan duration⟩

theorem timeout (duration : Nat) (s : Preview V T) (d : Decision)
    {elapsed : Nat} (late : s.remaining ≤ elapsed) :
    step plan duration s (.respond elapsed d) = some ⟨{s with remaining := 0},[]⟩ := by
  simp [step,late,advance,Nat.sub_eq_zero_of_le late]

theorem keep_iff (duration : Nat) (s : Preview V T) (elapsed : Nat)
    (editing : s.editor.phase = .editing) (ready : plan.canApply s.editor) :
    step plan duration s (.respond elapsed .keep) =
      some ⟨⟨{s.editor with phase := .pending,ticket := s.editor.ticket+1},0⟩,
        [.request (s.editor.ticket+1) s.editor.draft]⟩ ↔ elapsed < s.remaining := by
  by_cases h : s.remaining ≤ elapsed
  · rw [timeout plan duration s .keep h]
    simp [Nat.not_lt.mpr h]
  · simp [step,h,submit,EditSession.step,editing,ready,Nat.lt_of_not_ge h]

/-- A live preview always holds a draft eligible for submission. -/
def Valid (s : Preview V T) : Prop :=
  0 < s.remaining → plan.canApply s.editor

private theorem submit_spec {s : Preview V T} {input : Input T E}
    {out : Change (Preview V T) (Event V)} (ok : submit plan s input = some out) :
    Valid plan out.state ∧
      out.signals.foldlM plan.observe s.editor.record = some out.state.editor.record := by
  obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨by simp [Valid],plan.observe_step h⟩

theorem step_spec {duration : Nat} {s : Preview V T} {a : Action T E}
    {out : Change (Preview V T) (Event V)} (valid : Valid plan s)
    (ok : step plan duration s a = some out) :
    Valid plan out.state ∧
      out.signals.foldlM plan.observe s.editor.record = some out.state.editor.record := by
  unfold step at ok
  split at ok
  · split at ok
    · contradiction
    split at ok
    · split at ok
      · cases ok
        simp_all [Valid]
      · contradiction
    · exact submit_spec plan ok
  · split at ok
    · cases ok
      exact ⟨fun h => valid (by simp [advance] at h; omega),rfl⟩
    split at ok
    · cases ok
      exact ⟨fun h => valid (by simp [advance] at h; omega),rfl⟩
    · cases ok
      exact ⟨by simp [Valid],rfl⟩
    · exact submit_spec plan ok

/-- Charging part of the delay on an earlier frame preserves both the
decision and the resulting event list, even across the deadline. -/
theorem respond_add (duration : Nat) (s : Preview V T) (a b : Nat) (d : Decision) :
    step plan duration (s.advance a) (.respond b d) =
      step plan duration s (.respond (a+b) d) := by
  by_cases h : s.remaining ≤ a+b
  · rw [timeout plan duration s d h,timeout plan duration _ d (by simp [advance]; omega)]
    rfl
  · have early : ¬ b ≥ (s.advance a).remaining := by simp [advance]; omega
    cases d <;> simp [step,early,h,advance_add] <;> rfl

/-- Accepted preview traces preserve draft eligibility during the countdown
and reconstruct the editor's persistence record from the emitted events. -/
theorem replay_spec {duration ticket : Nat} {saved : V} {tab : T}
    {path : List (Action T E)} {out : Change (Preview V T) (Event V)}
    (ok : (system plan duration saved tab ticket).replay path = some out) :
    Valid plan out.state ∧ plan.audit saved out.signals ticket = some out.state.editor.record :=
  (system plan duration saved tab ticket).audit_runFrom (Valid plan) (fun s => s.editor.record)
    plan.observe (fun _ a _ v h => step_spec plan (duration := duration) (a := a) v h)
    (by simp [Valid,system]) ok

/-- State for asynchronous dialogs. The dialog counter survives rollback
and advances independently of the editor's persistence ticket. -/
structure Queued (V T : Type) where
  preview : Preview V T
  tick : Nat
  dialog : Nat
  deriving Repr, DecidableEq, Hashable

namespace Queued

inductive Message (T E : Type) where
  | editor (input : Input T E)
  | tick
  | reply (dialog : Nat) (decision : Decision)
  deriving Repr, DecidableEq, Hashable

structure Delivery (T E : Type) where
  tick : Nat
  message : Message T E
  deriving Repr, DecidableEq, Hashable

def Message.opens : Message T E → Nat
  | .editor .apply => 1
  | _ => 0

def Message.route (dialog : Nat) : Message T E → Action T E
  | .editor input => .editor input
  | .tick => .respond 0 .wait
  | .reply id d => .respond 0 (if id = dialog then d else .wait)

/-- Use receipt times in nondecreasing order. Expire the old display before
processing input, even when the delivery carries a stale dialog ID. -/
def step (duration : Nat) (s : Queued V T) (a : Delivery T E) :
    Option (Change (Queued V T) (Event V)) :=
  if a.tick < s.tick then none else
  (Preview.step plan duration (s.preview.advance (a.tick - s.tick))
    (a.message.route s.dialog)).map fun c =>
      ⟨⟨c.state,a.tick,s.dialog + a.message.opens⟩,c.signals⟩

def system (duration : Nat) (saved : V) (tab : T) (ticket dialog tick : Nat := 0) :
    System (Queued V T) (Delivery T E) (Event V) :=
  ⟨⟨(Preview.system plan duration saved tab ticket).initial,tick,dialog⟩,step plan duration⟩

theorem stale (duration : Nat) (s : Queued V T) (t id : Nat) (d : Decision)
    (wrong : id ≠ s.dialog) :
    step plan duration s ⟨t,.reply id d⟩ = step plan duration s ⟨t,.tick⟩ := by
  simp [step,Message.route,Message.opens,wrong]

/-- A queued confirmation requests a write exactly when the ID matches
and the delivery falls inside the remaining half-open interval. -/
theorem request_iff (duration : Nat) (s : Queued V T) (t id : Nat)
    (valid : Valid plan s.preview) :
    (step plan duration s ⟨t,.reply id .keep⟩).map Change.signals =
      some [.request (s.preview.editor.ticket+1) s.preview.editor.draft] ↔
      id = s.dialog ∧ s.tick ≤ t ∧ t < s.tick + s.preview.remaining := by
  by_cases back : t < s.tick
  · simp [step,back,Nat.not_le.mpr back]
  by_cases late : s.preview.remaining ≤ t - s.tick
  · have zero := Nat.sub_eq_zero_of_le late
    have bound : ¬ t < s.tick + s.preview.remaining := by omega
    simp [step,back,Message.route,Preview.step,advance,zero,bound]
  have ready := valid (by omega)
  have editing : s.preview.editor.phase = .editing := by
    simp [canApply] at ready
    exact ready.1.1
  have live : 0 < s.preview.remaining - (t - s.tick) := by omega
  have bound : t < s.tick + s.preview.remaining := by omega
  by_cases same : id = s.dialog <;>
    simp [step,back,Message.route,Preview.step,advance,Nat.not_le.mpr live,same,
      submit,EditSession.step,editing,ready,bound,Nat.le_of_not_gt back]

theorem step_spec {duration : Nat} {s : Queued V T} {a : Delivery T E}
    {out : Change (Queued V T) (Event V)} (valid : Valid plan s.preview)
    (ok : step plan duration s a = some out) :
    Valid plan out.state.preview ∧
    out.signals.foldlM plan.observe s.preview.editor.record =
      some out.state.preview.editor.record := by
  unfold step at ok
  split at ok
  · contradiction
  obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  have v : Valid plan (s.preview.advance (a.tick - s.tick)) :=
    fun p => valid (by simp [advance] at p; omega)
  exact Preview.step_spec plan (s := s.preview.advance (a.tick - s.tick)) v h

theorem replay_spec {duration ticket dialog tick : Nat} {saved : V} {tab : T}
    {path : List (Delivery T E)} {out : Change (Queued V T) (Event V)}
    (ok : (system plan duration saved tab ticket dialog tick).replay path = some out) :
    Valid plan out.state.preview ∧
    plan.audit saved out.signals ticket = some out.state.preview.editor.record :=
  (system plan duration saved tab ticket dialog tick).audit_runFrom
    (fun s => Valid plan s.preview) (fun s => s.preview.editor.record) plan.observe
    (fun _ a _ v h => step_spec plan (duration := duration) (a := a) v h)
    (by simp [Valid,system,Preview.system]) ok

/-- Every accepted Apply consumes one fresh ID, including attempts that
later expire or get cancelled. -/
theorem dialog_count (duration : Nat) (saved : V) (tab : T) (ticket dialog tick : Nat)
    (path : List (Delivery T E)) (s : Queued V T) (out : Change (Queued V T) (Event V))
    (ok : (system plan duration saved tab ticket dialog tick).runFrom s path = some out) :
    out.state.dialog = s.dialog + (path.map fun a => a.message.opens).sum := by
  induction path generalizing s out with
  | nil =>
    simp [System.runFrom] at ok
    cases ok
    rfl
  | cons a rest ih =>
    cases first : (system plan duration saved tab ticket dialog tick).step s a with
    | none => simp [System.runFrom,first] at ok
    | some c =>
      cases run : (system plan duration saved tab ticket dialog tick).runFrom c.state rest with
      | none => simp [System.runFrom,first,run] at ok
      | some tail =>
        simp [System.runFrom,first,run] at ok
        cases ok
        have count := ih _ _ run
        change step plan duration s a = some c at first
        unfold step at first
        split at first
        · contradiction
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp first
        simpa [Nat.add_assoc] using count

end Queued
end Preview
end Gamelib.EditSession
