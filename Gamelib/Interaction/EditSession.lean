import Gamelib.Simulation.Dynamics

namespace Gamelib

/-- Edit one value across tabs. The caller defines the editable fields and
the checks that must pass before submitting the entire draft. -/
structure EditSession (Value Tab Edit : Type) where
  edit : Tab → Value → Edit → Option Value
  valid : Value → Bool := fun _ => true
  confirmDiscard : Bool := true

namespace EditSession

inductive Phase where
  | editing
  | confirming
  | pending
  | closed
  deriving Repr, DecidableEq, Hashable

structure State (Value Tab : Type) where
  saved : Value
  draft : Value
  tab : Tab
  phase : Phase := .editing
  ticket : Nat := 0
  deriving Repr, DecidableEq, Hashable

inductive Input (Tab Edit : Type) where
  | change (edit : Edit)
  | switchTab (tab : Tab)
  | revert
  | apply
  | complete (ticket : Nat) (success : Bool)
  | back
  | keepEditing
  | discard
  deriving Repr, DecidableEq, Hashable

inductive Event (Value : Type) where
  | request (ticket : Nat) (draft : Value)
  | committed (ticket : Nat) (value : Value)
  | failed (ticket : Nat)
  | closed
  deriving Repr, DecidableEq, Hashable

variable {V T E : Type} [DecidableEq V] (plan : EditSession V T E)

def State.dirty (s : State V T) : Bool := s.saved != s.draft

def canApply (s : State V T) : Bool :=
  s.phase == .editing && s.dirty && plan.valid s.draft

private def close (s : State V T) : Change (State V T) (Event V) :=
  ⟨{s with phase := .closed, draft := s.saved},[.closed]⟩

/-- A pending request accepts only its matching completion. Failure leaves
the draft available for further edits or a retry with a new ticket. -/
def step (s : State V T) (input : Input T E) : Option (Change (State V T) (Event V)) :=
  match s.phase, input with
  | .editing, .change edit =>
    (plan.edit s.tab s.draft edit).map fun draft => ⟨{s with draft},[]⟩
  | .editing, .switchTab tab => some ⟨{s with tab},[]⟩
  | .editing, .revert => some ⟨{s with draft := s.saved},[]⟩
  | .editing, .apply =>
    if plan.canApply s then
      some ⟨{s with phase := .pending,ticket := s.ticket+1},[.request (s.ticket+1) s.draft]⟩
    else none
  | .editing, .back =>
    if plan.confirmDiscard && s.dirty then some ⟨{s with phase := .confirming},[]⟩
    else some (close s)
  | .confirming, .keepEditing => some ⟨{s with phase := .editing},[]⟩
  | .confirming, .discard => some (close s)
  | .pending, .complete ticket success =>
    if ticket ≠ s.ticket then none
    else if success then
      some ⟨{s with saved := s.draft,phase := .editing},[.committed ticket s.draft]⟩
    else some ⟨{s with phase := .editing},[.failed ticket]⟩
  | _, _ => none

/-- Supply the last issued ticket when reopening a session that shares a
completion channel with earlier sessions. -/
def system (saved : V) (tab : T) (ticket : Nat := 0) :
    System (State V T) (Input T E) (Event V) :=
  ⟨⟨saved,saved,tab,.editing,ticket⟩,plan.step⟩

theorem apply_iff (s : State V T) :
    (plan.step s .apply).isSome ↔ s.phase = .editing ∧ s.saved ≠ s.draft ∧ plan.valid s.draft := by
  cases h : s.phase <;> simp [step,h,canApply,State.dirty]

theorem pending_iff {s : State V T} (locked : s.phase = .pending) (input : Input T E) :
    (plan.step s input).isSome ↔ ∃ success, input = .complete s.ticket success := by
  cases input <;> simp [step,locked]
  split <;> (try split) <;> simp_all

theorem closed_step {s : State V T} (closed : s.phase = .closed) (input : Input T E) :
    plan.step s input = none := by
  cases input <;> simp [step,closed]

/-- An invalid draft can exist during editing. A request always carries a
changed, valid value. Closing leaves no unapplied changes. -/
def Consistent (s : State V T) : Prop :=
  match s.phase with
  | .editing => True
  | .confirming => s.saved ≠ s.draft
  | .pending => s.saved ≠ s.draft ∧ plan.valid s.draft
  | .closed => s.saved = s.draft

theorem consistent {saved : V} {tab : T} {ticket : Nat} {s : State V T}
    (h : (plan.system saved tab ticket).Reachable s) : plan.Consistent s := by
  apply System.invariant _ plan.Consistent (by trivial) _ h
  intro before input out _ ok
  change plan.step before input = some out at ok
  unfold step at ok
  split at ok
  · obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp_all [Consistent]
  all_goals try split at ok
  all_goals try split at ok
  all_goals cases ok <;> simp_all [Consistent,close,canApply,State.dirty]

/-- Only a successful completion can replace the saved value. -/
theorem saved_step {s : State V T} {a : Input T E} {out : Change (State V T) (Event V)}
    (ok : plan.step s a = some out) :
    out.state.saved = s.saved ∨
      (s.phase = .pending ∧ a = .complete s.ticket true ∧ out.state.saved = s.draft) := by
  unfold step at ok
  split at ok
  · obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp_all
  all_goals try split at ok
  all_goals try split at ok
  all_goals cases ok <;> simp_all [close]

theorem saved_valid {saved : V} {tab : T} {ticket : Nat} {s : State V T}
    (initial : plan.valid saved) (h : (plan.system saved tab ticket).Reachable s) :
    plan.valid s.saved := by
  induction h with
  | start => exact initial
  | @next before action out reachable accepted ih =>
    rcases plan.saved_step (s := before) (a := action) accepted with same | ⟨pending,_,eq⟩
    · rwa [same]
    · have valid := plan.consistent reachable
      rw [Consistent,pending] at valid
      rw [eq]
      exact valid.2

/-- The persistence boundary sees the saved value and at most one open request.
Unsubmitted edits and tab switches stay local to the editor. -/
structure Record (Value : Type) where
  saved : Value
  ticket : Nat := 0
  pending : Option Value := none
  closed : Bool := false
  deriving Repr, DecidableEq

def State.record (s : State V T) : Record V :=
  ⟨s.saved,s.ticket,if s.phase = .pending then some s.draft else none,s.phase == .closed⟩

/-- Check an event against the outstanding request. A commit must carry
the exact value submitted with that ticket. -/
def observe (r : Record V) (event : Event V) : Option (Record V) :=
  if r.closed then none else
  match event with
  | .request ticket value =>
    if r.pending.isNone ∧ ticket = r.ticket + 1 ∧ value ≠ r.saved ∧ plan.valid value then
      some {r with ticket,pending := some value}
    else none
  | .committed ticket value =>
    if ticket = r.ticket ∧ r.pending = some value then
      some {r with saved := value,pending := none}
    else none
  | .failed ticket =>
    if ticket = r.ticket ∧ r.pending.isSome then some {r with pending := none} else none
  | .closed => if r.pending.isNone then some {r with closed := true} else none

/-- Audit the persistence events from a newly opened editor. The recording
may end with a request still pending. -/
def audit (saved : V) (events : List (Event V)) (ticket : Nat := 0) :=
  events.foldlM plan.observe {saved,ticket}

inductive LogIssue where
  | afterClose
  | alreadyPending
  | noRequest
  | wrongTicket (expected actual : Nat)
  | unchanged
  | invalidDraft
  | valueMismatch
  | closeWhilePending
  deriving Repr, DecidableEq

/-- Check the lifecycle before the ticket and the ticket before the value. -/
def checkEvent (r : Record V) (event : Event V) : Except LogIssue (Record V) :=
  if r.closed then .error .afterClose else
  match event with
  | .request ticket value =>
    if r.pending.isSome then .error .alreadyPending
    else if ticket ≠ r.ticket+1 then .error (.wrongTicket (r.ticket+1) ticket)
    else if value = r.saved then .error .unchanged
    else if plan.valid value then .ok {r with ticket,pending := some value}
    else .error .invalidDraft
  | .committed ticket value =>
    if r.pending.isNone then .error .noRequest
    else if ticket ≠ r.ticket then .error (.wrongTicket r.ticket ticket)
    else if r.pending = some value then .ok {r with saved := value,pending := none}
    else .error .valueMismatch
  | .failed ticket =>
    if r.pending.isNone then .error .noRequest
    else if ticket ≠ r.ticket then .error (.wrongTicket r.ticket ticket)
    else .ok {r with pending := none}
  | .closed =>
    if r.pending.isNone then .ok {r with closed := true} else .error .closeWhilePending

theorem checkEvent_eq (r : Record V) (event : Event V) :
    (plan.checkEvent r event).toOption = plan.observe r event := by
  cases event <;> cases hp : r.pending <;> cases hc : r.closed <;>
    simp [checkEvent,observe,hp,hc,Except.toOption] <;> grind

structure LogFailure (Value : Type) where
  index : Nat
  before : Record Value
  event : Event Value
  reason : LogIssue
  deriving Repr, DecidableEq

/-- Inspect a chunk starting at a known record and zero-based event index. -/
def inspectFrom (r : Record V) (index : Nat) : List (Event V) → Except (LogFailure V) (Record V)
  | [] => .ok r
  | event :: rest =>
    match plan.checkEvent r event with
    | .error reason => .error ⟨index,r,event,reason⟩
    | .ok next => inspectFrom next (index+1) rest

/-- Stop at the first inconsistent event and retain the last accepted record. -/
def inspect (saved : V) (events : List (Event V)) (ticket : Nat := 0) :=
  plan.inspectFrom {saved,ticket} 0 events

theorem inspectFrom_append (r : Record V) (index : Nat) (xs ys : List (Event V)) :
    plan.inspectFrom r index (xs ++ ys) =
      (plan.inspectFrom r index xs).bind fun next =>
        plan.inspectFrom next (index + xs.length) ys := by
  induction xs generalizing r index with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.cons_append,inspectFrom]
    cases h : plan.checkEvent r event with
    | error => rfl
    | ok next =>
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih next (index+1)

theorem inspectFrom_eq (r : Record V) (index : Nat) (events : List (Event V)) :
    (plan.inspectFrom r index events).toOption = events.foldlM plan.observe r := by
  induction events generalizing r index with
  | nil => rfl
  | cons event rest ih =>
    rw [inspectFrom,List.foldlM_cons,← checkEvent_eq]
    cases h : plan.checkEvent r event with
    | error => rfl
    | ok next => exact ih next (index+1)

theorem inspect_eq (saved : V) (events : List (Event V)) (ticket : Nat := 0) :
    (plan.inspect saved events ticket).toOption = plan.audit saved events ticket :=
  plan.inspectFrom_eq _ _ _

theorem inspectFrom_failure {r : Record V} {index : Nat} {events : List (Event V)}
    {failure : LogFailure V} (h : plan.inspectFrom r index events = .error failure) :
    ∃ first rest, events = first ++ failure.event :: rest ∧
      failure.index = index + first.length ∧ first.foldlM plan.observe r = some failure.before ∧
      plan.checkEvent failure.before failure.event = .error failure.reason := by
  induction events generalizing r index with
  | nil => contradiction
  | cons event events ih =>
    rw [inspectFrom] at h
    cases e : plan.checkEvent r event with
    | error reason =>
      rw [e] at h
      cases h
      exact ⟨[],events,rfl,rfl,rfl,e⟩
    | ok next =>
      rw [e] at h
      obtain ⟨first,rest,eq,pos,pass,err⟩ := ih h
      refine ⟨event :: first,rest,by rw [eq]; rfl,by simp; omega,?_,err⟩
      rw [List.foldlM_cons,← checkEvent_eq,e]
      exact pass

/-- All prefixes ending before the flagged event pass. Every prefix that
includes it fails, regardless of subsequent events. -/
theorem inspect_failure {saved : V} {ticket : Nat} {events : List (Event V)}
    {failure : LogFailure V} (h : plan.inspect saved events ticket = .error failure) :
    events[failure.index]? = some failure.event ∧
    plan.audit saved (events.take failure.index) ticket = some failure.before ∧
    plan.checkEvent failure.before failure.event = .error failure.reason ∧
    ∀ n, (plan.audit saved (events.take n) ticket).isSome ↔ n ≤ failure.index := by
  obtain ⟨first,rest,eq,pos,pass,err⟩ := plan.inspectFrom_failure h
  rw [Nat.zero_add] at pos
  rw [eq,pos]
  refine ⟨by simp,by rw [List.take_left]; exact pass,err,?_⟩
  intro n
  by_cases le : n ≤ first.length
  · rw [List.take_append_of_le_length le]
    have split := List.take_append_drop n first
    have ok := pass
    rw [← split,List.foldlM_append] at ok
    unfold audit
    cases e : (first.take n).foldlM plan.observe {saved,ticket} with
    | none => simp [e] at ok
    | some => simp [le]
  · have bad : plan.observe failure.before failure.event = none := by
      rw [← checkEvent_eq,err]
      rfl
    have diff : n-first.length = n-first.length-1+1 := by omega
    unfold audit
    rw [List.take_append,List.take_of_length_le (by omega),diff,List.take_succ_cons,
      List.foldlM_append,pass]
    simp [List.foldlM_cons,bad,le]

theorem observe_step {s : State V T} {a : Input T E} {out : Change (State V T) (Event V)}
    (ok : plan.step s a = some out) :
    out.signals.foldlM plan.observe s.record = some out.state.record := by
  unfold step at ok
  split at ok
  · obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp_all [State.record]
  all_goals try split at ok
  all_goals try split at ok
  all_goals cases ok <;> simp_all [State.record,close,observe,canApply,State.dirty,ne_comm]
  all_goals rfl

private theorem observe_run (saved : V) (tab : T) (ticket : Nat) (path : List (Input T E))
    (s : State V T) (out : Change (State V T) (Event V))
    (ok : (plan.system saved tab ticket).runFrom s path = some out) :
    out.signals.foldlM plan.observe s.record = some out.state.record := by
  induction path generalizing s out with
  | nil =>
    simp [System.runFrom] at ok
    cases ok
    rfl
  | cons a rest ih =>
    rw [System.runFrom] at ok
    cases step : (plan.system saved tab ticket).step s a with
    | none => simp [step] at ok
    | some c =>
      cases run : (plan.system saved tab ticket).runFrom c.state rest with
      | none => simp [step,run] at ok
      | some tail =>
        simp [step,run] at ok
        cases ok
        have first := plan.observe_step (s := s) (a := a) step
        simp [List.foldlM_append,first,ih _ _ run]

/-- Every accepted input trace produces a valid persistence log. Replaying
the log recovers the final saved value, ticket, pending value and closed flag. -/
theorem audit_replay {saved : V} {tab : T} {ticket : Nat} {path : List (Input T E)}
    {out : Change (State V T) (Event V)}
    (ok : (plan.system saved tab ticket).replay path = some out) :
    plan.audit saved out.signals ticket = some out.state.record :=
  plan.observe_run saved tab ticket path _ out ok

end EditSession
end Gamelib
