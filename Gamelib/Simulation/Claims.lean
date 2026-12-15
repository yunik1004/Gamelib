import Gamelib.Simulation.Dynamics

namespace Gamelib

/-- The source game handles ordinary actions on the left and atomic grants
on the right. The wrapper admits grants only for eligible, unpaid keys. -/
structure Claims (S A K E : Type) where
  game : System S (A ⊕ K) E
  eligible : S → K → Bool

namespace Claims

inductive Denial where
  | paid
  | locked
  | blocked
  deriving Repr, DecidableEq, Hashable

inductive Event (E K : Type) where
  | source (signal : E)
  | granted (key : K)
  | denied (key : K) (reason : Denial)
  deriving Repr, DecidableEq, Hashable

variable {S A K E : Type}

def Event.receipt : Event E K → Option K
  | .granted k => some k
  | _ => none

def Event.original : Event E K → Option E
  | .source e => some e
  | _ => none

variable [DecidableEq K] (plan : Claims S A K E)

/-- A rejected grant leaves both the inventory and receipt history intact. -/
def request (s : S × List K) (k : K) : Except Denial (Change S E) :=
  if k ∈ s.2 then .error .paid
  else if plan.eligible s.1 k then
    match plan.game.step s.1 (.inr k) with
    | none => .error .blocked
    | some c => .ok c
  else .error .locked

theorem request_iff (s : S × List K) (k : K) (c : Change S E) :
    plan.request s k = .ok c ↔ k ∉ s.2 ∧ plan.eligible s.1 k ∧
      plan.game.step s.1 (.inr k) = some c := by
  unfold request
  grind

def step (s : S × List K) : A ⊕ K → Option (Change (S × List K) (Event E K))
  | .inl a => (plan.game.step s.1 (.inl a)).map fun c =>
      ⟨(c.state,s.2),c.signals.map .source⟩
  | .inr k =>
    match plan.request s k with
    | .error reason => some ⟨s,[.denied k reason]⟩
    | .ok c => some ⟨(c.state,s.2 ++ [k]),c.signals.map .source ++ [.granted k]⟩

def system (paid : List K := []) : System (S × List K) (A ⊕ K) (Event E K) :=
  ⟨(plan.game.initial,paid.eraseDups),plan.step⟩

theorem denied {s : S × List K} {k : K} {reason : Denial}
    (h : plan.request s k = .error reason) :
    plan.step s (.inr k) = some ⟨s,[.denied k reason]⟩ := by
  simp [step,h]

theorem duplicate {s : S × List K} {k : K} (paid : k ∈ s.2) :
    plan.step s (.inr k) = some ⟨s,[.denied k .paid]⟩ :=
  plan.denied (by simp [request,paid])

theorem blocked {s : S × List K} {k : K} (unpaid : k ∉ s.2)
    (ready : plan.eligible s.1 k) (full : plan.game.step s.1 (.inr k) = none) :
    plan.step s (.inr k) = some ⟨s,[.denied k .blocked]⟩ :=
  plan.denied (by simp [request,unpaid,ready,full])

theorem step_record {s : S × List K} {a : A ⊕ K} {out : Change (S × List K) (Event E K)}
    (valid : s.2.Nodup) (ok : plan.step s a = some out) :
    out.state.2 = s.2 ++ out.signals.filterMap Event.receipt ∧ out.state.2.Nodup := by
  cases a with
  | inl a =>
    obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp [Event.receipt,valid]
  | inr k =>
    cases h : plan.request s k with
    | error d =>
      rw [plan.denied h] at ok
      cases ok
      simp [Event.receipt,valid]
    | ok c =>
      have fresh := ((plan.request_iff s k c).mp h).1
      simp [step,h] at ok
      cases ok
      simp [List.filterMap_append,Event.receipt,List.nodup_append,valid]
      grind

theorem run_record (paid : List K) {s : S × List K} {path : List (A ⊕ K)}
    {out : Change (S × List K) (Event E K)} (valid : s.2.Nodup)
    (run : (plan.system paid).runFrom s path = some out) :
    out.state.2 = s.2 ++ out.signals.filterMap Event.receipt ∧ out.state.2.Nodup := by
  exact (plan.system paid).run_receipts Prod.snd Event.receipt
    (fun _ a _ v h => plan.step_record (a := a) v h) valid run

theorem replay_receipts (paid : List K) {path : List (A ⊕ K)}
    {out : Change (S × List K) (Event E K)} (run : (plan.system paid).replay path = some out) :
    out.state.2 = paid.eraseDups ++ out.signals.filterMap Event.receipt ∧
    (paid.eraseDups ++ out.signals.filterMap Event.receipt).Nodup := by
  obtain ⟨eq,nd⟩ := plan.run_record paid (eraseDups_nodup paid) run
  exact ⟨eq,eq ▸ nd⟩

/-- A denial skips the source transition. Every other input performs its
original transition and retains its signals in order. -/
theorem source_step {s : S × List K} {a : A ⊕ K} {out : Change (S × List K) (Event E K)}
    (ok : plan.step s a = some out) :
    plan.game.step s.1 a = some ⟨out.state.1,out.signals.filterMap Event.original⟩ ∨
      ∃ k reason, a = .inr k ∧ out = ⟨s,[.denied k reason]⟩ := by
  cases a with
  | inl a =>
    obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    left
    simp [h,List.filterMap_map,Function.comp_def,Event.original]
  | inr k =>
    cases h : plan.request s k with
    | error d =>
      rw [plan.denied h] at ok
      cases ok
      exact .inr ⟨k,d,rfl,rfl⟩
    | ok c =>
      have grant := ((plan.request_iff s k c).mp h).2.2
      simp [step,h] at ok
      cases ok
      left
      simp [grant,List.filterMap_append,List.filterMap_map,Function.comp_def,Event.original]
      exact congrArg (fun xs => Change.mk c.state xs) (List.append_nil c.signals).symm

theorem source_reachable (paid : List K) {s : S × List K}
    (h : (plan.system paid).Reachable s) : plan.game.Reachable s.1 := by
  induction h with
  | start => exact .start
  | @next _ a _ _ ok ih =>
    rcases plan.source_step (a := a) ok with actual | ⟨_,_,_,rfl⟩
    · exact .next ih actual
    · exact ih

end Claims
end Gamelib
