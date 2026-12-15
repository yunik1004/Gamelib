import Gamelib.Simulation.ReceiptBook

namespace Gamelib

/-- A single worker keeps its active job at the head until completion or timeout. -/
structure Outbox (K A : Type) where
  jobs : List (K × A) := []
  running : Bool := false
  ticket : Nat := 0
  deriving DecidableEq, Repr

namespace Outbox

variable {K A V : Type} (q : Outbox K A)

def keys := q.jobs.map Prod.fst

def Valid := q.keys.Nodup ∧ (q.running = true → q.jobs ≠ [])

theorem empty_valid : ({} : Outbox K A).Valid := by
  simp [Valid,keys]

/-- A busy worker cannot start a second job. -/
def start : Option (Outbox K A × Nat × K × A) :=
  if q.running then none else
    q.jobs.head?.map fun job => ({q with running := true},q.ticket,job)

theorem start_iff {next : Outbox K A} {t : Nat} {job : K × A} :
    q.start = some (next,t,job) ↔
      q.running = false ∧ q.jobs.head? = some job ∧
      next = {q with running := true} ∧ t = q.ticket := by
  cases h : q.jobs.head? <;> cases b : q.running <;>
    simp [start,b,h,eq_comm,and_comm,and_left_comm,and_assoc]

theorem start_valid {next : Outbox K A} {t : Nat} {job : K × A}
    (valid : q.Valid) (h : q.start = some (next,t,job)) :
    next.Valid ∧ next.start = none := by
  obtain ⟨_,head,rfl,_⟩ := q.start_iff.mp h
  exact ⟨⟨valid.1,fun _ empty => by change q.jobs = [] at empty; simp [empty] at head⟩,rfl⟩

variable [DecidableEq K]

/-- Keep the first payload for each queued or active key. -/
def enqueue (x : K × A) : Outbox K A :=
  if x.1 ∈ q.keys then q else {q with jobs := q.jobs ++ [x]}

theorem enqueue_keys (x : K × A) :
    (q.enqueue x).keys = if x.1 ∈ q.keys then q.keys else q.keys ++ [x.1] := by
  unfold enqueue
  split <;> simp [keys]

theorem enqueue_valid (valid : q.Valid) (x : K × A) : (q.enqueue x).Valid := by
  unfold enqueue
  split
  · exact valid
  · rename_i h
    refine ⟨?_,by simp⟩
    simp [keys,List.nodup_append]
    exact ⟨valid.1,fun a b mem e => h (List.mem_map.mpr ⟨(a,b),mem,e⟩)⟩

/-- Consume one attempt, including on timeout. The caller decides when to retry. -/
def finish (t : Nat) (k : K) : Option (Outbox K A) :=
  if q.running = true ∧ t = q.ticket ∧ q.keys.head? = some k then
    some ⟨q.jobs.tail,false,q.ticket + 1⟩
  else none

theorem finish_iff {t : Nat} {k : K} {next : Outbox K A} :
    q.finish t k = some next ↔
      q.running = true ∧ t = q.ticket ∧ q.keys.head? = some k ∧
      next = ⟨q.jobs.tail,false,q.ticket + 1⟩ := by
  unfold finish
  split
  · rename_i h
    simp [h.1,h.2.1,h.2.2,eq_comm]
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun ⟨a,b,c,_⟩ => h ⟨a,b,c⟩

theorem finish_valid {next : Outbox K A} {t : Nat} {k : K}
    (valid : q.Valid) (h : q.finish t k = some next) :
    next.Valid ∧ t < next.ticket ∧ next.keys = q.keys.tail := by
  obtain ⟨_,rfl,_,rfl⟩ := q.finish_iff.mp h
  have tail : q.jobs.tail.map Prod.fst = q.keys.tail := by simp [keys]
  exact ⟨⟨by simpa only [keys,List.Nodup,← List.map_tail] using valid.1.tail,by simp⟩,
    Nat.lt_succ_self _,tail⟩

theorem stale {t : Nat} (old : t < q.ticket) (k : K) : q.finish t k = none := by
  simp [finish, Nat.ne_of_lt old]

/-- Only a matching accepted or replayed receipt clears the saved request.
Check the attempt with finish before applying this operation. -/
def acknowledge (saved : Option (K × A)) (reply : ReceiptBook.Event K V) :=
  match reply with
  | .rejected _ => saved
  | .accepted k _ | .replayed k _ =>
    if saved.map Prod.fst = some k then none else saved

theorem acknowledge_iff (x : K × A) (reply : ReceiptBook.Event K V) :
    acknowledge (some x) reply = none ↔
      reply.key = x.1 ∧ reply ≠ .rejected x.1 := by
  cases reply <;> simp [acknowledge,ReceiptBook.Event.key,eq_comm]

/-- Ignore late replies before touching either the queue or the saved job. -/
def resolve (saved : Option (K × A)) (t : Nat) (reply : ReceiptBook.Event K V) :
    Outbox K A × Option (K × A) :=
  match q.finish t reply.key with
  | none => (q,saved)
  | some next => (next,acknowledge saved reply)

theorem resolve_clears (x : K × A) (t : Nat) (reply : ReceiptBook.Event K V) :
    (q.resolve (some x) t reply).2 = none ↔
      q.running = true ∧ t = q.ticket ∧ q.keys.head? = some x.1 ∧
      reply.key = x.1 ∧ reply ≠ .rejected x.1 := by
  unfold resolve finish
  by_cases h : q.running = true ∧ t = q.ticket ∧ q.keys.head? = some reply.key
  · simp only [ite_eq_left h,acknowledge_iff]
    exact ⟨fun ⟨e,n⟩ => ⟨h.1,h.2.1,h.2.2.trans (congrArg some e),e,n⟩,fun h => h.2.2.2⟩
  · simp only [ite_eq_right h,reduceCtorEq,false_iff]
    exact fun ⟨a,b,c,e,_⟩ => h ⟨a,b,c.trans (congrArg some e.symm)⟩

theorem resolve_stale {t : Nat} (old : t < q.ticket) (saved : Option (K × A))
    (reply : ReceiptBook.Event K V) : q.resolve saved t reply = (q,saved) := by
  simp [resolve,q.stale old]

/-- Persist this number before dispatch if callbacks can survive a restart. -/
def nextTicket := if q.running then q.ticket + 1 else q.ticket

/-- Restore a snapshot with the interrupted job still first in line. -/
def recover : Outbox K A := {jobs := q.jobs, ticket := q.nextTicket}

omit [DecidableEq K] in
theorem recover_twice : q.recover.recover = q.recover := rfl

omit [DecidableEq K] in
theorem recover_start {job : K × A} (head : q.jobs.head? = some job) :
    q.recover.start = some ({q.recover with running := true},q.nextTicket,job) := by
  exact q.recover.start_iff.mpr ⟨rfl,head,rfl,rfl⟩

inductive Action (K A : Type) where
  | enqueue (job : K × A)
  | start
  | finish (ticket : Nat) (key : K)
  | recover
  deriving Repr, DecidableEq

/-- Only successful starts emit dispatches. Idle polls and stale completions
leave the worker unchanged so replay can continue through them. -/
def step : Action K A → Change (Outbox K A) (Nat × K × A)
  | .enqueue x => ⟨q.enqueue x,[]⟩
  | .start =>
    match q.start with
    | some (next,dispatch) => ⟨next,[dispatch]⟩
    | none => ⟨q,[]⟩
  | .finish t k => ⟨(q.finish t k).getD q,[]⟩
  | .recover => ⟨q.recover,[]⟩

def system : System (Outbox K A) (Action K A) (Nat × K × A) :=
  ⟨q,fun s a => some (s.step a)⟩

theorem step_valid (valid : q.Valid) (a : Action K A) : (q.step a).state.Valid := by
  cases a with
  | recover => exact ⟨valid.1, by simp [step,recover]⟩
  | enqueue x => exact q.enqueue_valid valid x
  | finish t k =>
    cases h : q.finish t k with
    | none => simpa [step,h] using valid
    | some next => simpa [step,h] using (q.finish_valid valid h).1
  | start =>
    cases h : q.start with
    | none => simpa [step,h] using valid
    | some p => simpa [step,h] using (q.start_valid valid h).1

theorem reachable_valid (valid : q.Valid) {s : Outbox K A}
    (path : q.system.Reachable s) : s.Valid := by
  apply q.system.invariant Valid valid _ path
  intro s a c v h
  obtain rfl := Option.some.inj h
  exact s.step_valid v a

private theorem step_tickets (a : Action K A) :
    (q.step a).state.nextTicket = q.nextTicket + (q.step a).signals.length ∧
    (q.step a).signals.map Prod.fst = List.range' q.nextTicket (q.step a).signals.length := by
  cases a with
  | recover => simp [step,recover,nextTicket]
  | enqueue x => simp only [step,enqueue]; split <;> simp [nextTicket]
  | finish t k =>
    cases h : q.finish t k with
    | none => simp [step,h]
    | some next =>
      obtain ⟨running,_,_,rfl⟩ := q.finish_iff.mp h
      simp [step,h,nextTicket,running]
  | start =>
    cases h : q.start with
    | none => simp [step,h]
    | some p =>
      obtain ⟨next,t,job⟩ := p
      obtain ⟨idle,_,rfl,rfl⟩ := q.start_iff.mp h
      simp [step,h,nextTicket,idle,List.range'_succ]

/-- Across any replay, dispatches use consecutive tickets, even if the
worker restarts with a request in flight. -/
theorem run_tickets {s : Outbox K A} {actions : List (Action K A)}
    {out : Change (Outbox K A) (Nat × K × A)}
    (run : q.system.runFrom s actions = some out) :
    out.state.nextTicket = s.nextTicket + out.signals.length ∧
    out.signals.map Prod.fst = List.range' s.nextTicket out.signals.length := by
  induction actions generalizing s out with
  | nil =>
    simp only [System.runFrom,Option.some.injEq] at run
    subst out
    simp
  | cons a rest ih =>
    cases h : q.system.runFrom (s.step a).state rest with
    | none => simp [System.runFrom,system] at h run; simp [h] at run
    | some tail =>
      obtain ⟨count,order⟩ := ih h
      obtain ⟨delta,issued⟩ := s.step_tickets a
      simp [System.runFrom,system] at h run
      rw [h] at run
      simp at run
      subst out
      simp only [List.length_append,List.map_append,count,order,delta,issued,Nat.add_assoc]
      simp

end Outbox
end Gamelib
