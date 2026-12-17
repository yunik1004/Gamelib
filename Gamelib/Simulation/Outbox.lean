import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Simulation.ReceiptBook
import Std.Data.HashSet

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

-- Stop at the first matching job without allocating a list of keys.
private def enqueueFast (x : K × A) : Outbox K A :=
  if q.jobs.any (fun job => job.1 == x.1) then q else {q with jobs := q.jobs ++ [x]}

@[csimp] private theorem enqueue_fast : @enqueue = @enqueueFast := by
  funext K A q inst x
  have same : x.1 ∈ q.keys ↔ q.jobs.any (fun job => job.1 == x.1) := by
    simp [keys,List.mem_map,List.any_eq_true]
  simp only [enqueue,enqueueFast,same]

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

section Batch
variable [Hashable K]

-- Keep new jobs in reverse order and append once. Duplicate-only batches share the old queue.
private def appendFresh (rev : List (K × A)) : Outbox K A :=
  if rev.isEmpty then q else {q with jobs := q.jobs ++ rev.reverse}

omit [DecidableEq K] [Hashable K] in
private theorem appendFresh_eq (rev : List (K × A)) :
    q.appendFresh rev = {q with jobs := q.jobs ++ rev.reverse} := by
  cases rev <;> simp [appendFresh]

private def collect (seen : Std.HashSet K) (rev : List (K × A)) :
    List (K × A) → Outbox K A
  | [] => q.appendFresh rev
  | job :: rest =>
    if job.1 ∈ seen then collect seen rev rest
    else collect (seen.insert job.1) (job :: rev) rest

private theorem collect_eq (seen : Std.HashSet K) (rev xs : List (K × A))
    (indexed : ∀ k, k ∈ seen ↔ k ∈ (q.appendFresh rev).keys) :
    q.collect seen rev xs = xs.foldl (fun queue job => queue.enqueue job) (q.appendFresh rev) := by
  induction xs generalizing seen rev with
  | nil => rfl
  | cons job rest ih =>
    rw [collect,List.foldl_cons,enqueue]
    simp only [← indexed]
    split
    · exact ih _ _ indexed
    · have added : {q.appendFresh rev with jobs := (q.appendFresh rev).jobs ++ [job]} =
          q.appendFresh (job :: rev) := by
        simp [appendFresh_eq]
      rw [added]
      apply ih
      intro k
      simp [indexed,appendFresh_eq,keys]
      grind

/-- Enqueue jobs in input order. Keep all active and waiting jobs and the first payload
for each new key. For batches of two or more jobs, index existing keys once.
This operation neither validates nor repairs the starting queue. It preserves the
running flag and ticket even when the starting queue has no active job. -/
def enqueueMany (jobs : List (K × A)) : Outbox K A :=
  match jobs with
  | [] => q
  | [job] => q.enqueue job
  | _ => q.collect (Std.HashSet.ofList q.keys) [] jobs

theorem enqueueMany_eq (jobs : List (K × A)) :
    q.enqueueMany jobs = jobs.foldl (fun queue job => queue.enqueue job) q := by
  match jobs with
  | [] | [_] => rfl
  | x :: y :: rest =>
    exact q.collect_eq (Std.HashSet.ofList q.keys) [] (x :: y :: rest) (by simp [appendFresh])

theorem enqueueMany_cons (job : K × A) (jobs : List (K × A)) :
    q.enqueueMany (job :: jobs) = (q.enqueue job).enqueueMany jobs := by
  simp only [enqueueMany_eq,List.foldl_cons]

theorem enqueueMany_append (xs ys : List (K × A)) :
    q.enqueueMany (xs ++ ys) = (q.enqueueMany xs).enqueueMany ys := by
  simp only [enqueueMany_eq,List.foldl_append]

theorem enqueueMany_valid (valid : q.Valid) (jobs : List (K × A)) :
    (q.enqueueMany jobs).Valid := by
  rw [enqueueMany_eq]
  induction jobs generalizing q with
  | nil => exact valid
  | cons x xs ih => exact ih _ (q.enqueue_valid valid x)

/-- Leave existing keys in place. Append the first occurrence of each new key in order. -/
theorem enqueueMany_keys (jobs : List (K × A)) :
    (q.enqueueMany jobs).keys =
      q.keys ++ ((jobs.map Prod.fst).removeAll q.keys).eraseDups := by
  induction jobs generalizing q with
  | nil => simp [enqueueMany_eq,List.removeAll]
  | cons job rest ih =>
    rw [enqueueMany_cons,ih,enqueue_keys,List.map_cons,List.removeAll,List.removeAll]
    by_cases seen : job.1 ∈ q.keys
    · simp [seen]
    · simp [seen,List.eraseDups_cons,List.filter_filter,Bool.and_comm]
      rfl

/-- A lookup finds the original payload when present, otherwise the first incoming one. -/
theorem enqueueMany_lookup (jobs : List (K × A)) (k : K) :
    (q.enqueueMany jobs).jobs.lookup k = (q.jobs ++ jobs).lookup k := by
  induction jobs generalizing q with
  | nil => simp [enqueueMany_eq]
  | cons job rest ih =>
    rw [enqueueMany_cons,ih,enqueue]
    split
    · rename_i seen
      rw [List.lookup_append,List.lookup_append,List.lookup_cons]
      cases prior : q.jobs.lookup k with
      | some _ => rfl
      | none =>
        obtain ⟨x,m,h⟩ := List.mem_map.mp seen
        have ne := List.lookup_eq_none_iff.mp prior x m
        simp [← h, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp ne)]
    · simp

end Batch

/-- Consume one attempt, including on timeout. The caller decides when to retry. -/
def finish (t : Nat) (k : K) : Option (Outbox K A) :=
  if q.running = true ∧ t = q.ticket ∧ q.keys.head? = some k then
    some ⟨q.jobs.tail,false,q.ticket + 1⟩
  else none

-- Read the active key directly so draining a queue takes one pass.
private def finishHead (t : Nat) (k : K) : Option (Outbox K A) :=
  if q.running = true ∧ t = q.ticket ∧ q.jobs.head?.map Prod.fst = some k then
    some ⟨q.jobs.tail,false,q.ticket + 1⟩
  else none

@[csimp] private theorem finish_fast : @finish = @finishHead := by
  funext K A q inst t k
  simp only [finish,finishHead,keys,List.head?_map]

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

theorem runFrom_enqueueMany [Hashable K] (s : Outbox K A) (jobs : List (K × A)) :
    q.system.runFrom s (jobs.map Action.enqueue) = some ⟨s.enqueueMany jobs,[]⟩ := by
  induction jobs generalizing s with
  | nil => rfl
  | cons job rest ih =>
    rw [List.map_cons,System.runFrom,enqueueMany_cons]
    change ((q.system.runFrom (s.enqueue job) (rest.map Action.enqueue)).bind some) = _
    rw [ih]
    rfl

/-- Enqueuing alone emits no dispatches. Replaying each action reaches exactly the
same state as inserting the batch, even when a job is already running. -/
theorem replay_enqueueMany [Hashable K] (jobs : List (K × A)) :
    q.system.replay (jobs.map Action.enqueue) = some ⟨q.enqueueMany jobs,[]⟩ :=
  q.runFrom_enqueueMany q jobs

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
