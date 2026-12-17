import Gamelib.Time.Recharge
import Gamelib.Core.Threshold.Basic

namespace Gamelib.Recharge

namespace Parallel

/-- Each batch restores all its uses at one absolute tick. -/
structure Batch where
  due : Nat
  amount : Nat
  deriving Repr

private def total (xs : List Batch) := (xs.map Batch.amount).sum
private def ordered (xs : List Batch) := xs.Pairwise fun a b => a.due ≤ b.due
private def pendingAt (t : Nat) (xs : List Batch) := xs.filter fun x => t < x.due

private def drain (t : Nat) (busy : Nat) : List Batch → Nat × List Batch
  | [] => (busy,[])
  | x :: xs => if t < x.due then (busy,x::xs) else drain t (busy-x.amount) xs

private theorem drain_spec (t busy : Nat) (xs ys : List Batch)
    (sorted : ordered (xs ++ ys)) (count : busy = total (xs ++ ys)) :
    let result := drain t busy xs
    result.1 = total (result.2 ++ ys) ∧
    (result.2 = [] ∧ pendingAt t (xs ++ ys) = pendingAt t ys ∨
      result.2 ≠ [] ∧ pendingAt t (xs ++ ys) = result.2 ++ ys) := by
  induction xs generalizing busy with
  | nil => exact ⟨count,Or.inl ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    rw [List.cons_append] at sorted count
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    rw [drain]
    split
    · rename_i h
      refine ⟨count,Or.inr ⟨by simp,?_⟩⟩
      apply List.filter_eq_self.mpr
      intro a m
      rcases List.mem_cons.mp m with rfl | ma
      · exact decide_eq_true h
      · exact decide_eq_true (Nat.lt_of_lt_of_le h (first a ma))
    · rename_i h
      have eq : pendingAt t ((x::xs) ++ ys) = pendingAt t (xs ++ ys) := by
        simp [pendingAt,h]
      rw [eq]
      exact ih _ rest (by simp [count,total])

/-- The front is in due order and the rear in reverse due order. -/
structure Queue (period : Nat) where
  now : Nat
  busy : Nat
  front : List Batch
  rear : List Batch
  sorted : ordered (front ++ rear.reverse)
  count : busy = total (front ++ rear.reverse)
  due : ∀ x ∈ front ++ rear.reverse, now < x.due ∧ x.due ≤ now + period
  deriving Repr

namespace Queue
variable {period : Nat} (q : Queue period)

def empty (period : Nat) : Queue period := ⟨0,0,[],[],by simp [ordered],rfl,by simp⟩

def push (n : Nat) (pos : 0 < period) : Queue period :=
  if n = 0 then q else
  ⟨q.now,q.busy+n,q.front,⟨q.now+period,n⟩::q.rear,by
    rw [List.reverse_cons,← List.append_assoc,ordered,List.pairwise_append]
    exact ⟨q.sorted,by simp,by simpa using fun a h => (q.due a h).2⟩,by
    simp [q.count,total,← List.append_assoc],by
    rw [List.reverse_cons,← List.append_assoc,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨q.due,by dsimp; omega⟩⟩

theorem push_busy (n : Nat) (pos : 0 < period) : (q.push n pos).busy = q.busy+n := by
  unfold push
  split <;> simp_all

private def trim (t : Nat) :=
  let (n,xs) := drain t q.busy q.front
  if xs.isEmpty then
    let (m,ys) := drain t n q.rear.reverse
    (m,ys,[])
  else (n,xs,q.rear)

private theorem trim_spec (t : Nat) :
    let z := q.trim t
    z.1 = total (z.2.1 ++ z.2.2.reverse) ∧
      z.2.1 ++ z.2.2.reverse = pendingAt t (q.front ++ q.rear.reverse) := by
  have spec := drain_spec t q.busy q.front q.rear.reverse q.sorted q.count
  unfold trim
  cases h : drain t q.busy q.front with
  | mk n xs =>
    rw [h] at spec
    obtain ⟨count,empty|more⟩ := spec
    · obtain ⟨eq,tail⟩ := empty
      change xs = [] at eq
      subst xs
      have back := drain_spec t n q.rear.reverse []
        (by simpa [ordered] using (List.pairwise_append.mp q.sorted).2.1)
        (by simpa using count)
      cases hb : drain t n q.rear.reverse with
      | mk m ys =>
        rw [hb] at back
        simp only [List.append_nil] at back
        obtain ⟨sum,a|b⟩ := back
        · simp only [List.isEmpty_nil, ↓reduceIte,hb,List.reverse_nil,List.append_nil,tail,sum,a.1,a.2]
          constructor <;> first | rfl | trivial
        · simp [hb,tail,sum,b.2]
    · have ne : xs ≠ [] := more.1
      simpa [ne] using And.intro count more.2.symm

def advance (d : Nat) : Queue period :=
  let z := q.trim (q.now+d)
  have h := q.trim_spec (q.now+d)
  ⟨q.now+d,z.1,z.2.1,z.2.2,by
    unfold z
    rw [h.2]
    exact List.Pairwise.sublist (List.filter_sublist ..) q.sorted,h.1,by
    unfold z
    rw [h.2]
    intro x m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    exact ⟨of_decide_eq_true b,Nat.le_trans (q.due x a).2 (by omega)⟩⟩

private theorem drain_add (a b busy : Nat) (xs : List Batch) (le : a ≤ b) :
    drain b (drain a busy xs).1 (drain a busy xs).2 = drain b busy xs := by
  induction xs generalizing busy with
  | nil => rfl
  | cons x xs ih =>
    rw [drain]
    split
    · rfl
    · rename_i h
      conv => rhs; rw [drain,ite_eq_right (by omega)]
      exact ih _

private theorem trim_add (a b : Nat) :
    (q.advance a).trim (q.now+a+b) = q.trim (q.now+a+b) := by
  let t := q.now + a
  let u := t + b
  have le : t ≤ u := Nat.le_add_right _ _
  change (q.advance a).trim u = q.trim u
  have front := drain_add t u q.busy q.front le
  cases h : drain t q.busy q.front with
  | mk n xs =>
    rw [h] at front
    simp only at front
    cases xs with
    | cons x xs =>
      simp [advance,trim,show q.now+a = t from rfl,h,front]
    | nil =>
      have empty : drain u q.busy q.front = (n,[]) := front.symm
      have rear := drain_add t u n q.rear.reverse le
      cases k : drain t n q.rear.reverse with
      | mk m ys =>
        rw [k] at rear
        simp only at rear
        simp only [advance,trim,show q.now+a = t from rfl,h,empty,List.isEmpty_nil,
          ite_true,k,rear,List.reverse_nil]
        cases drain u n q.rear.reverse with
        | mk p zs => cases zs <;> rfl

/-- Splitting elapsed time preserves the complete queue, including the two lists. -/
theorem advance_add (a b : Nat) :
    (q.advance a).advance b = q.advance (a+b) := by
  have eq := q.trim_add a b
  rw [Nat.add_assoc] at eq
  generalize h : q.advance a = next at *
  have now : next.now = q.now+a := by subst next; rfl
  simp only [advance,now,Nat.add_assoc,eq]

theorem busy_advance (d : Nat) :
    (q.advance d).busy = total (pendingAt (q.now+d) (q.front ++ q.rear.reverse)) := by
  have h := q.trim_spec (q.now+d)
  exact h.1.trans (congrArg total h.2)

theorem busy_add (a b : Nat) :
    ((q.advance a).advance b).busy = (q.advance (a+b)).busy := by
  rw [advance_add]

theorem busy_push (n : Nat) (pos : 0 < period) (d : Nat) :
    ((q.push n pos).advance d).busy =
      (q.advance d).busy + (if d < period then n else 0) := by
  rw [busy_advance,busy_advance]
  unfold push
  split
  · subst n; simp
  · by_cases h : d < period <;>
      simp [pendingAt,total,List.filter_append,h,Nat.add_assoc]

private theorem pending_le (xs : List Batch) {a b : Nat} (le : a ≤ b) :
    total (pendingAt b xs) ≤ total (pendingAt a xs) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases hb : b < x.due
    · have ha := Nat.lt_of_le_of_lt le hb
      simp [pendingAt,total,ha,hb] at ih ⊢
      omega
    · by_cases ha : a < x.due <;> simp [pendingAt,total,ha,hb] at ih ⊢ <;> omega

theorem busy_mono {a b : Nat} (le : a ≤ b) : (q.advance b).busy ≤ (q.advance a).busy := by
  rw [busy_advance,busy_advance]
  exact pending_le _ (Nat.add_le_add_left le _)

theorem busy_zero : (q.advance 0).busy = q.busy := by
    rw [busy_advance,Nat.add_zero,pendingAt,List.filter_eq_self.mpr
      (fun x m => decide_eq_true (q.due x m).1),← q.count]

theorem busy_le (d : Nat) : (q.advance d).busy ≤ q.busy :=
  Nat.le_trans (q.busy_mono (Nat.zero_le _)) (Nat.le_of_eq q.busy_zero)

theorem finished : (q.advance period).busy = 0 := by
  rw [busy_advance,pendingAt,List.filter_eq_nil_iff.mpr]
  · rfl
  · intro x m
    simp [(q.due x m).2]

end Queue
end Parallel

/-- Uses spent together become available together after one period. -/
structure Parallel (pool : Recharge) where
  queue : Parallel.Queue pool.period
  bounded : queue.busy ≤ pool.capacity
  deriving Repr

def parallelFull (pool : Recharge) : Parallel pool := ⟨.empty _,Nat.zero_le _⟩

namespace Parallel
variable {pool : Recharge} (s : Parallel pool)

def advance (elapsed : Nat) : Parallel pool :=
  ⟨s.queue.advance elapsed,Nat.le_trans (s.queue.busy_le elapsed) s.bounded⟩

theorem advance_add (a b : Nat) :
    (s.advance a).advance b = s.advance (a+b) := by
  simp only [advance,Queue.advance_add]

def available := pool.capacity - s.queue.busy

def spend? (n : Nat) : Option (Parallel pool) :=
  if h : s.queue.busy + n ≤ pool.capacity then
    some ⟨s.queue.push n pool.positive,by rw [Queue.push_busy]; exact h⟩
  else none

theorem spend?_iff (n : Nat) : (s.spend? n).isSome ↔ n ≤ s.available := by
  have := s.bounded
  unfold spend? available
  split <;> simp <;> omega

def waitFor (n : Nat) :=
  Threshold.find? (fun d => decide (n ≤ (s.advance d).available)) pool.period

theorem waitFor_spec (n elapsed : Nat) :
    n ≤ (s.advance elapsed).available ↔ ∃ d, s.waitFor n = some d ∧ d ≤ elapsed := by
  have mono : ∀ {a b}, n ≤ (s.advance a).available → a ≤ b → n ≤ (s.advance b).available :=
    fun h le => Nat.le_trans h (Nat.sub_le_sub_left (s.queue.busy_mono le) _)
  have spec := Threshold.find_spec (fun d => decide (n ≤ (s.advance d).available))
    (fun d => n ≤ (s.advance d).available) (fun _ => by simp) mono pool.period
  unfold waitFor
  split at spec
  · rename_i h
    rw [h]
    have bad := spec pool.period (Nat.le_refl _)
    simp [advance,available,Queue.finished] at bad ⊢
    omega
  · rename_i d h
    rw [h]
    simp
    exact ⟨spec.2.2 _,mono spec.1⟩

def run (requests : List Request) := replay advance spend? available waitFor s 0 [] requests

theorem run_cons_iff (start out : Parallel pool) (r : Request) (rs : List Request) :
    start.run (r :: rs) = (out,[]) ↔
      ∃ next, (start.advance r.elapsed).spend? r.amount = some next ∧ next.run rs = (out,[]) :=
  replay_cons_iff advance spend? available waitFor start out r rs

private def peak {period : Nat} (pos : 0 < period) (q : Queue period) (prior : Nat) :
    List Request → Nat
  | [] => max prior q.busy
  | r :: rs => peak pos ((q.advance r.elapsed).push r.amount pos) (max prior q.busy) rs

private theorem peak_ge {period : Nat} (pos : 0 < period) (q : Queue period)
    (prior : Nat) (rs : List Request) : max prior q.busy ≤ peak pos q prior rs := by
  induction rs generalizing q prior with
  | nil => exact Nat.le_refl _
  | cons r rs ih => exact Nat.le_trans (Nat.le_max_left ..) (ih _ _)

/-- Peak simultaneous use count assuming all requests succeed. -/
def minimumCapacity (period : Nat) (requests : List Request) (positive : 0 < period := by decide) :=
  peak positive (.empty period) 0 requests

private theorem peak_mono {a b : Nat} (pos : 0 < a) (le : a ≤ b)
    (rs : List Request) (x : Queue a) (y : Queue b) (u v : Nat)
    (busy : ∀ d, (x.advance d).busy ≤ (y.advance d).busy) (prior : u ≤ v) :
    peak pos x u rs ≤ peak (Nat.lt_of_lt_of_le pos le) y v rs := by
  induction rs generalizing x y u v with
  | nil =>
    have h := busy 0
    rw [Queue.busy_zero,Queue.busy_zero] at h
    simp only [peak]
    omega
  | cons r rs ih =>
    rw [peak,peak]
    apply ih
    · intro d
      rw [Queue.busy_push,Queue.busy_push,Queue.busy_add,Queue.busy_add]
      have := busy (r.elapsed + d)
      split <;> split <;> omega
    · specialize busy 0
      rw [Queue.busy_zero,Queue.busy_zero] at busy
      omega

theorem minimumCapacity_mono {a b : Nat} (rs : List Request) (pos : 0 < a) (le : a ≤ b) :
    minimumCapacity a rs pos ≤ minimumCapacity b rs (Nat.lt_of_lt_of_le pos le) := by
  apply peak_mono pos le
  · intro d
    exact Nat.le_trans ((Queue.empty a).busy_le d) (Nat.zero_le _)
  · exact Nat.le_refl _

private theorem peak_lower {period : Nat} (pos : 0 < period) (rs : List Request)
    (short : duration rs < period) (q : Queue period) (prior : Nat) :
    (q.advance (duration rs)).busy + requested rs ≤ peak pos q prior rs := by
  induction rs generalizing q prior with
  | nil =>
    simp only [duration,requested,sumBy_eq,List.map_nil,List.sum_nil,Queue.busy_zero,peak,Nat.add_zero]
    exact Nat.le_max_right ..
  | cons r rs ih =>
    have dt : duration (r :: rs) = r.elapsed + duration rs := rfl
    rw [dt] at short
    have lt : duration rs < period := by omega
    specialize ih lt ((q.advance r.elapsed).push r.amount pos) (max prior q.busy)
    rw [Queue.busy_push,Queue.busy_add,ite_eq_left lt] at ih
    rw [peak,dt,show requested (r :: rs) = r.amount + requested rs from rfl,← Nat.add_assoc]
    exact ih

theorem requested_le_minimumCapacity {period : Nat} (rs : List Request)
    (short : duration rs < period) :
    requested rs ≤ minimumCapacity period rs (by omega) :=
  Nat.le_trans (Nat.le_add_left ..) (peak_lower _ rs short (.empty _) 0)

private theorem replay_ok (requests : List Request) (state : Parallel pool) (index prior : Nat)
    (rejected : List Rejection) (ok : prior ≤ pool.capacity) :
    (replay advance spend? available waitFor state index rejected requests).2 = [] ↔ rejected = [] ∧
      peak pool.positive state.queue prior requests ≤ pool.capacity := by
  induction requests generalizing state index prior rejected with
  | nil => simp [replay,peak,Nat.max_le,ok,state.bounded]
  | cons r rs ih =>
    have bound := Nat.max_le.mpr ⟨ok,state.bounded⟩
    rw [replay,peak]
    simp only [spend?,advance]
    by_cases h : (state.queue.advance r.elapsed).busy + r.amount ≤ pool.capacity
    · simp only [h, ↓reduceDIte]
      exact ih _ _ _ _ bound
    · simp only [h, ↓reduceDIte]
      rw [ih _ _ _ _ bound]
      simp only [List.cons_ne_nil,false_and,false_iff]
      intro m
      have le := Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (peak_ge ..) m.2)
      rw [Queue.push_busy] at le
      exact h le

theorem minimumCapacity_spec (p : Recharge) (requests : List Request) :
    (p.parallelFull.run requests).2 = [] ↔ minimumCapacity p.period requests p.positive ≤ p.capacity := by
  rw [run,replay_ok _ _ _ 0 _ (Nat.zero_le _),and_iff_right rfl]
  rfl

end Parallel

/-- At every future tick without spending, the outstanding parallel uses fit
within the serial work remaining, rounded up to whole uses. -/
private def Ahead (p : Parallel pool) (s : State pool) : Prop :=
  ∀ d, (p.queue.advance d).busy * pool.period < s.debt - d + pool.period

private theorem Ahead.advance {p : Parallel pool} {s : State pool} (h : Ahead p s) (a : Nat) :
    Ahead (p.advance a) (s.advance a) := by
  intro d
  simp only [Parallel.advance,State.advance,Parallel.Queue.busy_add,Nat.sub_sub]
  exact h _

private theorem Ahead.available {p : Parallel pool} {s : State pool} (h : Ahead p s) :
    s.available ≤ p.available := by
  have cap := (s.available_iff s.available).mp (Nat.le_refl _)
  have bound := h 0
  rw [Parallel.Queue.busy_zero,Nat.sub_zero] at bound
  unfold Parallel.available
  apply Nat.le_of_not_gt
  intro bad
  have le : pool.capacity + 1 ≤ p.queue.busy + s.available := by omega
  have mul := Nat.mul_le_mul_right pool.period le
  rw [Nat.succ_mul,Nat.add_mul] at mul
  omega

private theorem Ahead.spend {p : Parallel pool} {s next : State pool} (h : Ahead p s)
    {n : Nat} (ok : s.spend? n = some next) :
    ∃ out, p.spend? n = some out ∧ Ahead out next := by
  have avail := Nat.le_trans ((s.spend?_iff n).mp (by simp [ok])) h.available
  unfold State.spend? at ok
  split at ok <;> try contradiction
  cases ok
  have possible : p.queue.busy + n ≤ pool.capacity := by
    have := p.bounded
    unfold Parallel.available at avail
    omega
  unfold Parallel.spend?
  simp only [possible, ↓reduceDIte,Option.some.injEq,exists_eq_left']
  intro d
  dsimp only
  rw [Parallel.Queue.busy_push,Nat.add_mul]
  have bound := h d
  have pos := pool.positive
  split
  · by_cases le : d ≤ s.debt
    · omega
    · have zero : (p.queue.advance d).busy = 0 := by
        apply Nat.eq_zero_of_not_pos; intro ne
        have m := Nat.mul_le_mul_right pool.period ne
        rw [Nat.one_mul] at m
        omega
      rw [zero,Nat.zero_mul]
      omega
  · rw [Nat.zero_mul]
    omega

private theorem Ahead.run {p : Parallel pool} {s out : State pool} (h : Ahead p s)
    (rs : List Request) (ok : s.run rs = (out,[])) :
    ∃ final, p.run rs = (final,[]) ∧ Ahead final out := by
  induction rs generalizing s p with
  | nil =>
    change (s,([] : List Rejection)) = _ at ok
    cases ok
    exact ⟨p,rfl,h⟩
  | cons r rs ih =>
    obtain ⟨next,spent,rest⟩ := (State.run_cons_iff ..).mp ok
    obtain ⟨mid,hit,better⟩ := (h.advance r.elapsed).spend spent
    obtain ⟨final,run,good⟩ := ih better rest
    exact ⟨final,(Parallel.run_cons_iff ..).mpr ⟨mid,hit,run⟩,good⟩

/-- A trace accepted in full under serial recharge also passes under parallel
recharge. The latter has at least as many uses after any additional idle time. -/
theorem parallel_of_serial (p : Recharge) (rs : List Request) (ok : (p.full.run rs).2 = []) :
    (p.parallelFull.run rs).2 = [] ∧ ∀ d,
      ((p.full.run rs).1.advance d).available ≤
        ((p.parallelFull.run rs).1.advance d).available := by
  have start : Ahead p.parallelFull p.full := by
    intro d
    have le := p.parallelFull.queue.busy_le d
    change _ ≤ 0 at le
    rw [Nat.eq_zero_of_le_zero le,Nat.zero_mul]
    have := p.positive
    omega
  have run : p.full.run rs = ((p.full.run rs).1,[]) := Prod.ext rfl ok
  obtain ⟨out,hit,h⟩ := start.run rs run
  rw [hit]
  exact ⟨rfl,fun d => (h.advance d).available⟩

/-- After an accepted serial trace, using parallel timers from the start cannot
increase the wait for the next affordable request. -/
theorem parallel_wait_le_serial (p : Recharge) (rs : List Request)
    (ok : (p.full.run rs).2 = []) {n d : Nat}
    (wait : (p.full.run rs).1.waitFor n = some d) :
    ∃ e, (p.parallelFull.run rs).1.waitFor n = some e ∧ e ≤ d := by
  have ready := ((p.full.run rs).1.waitFor_spec n d).mpr ⟨d,wait,Nat.le_refl _⟩
  exact ((p.parallelFull.run rs).1.waitFor_spec n d).mp
    (Nat.le_trans ready ((parallel_of_serial p rs ok).2 d))

theorem parallel_minimum_le_serial (period : Nat) (rs : List Request)
    (positive : 0 < period := by decide) :
    Parallel.minimumCapacity period rs positive ≤ minimumCapacity period rs positive := by
  let p : Recharge := ⟨minimumCapacity period rs positive,period,positive⟩
  exact (Parallel.minimumCapacity_spec p rs).mp
    (parallel_of_serial p rs ((minimumCapacity_spec p rs).mpr (Nat.le_refl _))).1

end Gamelib.Recharge
