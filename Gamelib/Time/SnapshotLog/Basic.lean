/-! Store nonempty histories, replace simultaneous states and branch at a tick. -/

namespace Gamelib

/-- A nonempty history of states that take effect at their own start ticks. -/
structure SnapshotLog {S : Type} (since : S → Nat) where
  private mk ::
  latest : S
  private prior : List S
  private ordered : (latest :: prior).Pairwise (fun x y => since y < since x)

namespace SnapshotLog
variable {S : Type} {since : S → Nat} (log : SnapshotLog since)

def start (first : S) : SnapshotLog since := ⟨first,[],by simp⟩

/-- Stored states from newest to oldest, one per distinct start tick. -/
def entries := log.latest :: log.prior

theorem entries_ordered : log.entries.Pairwise (fun x y => since y < since x) :=
  log.ordered

/-- Reject rewinds. At the same tick only the final state remains observable. -/
def push? (next : S) : Option (SnapshotLog since) :=
  if h : since next < since log.latest then none
  else if eq : since next = since log.latest then
    some ⟨next,log.prior,by simpa [List.pairwise_cons,eq] using log.ordered⟩
  else some ⟨next,log.latest :: log.prior,by
    refine List.pairwise_cons.mpr ⟨?_,log.ordered⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|m
    · omega
    have := (List.pairwise_cons.mp log.ordered).1 _ m
    omega⟩

def snapshot? (tick : Nat) :=
  (log.latest :: log.prior).find? fun s => since s ≤ tick

/-- Between adjacent ticks the active frame can only change to a new arrival. -/
theorem snapshot_succ (t : Nat) :
    log.snapshot? (t+1) = log.snapshot? t ∨
      ∃ s, log.snapshot? (t+1) = some s ∧ since s = t+1 := by
  unfold snapshot?
  generalize log.latest :: log.prior = xs
  induction xs with
  | nil => exact .inl rfl
  | cons s xs ih =>
    by_cases old : since s ≤ t
    · simp [old,show since s ≤ t+1 by omega]
    by_cases new : since s = t+1
    · exact .inr ⟨s,by simp [new],new⟩
    simpa [old,show ¬since s ≤ t+1 by omega] using ih

theorem snapshot_le {t : Nat} {s : S} (hit : log.snapshot? t = some s) : since s ≤ t := by
  simpa using List.find?_some hit

theorem push_valid (next : S) :
    (log.push? next).isSome ↔ since log.latest ≤ since next := by
  unfold push?
  split <;> (try split) <;> simp <;> omega

theorem snapshot_push {next : S} {updated : SnapshotLog since}
    (ok : log.push? next = some updated) (t : Nat) :
    updated.snapshot? t = if since next ≤ t then some next else log.snapshot? t := by
  unfold push? at ok
  split at ok
  · contradiction
  split at ok <;> cases ok <;> simp [snapshot?,List.find?_cons] <;> split <;> simp_all <;> omega

theorem snapshot_eq (tick : Nat) :
    log.snapshot? tick = log.entries.find? (fun s => since s ≤ tick) := rfl

theorem entries_push {next : S} {updated : SnapshotLog since}
    (ok : log.push? next = some updated) :
    updated.entries = next :: (if since next = since log.latest then log.entries.tail else log.entries) := by
  unfold push? at ok
  split at ok
  · contradiction
  split at ok <;> cases ok <;> simp_all [entries]

/-- Apply states in input order. A rewind anywhere rejects the whole batch. -/
def extend? (states : List S) := states.foldlM push? log

theorem extend_append (xs ys : List S) :
    log.extend? (xs ++ ys) = (log.extend? xs).bind (fun updated => updated.extend? ys) := by
  simp only [extend?,List.foldlM_append]
  rfl

/-- A batch succeeds exactly when its ticks never decrease from the current tick. -/
theorem extend_valid (states : List S) :
    (log.extend? states).isSome ↔
      (since log.latest :: states.map since).Pairwise (· ≤ ·) := by
  induction states generalizing log with
  | nil => simp [extend?]
  | cons x xs ih =>
    have step : (since log.latest :: since x :: xs.map since).Pairwise (· ≤ ·) ↔
        since log.latest ≤ since x ∧ (since x :: xs.map since).Pairwise (· ≤ ·) := by
      simp only [List.pairwise_cons,List.forall_mem_cons]
      grind
    rw [List.map_cons,step]
    have valid := log.push_valid x
    change ((log.push? x).bind (fun updated => updated.extend? xs)).isSome ↔ _
    cases h : log.push? x with
    | none => simp [← valid,h]
    | some next =>
      have le := valid.mp (by simp [h])
      have eq : next.latest = x := (List.cons.inj (log.entries_push h)).1
      simp [ih,eq,le]

private theorem snapshot_drop (xs : List S) (cut t : Nat) :
    ((xs.dropWhile fun s => cut+1 ≤ since s).find? fun s => since s ≤ t) =
      xs.find? fun s => since s ≤ min cut t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    split
    · rename_i h
      simp at h
      simp [ih,show ¬since x ≤ min cut t by omega]
    · rename_i h
      simp at h
      by_cases live : since x ≤ t
      · simp [live,show since x ≤ min cut t by omega]
      simp [live,show ¬since x ≤ min cut t by omega]
      have eq : min cut t = t := by omega
      rw [eq]

/-- Restore states in strictly decreasing tick order. An empty list has no latest state. -/
def ofEntries? (xs : List S) (ok : xs.Pairwise (fun x y => since y < since x)) :
    Option (SnapshotLog since) :=
  match xs with
  | [] => none
  | x :: rest => some ⟨x,rest,ok⟩

theorem ofEntries_latest (xs : List S) (ok : xs.Pairwise (fun x y => since y < since x)) :
    (ofEntries? xs ok).map latest = xs.head? := by
  cases xs <;> rfl

theorem entries_ofEntries {xs : List S} {order : xs.Pairwise (fun x y => since y < since x)}
    {branch : SnapshotLog since} (hit : ofEntries? xs order = some branch) :
    branch.entries = xs := by
  cases xs with
  | nil => contradiction
  | cons => cases hit; rfl

/-- Keep commands through the cut tick. Fail if no state has started yet. -/
def fork? (cut : Nat) : Option (SnapshotLog since) :=
  ofEntries? (log.entries.dropWhile fun s => cut+1 ≤ since s)
    (log.entries_ordered.sublist (List.dropWhile_sublist _))

theorem ofEntries_entries : ofEntries? log.entries log.entries_ordered = some log := by
  cases log
  rfl

theorem entries_fork {cut : Nat} {branch : SnapshotLog since}
    (ok : log.fork? cut = some branch) :
    branch.entries =
      log.entries.dropWhile fun s => cut+1 ≤ since s := by
  exact entries_ofEntries ok

theorem fork_snapshot {cut : Nat} {branch : SnapshotLog since}
    (ok : log.fork? cut = some branch) (t : Nat) :
    branch.snapshot? t = log.snapshot? (min cut t) := by
  rw [snapshot_eq,log.entries_fork ok,snapshot_drop]
  rfl

theorem fork_latest (cut : Nat) :
    (log.fork? cut).map latest = log.snapshot? cut := by
  rw [fork?,snapshot_eq]
  rw [ofEntries_latest]
  generalize log.entries = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases live : since x ≤ cut
    · simp [live,show ¬cut+1 ≤ since x by omega]
    simp [live,show cut+1 ≤ since x by omega,ih]

end SnapshotLog
end Gamelib
