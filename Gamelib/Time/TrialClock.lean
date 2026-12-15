import Gamelib.Core.History
import Gamelib.Time.PausePlan
import Gamelib.Time.TimeTrial

namespace Gamelib.TimeTrial

/-- Save both the wall timestamp and the route state between batches. -/
structure TrialClock (G : Type) where
  wall : Nat
  state : State G
  deriving Repr, DecidableEq

structure Rewind where
  previous : Nat
  received : Nat
  deriving Repr, DecidableEq

variable {G : Type} {p : PausePlan}

def beginAt (trial : TimeTrial G) (wall : Nat) : TrialClock G :=
  ⟨wall,trial.start⟩

namespace TrialClock

def result (c : TrialClock G) (previous : Records) : Option Result :=
  if c.state.pending.isEmpty then some ⟨previous,c.state.lapTimes⟩ else none

variable [DecidableEq G] (idx : p.Index)

private def advance (c : TrialClock G) (x : Timed Nat (Mark G)) : TrialClock G :=
  let dt := idx.elapsed x.atTime - idx.elapsed c.wall
  let s := c.state
  ⟨x.atTime, if idx.paused x.atTime then { s with current := s.current + dt }
    else s.cross ⟨dt,x.event⟩⟩

/-- Read wall timestamps in input order. Ignore marks during pauses, but keep
active time leading up to them. Stop reading at the first valid finish. -/
def read (c : TrialClock G) (log : Timeline Nat (Mark G)) : Except Rewind (TrialClock G) :=
  match log with
  | [] => .ok c
  | x :: xs =>
    if c.state.pending.isEmpty then .ok c
    else if x.atTime < c.wall then .error ⟨c.wall,x.atTime⟩
    else read (advance idx c x) xs

theorem frozen (c : TrialClock G) (done : c.state.pending = []) (xs : Timeline Nat (Mark G)) :
    c.read idx xs = .ok c := by
  cases xs <;> simp [read,done]

theorem read_append (c : TrialClock G) (xs ys : Timeline Nat (Mark G)) :
    c.read idx (xs ++ ys) = (c.read idx xs).bind (fun d => d.read idx ys) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    by_cases done : c.state.pending = []
    · rw [frozen idx c done,frozen idx c done]
      exact (frozen idx c done ys).symm
    simp only [List.cons_append,read,List.isEmpty_iff,done,ite_false]
    split
    · rfl
    · exact ih _

private theorem elapsed_advance (c : TrialClock G) (x : Timed Nat (Mark G))
    (live : c.state.pending ≠ []) (ordered : c.wall ≤ x.atTime) :
    (advance idx c x).state.elapsed + p.elapsed c.wall =
      c.state.elapsed + p.elapsed x.atTime := by
  have mono : p.elapsed c.wall ≤ p.elapsed x.atTime :=
    (p.due_le_iff _ _).mp (Nat.le_trans ((p.due_le_iff _ _).mpr (Nat.le_refl _)) ordered)
  simp only [advance,idx.elapsed_eq]
  split
  · simp only [State.elapsed]; omega
  · rw [State.elapsed_cross,ite_eq_right live]
    simp only
    omega

/-- Elapsed time advances by the unpaused portion of the consumed interval. -/
theorem elapsed {c d : TrialClock G} {xs : Timeline Nat (Mark G)}
    (h : c.read idx xs = .ok d) :
    d.state.elapsed + p.elapsed c.wall = c.state.elapsed + p.elapsed d.wall := by
  induction xs generalizing c with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [read] at h
    split at h
    · cases h; rfl
    · rename_i live
      split at h
      · contradiction
      · rename_i ordered
        have step := elapsed_advance idx c x (by simpa using live) (by omega)
        specialize ih h
        change _ + p.elapsed x.atTime = _ at ih
        omega

/-- Exactly the unpaused marks count toward the required sequence. -/
theorem done_iff {c d : TrialClock G} {xs : Timeline Nat (Mark G)}
    (h : c.read idx xs = .ok d) :
    d.state.pending = [] ↔
      c.state.pending.Sublist ((xs.filter fun x => !p.paused x.atTime).map Timed.event) := by
  induction xs generalizing c with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [read] at h
    split at h
    · rename_i done
      cases h
      simp at done
      simp [done]
    · rename_i live
      split at h
      · contradiction
      rw [ih h]
      cases pause : p.paused x.atTime with
      | true => simp [advance,pause]
      | false =>
        cases head : c.state.pending with
        | nil => simp [head] at live
        | cons m rest =>
          by_cases eq : x.event = m
          · cases m <;> simp [advance,pause,State.cross,head,eq,List.cons_sublist_cons]
          · simp [advance,pause,State.cross,head,eq,Ne.symm eq,List.sublist_cons_iff]

theorem aligned_read {c d : TrialClock G} {xs : Timeline Nat (Mark G)}
    (ok : aligned c.state) (h : c.read idx xs = .ok d) : aligned d.state := by
  induction xs generalizing c with
  | nil => cases h; exact ok
  | cons x xs ih =>
    rw [read] at h
    split at h
    · cases h; exact ok
    · rename_i live
      split at h <;> try contradiction
      refine ih ?_ h
      simp only [advance]
      split
      · simp at live
        simp [aligned,live] at ok ⊢
        exact ok
      · exact aligned_cross ok _

/-- A saved total counts active ticks from the start up to the first valid finish. -/
theorem result_total {trial : TimeTrial G} {start : Nat} {xs : Timeline Nat (Mark G)}
    {d : TrialClock G} {previous : Records} {r : Result}
    (h : (trial.beginAt start).read idx xs = .ok d) (save : d.result previous = some r) :
    r.total = p.elapsed d.wall - p.elapsed start := by
  have final := aligned_read idx trial.aligned_start h
  have time := elapsed idx h
  simp [beginAt,TimeTrial.start,State.elapsed] at time
  unfold result at save
  split at save
  · rename_i done
    cases save
    simp at done
    simp [aligned,done] at final
    simp [Result.total,State.lapTimes]
    omega
  · contradiction

/-- Remaining marks are always a suffix of the route at the last checkpoint. -/
theorem pending_suffix {c d : TrialClock G} {xs : Timeline Nat (Mark G)}
    (h : c.read idx xs = .ok d) : d.state.pending.IsSuffix c.state.pending := by
  induction xs generalizing c with
  | nil => cases h; exact List.suffix_refl _
  | cons x xs ih =>
    rw [read] at h
    split at h
    · cases h; exact List.suffix_refl _
    split at h <;> try contradiction
    apply (ih h).trans
    simp only [advance]
    split
    · exact List.suffix_refl _
    simp only [State.cross]
    split
    · exact List.suffix_refl _
    · rename_i m rest head
      split
      · rw [head]
        split <;> exact List.suffix_cons _ _
      · exact List.suffix_refl _

/-- Store the number of remaining marks instead of repeating the course. -/
structure Snapshot where
  wall : Nat
  remaining : Nat
  current : Nat
  laps : List Nat
  deriving Repr, DecidableEq

def snapshot (c : TrialClock G) : Snapshot :=
  ⟨c.wall,c.state.pending.length,c.state.current,c.state.lapTimes⟩

omit [DecidableEq G] in
private theorem recover_pending {pending route : List (Mark G)} (h : pending.IsSuffix route) :
    route.drop (route.length - pending.length) = pending := by
  obtain ⟨pre,rfl⟩ := h
  simp

/-- For a fixed starting clock, the snapshot distinguishes all reachable states. -/
theorem snapshot_injective {start a b : TrialClock G} {xs ys : Timeline Nat (Mark G)}
    (left : start.read idx xs = .ok a) (right : start.read idx ys = .ok b)
    (same : a.snapshot = b.snapshot) : a = b := by
  have la := recover_pending (pending_suffix idx left)
  have lb := recover_pending (pending_suffix idx right)
  simp only [snapshot,Snapshot.mk.injEq,State.lapTimes,List.reverse_inj] at same
  rw [same.2.1,lb] at la
  cases a with
  | mk wa sa =>
    cases b with
    | mk wb sb =>
      cases sa
      cases sb
      simp_all

inductive LoadFault where
  | rewind (error : Rewind)
  | wall (expected actual : Nat)
  | remaining (expected actual : Nat)
  | current (expected actual : Nat)
  | lap (diff : TraceDiff Nat)
  deriving Repr, DecidableEq

def Snapshot.difference (expected actual : Snapshot) : Option LoadFault :=
  if expected.wall ≠ actual.wall then some (.wall expected.wall actual.wall)
  else if expected.remaining ≠ actual.remaining then some (.remaining expected.remaining actual.remaining)
  else if expected.current ≠ actual.current then some (.current expected.current actual.current)
  else (TraceDiff.find expected.laps actual.laps).map LoadFault.lap

theorem Snapshot.difference_none (expected actual : Snapshot) :
    expected.difference actual = none ↔ expected = actual := by
  cases expected
  cases actual
  simp only [difference,Snapshot.mk.injEq]
  split <;> try grind
  split <;> try grind
  split <;> try grind
  rw [Option.map_eq_none_iff,TraceDiff.find_none_iff]
  grind

/-- Check the snapshot against a trusted starting clock, pause plan and log.
Return the replayed state so the save cannot supply its own route. -/
def restore (start : TrialClock G) (xs : Timeline Nat (Mark G)) (saved : Snapshot) :
    Except LoadFault (TrialClock G) :=
  match start.read idx xs with
  | .error e => .error (.rewind e)
  | .ok expected =>
    match expected.snapshot.difference saved with
    | some issue => .error issue
    | none => .ok expected

theorem restore_iff (start : TrialClock G) (xs : Timeline Nat (Mark G))
    (saved : Snapshot) (c : TrialClock G) :
    start.restore idx xs saved = .ok c ↔ start.read idx xs = .ok c ∧ c.snapshot = saved := by
  unfold restore
  cases start.read idx xs with
  | error e => simp
  | ok expected =>
    cases h : expected.snapshot.difference saved with
    | none =>
      have eq := (Snapshot.difference_none _ _).mp h
      simp
      grind
    | some issue =>
      have ne : expected.snapshot ≠ saved := by
        rw [Ne,← Snapshot.difference_none,h]
        simp
      simp
      grind

theorem restore_resume {start c : TrialClock G} {xs : Timeline Nat (Mark G)} {saved : Snapshot}
    (ok : start.restore idx xs saved = .ok c) (ys : Timeline Nat (Mark G)) :
    c.read idx ys = start.read idx (xs ++ ys) := by
  rw [read_append,((restore_iff idx _ _ _ _).mp ok).1]
  rfl

end TrialClock
end Gamelib.TimeTrial
