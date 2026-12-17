import Gamelib.Core.Foundation.Sum

namespace Gamelib

/-- Each lap requires the same ordered checkpoint list and a finish crossing. -/
structure TimeTrial (G : Type) where
  gates : List G
  laps : Nat := 1
  positive : 0 < laps := by decide

namespace TimeTrial

inductive Mark (G : Type) where
  | gate (id : G)
  | finish
  deriving Repr, DecidableEq

/-- Active ticks since the start or the previous crossing, including misses. -/
structure Crossing (G : Type) where
  ticks : Nat
  mark : Mark G
  deriving Repr, DecidableEq

structure State (G : Type) where
  pending : List (Mark G)
  current : Nat := 0
  completedRev : List Nat := []
  deriving Repr, DecidableEq

variable {G : Type} (trial : TimeTrial G)

def route : List (Mark G) :=
  (List.replicate trial.laps (trial.gates.map Mark.gate ++ [.finish])).flatten

def start : State G := ⟨trial.route, 0, []⟩

def State.next (s : State G) := s.pending.head?
def State.lapTimes (s : State G) := s.completedRev.reverse
def State.elapsed (s : State G) := s.completedRev.sum + s.current

private def State.elapsedTR (s : State G) := sumBy id s.completedRev + s.current

@[csimp] private theorem State.elapsed_fast : @State.elapsed = @State.elapsedTR := by
  funext G s
  simp [State.elapsed,State.elapsedTR]

variable [DecidableEq G]

/-- Out-of-order crossings cost time without advancing the route. -/
def State.cross (s : State G) (x : Crossing G) : State G :=
  match s.pending with
  | [] => s
  | expected :: rest =>
    let time := s.current + x.ticks
    if x.mark = expected then
      match expected with
      | .finish => ⟨rest,0,time :: s.completedRev⟩
      | .gate _ => ⟨rest,time,s.completedRev⟩
    else { s with current := time }

def State.resume (s : State G) (xs : List (Crossing G)) := xs.foldl State.cross s

def run (xs : List (Crossing G)) := trial.start.resume xs

theorem run_append (xs ys : List (Crossing G)) :
    trial.run (xs ++ ys) = (trial.run xs).resume ys := List.foldl_append

theorem State.elapsed_cross (s : State G) (x : Crossing G) :
    (s.cross x).elapsed = if s.pending = [] then s.elapsed else s.elapsed + x.ticks := by
  cases s with
  | mk pending current done =>
    cases pending with
    | nil => rfl
    | cons m rest =>
      cases m <;> simp [cross,elapsed] <;> split <;> simp <;> omega

theorem State.done_iff (s : State G) (xs : List (Crossing G)) :
    (s.resume xs).pending = [] ↔ s.pending.Sublist (xs.map Crossing.mark) := by
  induction xs generalizing s with
  | nil => simp [resume]
  | cons x xs ih =>
    change ((s.cross x).resume xs).pending = [] ↔ _
    rw [ih,List.map_cons]
    cases s with
    | mk pending current done =>
      cases pending with
      | nil => simp [cross]
      | cons m rest =>
        by_cases eq : x.mark = m
        · cases m <;> simp [cross,eq,List.cons_sublist_cons]
        · simp [cross,eq,List.sublist_cons_iff,Ne.symm eq]

theorem done_iff (xs : List (Crossing G)) :
    (trial.run xs).next = none ↔ trial.route.Sublist (xs.map Crossing.mark) := by
  simpa [run,State.next,start] using trial.start.done_iff xs

theorem frozen {xs : List (Crossing G)} (done : (trial.run xs).next = none)
    (ys : List (Crossing G)) : trial.run (xs ++ ys) = trial.run xs := by
  rw [run_append]
  have empty : (trial.run xs).pending = [] := by simpa [State.next] using done
  unfold State.resume
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons,show (trial.run xs).cross y = trial.run xs by simp [State.cross,empty]]
    exact ih

private def accounted (s : State G) :=
  s.completedRev.length + s.pending.count .finish

private theorem accounted_cross (s : State G) (x : Crossing G) :
    accounted (s.cross x) = accounted s := by
  cases s with
  | mk pending current done =>
    cases pending with
    | nil => rfl
    | cons m rest =>
      cases m <;> simp [State.cross,accounted] <;> split <;> simp <;> omega

private theorem accounted_resume (s : State G) (xs : List (Crossing G)) :
    accounted (s.resume xs) = accounted s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact (ih (s.cross x)).trans (accounted_cross s x)

theorem laps_accounted (xs : List (Crossing G)) :
    (trial.run xs).lapTimes.length + (trial.run xs).pending.count .finish = trial.laps := by
  simp only [State.lapTimes,List.length_reverse]
  change accounted (trial.start.resume xs) = _
  rw [accounted_resume]
  simp only [accounted,start,route,List.length_nil,Nat.zero_add]
  have noFinish : (trial.gates.map Mark.gate).count Mark.finish = 0 := by
    exact List.count_eq_zero_of_not_mem (by simp)
  generalize trial.laps = n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,List.count_append,noFinish,ih]

/-- The best lap and best total can come from different completed runs. -/
structure Records where
  lap : Option Nat := none
  total : Option Nat := none
  deriving Repr, DecidableEq

structure Result where
  previous : Records
  laps : List Nat
  deriving Repr, DecidableEq

def Result.total (r : Result) := r.laps.sum

private def Result.totalTR (r : Result) := sumBy id r.laps

@[csimp] private theorem Result.total_fast : Result.total = Result.totalTR := by
  funext r
  simp [Result.total,Result.totalTR]

/-- Negative means faster. A first finish has no comparison. -/
def Result.delta (r : Result) : Option Int :=
  r.previous.total.map fun old => (r.total : Int) - old

def Result.updated (r : Result) : Records where
  lap := (r.previous.lap.toList ++ r.laps).min?
  total := some (r.previous.total.elim r.total (min r.total))

theorem Result.lap_iff (r : Result) (n : Nat) :
    r.updated.lap = some n ↔
      (r.previous.lap = some n ∨ n ∈ r.laps) ∧
      (∀ t, r.previous.lap = some t → n ≤ t) ∧ (∀ t ∈ r.laps, n ≤ t) := by
  simp [updated,List.min?_eq_some_iff,or_imp,forall_and]

theorem Result.total_iff (r : Result) (n : Nat) :
    r.updated.total = some n ↔
      (n = r.total ∨ r.previous.total = some n) ∧ n ≤ r.total ∧
      (∀ t, r.previous.total = some t → n ≤ t) := by
  cases h : r.previous.total <;> simp [updated,h] <;> omega

/-- Keep the old records for comparison. Only a complete route yields a result. -/
def finish (previous : Records) (xs : List (Crossing G)) : Option Result :=
  let s := trial.run xs
  if s.pending.isEmpty then some ⟨previous,s.lapTimes⟩ else none

theorem finish_iff (previous : Records) (xs : List (Crossing G)) (r : Result) :
    trial.finish previous xs = some r ↔
    trial.route.Sublist (xs.map Crossing.mark) ∧ r = ⟨previous,(trial.run xs).lapTimes⟩ := by
  rw [← done_iff]
  simp [finish,State.next]
  grind

theorem finish_length {previous : Records} {xs : List (Crossing G)} {r : Result}
    (h : trial.finish previous xs = some r) : r.laps.length = trial.laps := by
  obtain ⟨done,rfl⟩ := (trial.finish_iff _ _ _).mp h
  rw [← done_iff,State.next,List.head?_eq_none_iff] at done
  simpa [done] using trial.laps_accounted xs

/-- A live route ends at the finish line. A completed route has no open lap. -/
def aligned (s : State G) : Prop :=
  (s.pending = [] ∧ s.current = 0) ∨ s.pending.getLast? = some .finish

theorem aligned_cross {s : State G} (h : aligned s) (x : Crossing G) :
    aligned (s.cross x) := by
  cases s with
  | mk pending current done =>
    cases pending with
    | nil => exact h
    | cons m rest =>
      cases rest with
      | nil =>
        simp [aligned] at h
        subst m
        simp [State.cross,aligned]
        split <;> simp
      | cons a tail =>
        simp [aligned] at h
        cases m <;> simp [State.cross,aligned] <;> split <;> simp [h]

omit [DecidableEq G] in
theorem aligned_start : aligned trial.start := by
  have pos := trial.positive
  unfold aligned start route
  generalize trial.laps = n at *
  cases n with
  | zero => contradiction
  | succ n => rw [List.replicate_succ']; simp [List.getLast?_append]

theorem finish_elapsed {previous : Records} {xs : List (Crossing G)} {r : Result}
    (h : trial.finish previous xs = some r) : r.total = (trial.run xs).elapsed := by
  have keep (s : State G) (ok : aligned s) (ys : List (Crossing G)) : aligned (s.resume ys) := by
    induction ys generalizing s with
    | nil => exact ok
    | cons x ys ih => exact ih _ (aligned_cross ok x)
  have final : aligned (trial.run xs) := keep _ trial.aligned_start xs
  obtain ⟨done,rfl⟩ := (trial.finish_iff _ _ _).mp h
  rw [← done_iff,State.next,List.head?_eq_none_iff] at done
  simp [aligned,done] at final
  simp [Result.total,State.lapTimes,State.elapsed,final]

end TimeTrial
end Gamelib
