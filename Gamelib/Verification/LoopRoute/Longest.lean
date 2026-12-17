import Gamelib.Verification.LoopRoute.Basic
import Gamelib.Verification.Reachability.Explore

/-! Bound consecutive qualifying inputs or return a repeatable loop. -/

namespace Gamelib

inductive RunResult (A : Type) where
  | longest (setup run : List A)
  | unbounded (setup loop : List A)
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

namespace System
variable {S A E : Type} (m : System S A E) (keep : S → A → Change S E → Bool)

def RunSpec (actions : List A) : RunResult A → Prop
  | .longest setup run => m.HasRun keep actions setup run ∧
      ∀ xs ys, m.HasRun keep actions xs ys → ys.length ≤ run.length
  | .unbounded setup loop => m.Loops keep actions setup loop
  | .cutoff | .invalidCertificate => True

variable [DecidableEq S] [Hashable S] (actions : List A)

private def checkRanks (rank : Std.HashMap S Nat) (bound : Nat) :=
  rank[m.initial]?.isSome && rank.toList.all fun (s,d) =>
    d ≤ bound && actions.all fun a => (m.step s a).all fun c =>
      rank[c.state]?.any fun k => !keep s a c || k < d

private theorem ranks_bound {rank : Std.HashMap S Nat} {bound : Nat}
    (ok : m.checkRanks keep actions rank bound) {xs ys : List A}
    (hit : m.HasRun keep actions xs ys) : ys.length ≤ bound := by
  obtain ⟨allowed,s,t,start,finish⟩ := hit
  obtain ⟨initial,rows⟩ := Bool.and_eq_true_iff.mp ok
  have row (u : S) (d : Nat) (h : rank[u]? = some d) :
      d ≤ bound ∧ ∀ a ∈ actions, ∀ c, m.step u a = some c →
        ∃ k, rank[c.state]? = some k ∧ (keep u a c → k < d) := by
    have line := List.all_eq_true.mp rows (u,d) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at line
    refine ⟨line.1,?_⟩
    intro a mem c step
    have := line.2 a mem
    cases r : rank[c.state]? <;> cases test : keep u a c <;> simp [step,test,r] at this ⊢ <;> assumption
  have covered (u : S) (d : Nat) (h : rank[u]? = some d) (path : List A)
      (keys : ∀ a ∈ path, a ∈ actions) (run : m.endpoint u path = some s) :
      ∃ n, rank[s]? = some n := by
    induction path generalizing u d with
    | nil => simp [endpoint] at run; subst u; exact ⟨_,h⟩
    | cons a rest ih =>
      cases step : m.step u a with
      | none => simp [endpoint,step] at run
      | some c =>
        obtain ⟨k,next,_⟩ := (row u d h).2 a (keys _ (by simp)) c step
        exact ih _ k next (fun b hb => keys _ (by simp [hb])) (by simpa [endpoint,step] using run)
  have desc (u : S) (d : Nat) (h : rank[u]? = some d) (path : List A)
      (keys : ∀ a ∈ path, a ∈ actions) (run : (m.loopSteps keep).endpoint u path = some t) :
      path.length ≤ d := by
    induction path generalizing u d with
    | nil => simp
    | cons a rest ih =>
      cases step : m.step u a with
      | none => simp [endpoint,loopSteps,step] at run
      | some c =>
        obtain ⟨k,next,lt⟩ := (row u d h).2 a (keys _ (by simp)) c step
        cases test : keep u a c with
        | false => simp [endpoint,loopSteps,step,Option.filter,test] at run
        | true =>
          have le := ih _ k next (fun b hb => keys _ (by simp [hb]))
            (by simpa [endpoint,loopSteps,step,Option.filter,test] using run)
          exact Nat.le_trans (Nat.succ_le_succ le) (lt test)
  obtain ⟨d,first⟩ := Option.isSome_iff_exists.mp initial
  obtain ⟨n,seen⟩ := covered _ d first xs (fun a ha => allowed _ (by simp [ha])) start
  exact Nat.le_trans (desc _ n seen ys (fun a ha => allowed _ (by simp [ha])) finish) (row s n seen).1

-- Rank sinks first. The last successor removed gives a longest suffix.
private def rankRuns (states : List S) :
    Std.HashMap S Nat × Std.HashMap S (List A) × S := Id.run do
  let mut incoming : Std.HashMap S (List (S × A)) := ∅
  let mut pending : Std.HashMap S Nat := ∅
  let mut rank : Std.HashMap S Nat := ∅
  let mut paths : Std.HashMap S (List A) := ∅
  let mut queue := #[]
  let mut best := m.initial
  for s in states do
    let mut count := 0
    for a in actions do
      if let some c := (m.loopSteps keep).step s a then
        incoming := incoming.insert c.state ((s,a) :: incoming.getD c.state [])
        count := count + 1
    if count == 0 then
      queue := queue.push s
      rank := rank.insert s 0
    else pending := pending.insert s count
  for i in [:states.length] do
    let some t := queue[i]? | break
    for (s,a) in incoming.getD t [] do
      let left := pending.getD s 0 - 1
      pending := pending.insert s left
      if left == 0 then
        best := s
        rank := rank.insert s (rank.getD t 0 + 1)
        paths := paths.insert s (a :: paths.getD t [])
        queue := queue.push s
  return (rank,paths,best)

-- An unranked state has an unranked successor. Follow those steps until
-- a state repeats, then replay the candidate independently.
private def traceCycle (rank : Std.HashMap S Nat) (start : S) (limit : Nat) :
    Option (List A × List A) := Id.run do
  let mut seen : Std.HashMap S Nat := ∅
  let mut path := #[]
  let mut s := start
  for _ in [:limit+1] do
    if let some i := seen[s]? then return some (path.toList.take i,path.toList.drop i)
    seen := seen.insert s path.size
    for a in actions do
      if let some c := (m.loopSteps keep).step s a then
        if !rank.contains c.state then
          path := path.push a
          s := c.state
          break
  return none

variable [DecidableEq A]

private def verifyRun (rank : Std.HashMap S Nat) (setup run : List A) (cycle : Bool) :
    RunResult A :=
  if cycle then
    if m.checkLoop keep actions setup run then .unbounded setup run else .invalidCertificate
  else if m.checkRun keep actions setup run && m.checkRanks keep actions rank run.length then
    .longest setup run
  else .invalidCertificate

private theorem verifyRun_sound (rank : Std.HashMap S Nat) (setup run : List A) (cycle : Bool) :
    m.RunSpec keep actions (m.verifyRun keep actions rank setup run cycle) := by
  unfold verifyRun
  split
  · split
    · exact (m.checkLoop_iff keep actions setup run).mp (by assumption)
    · trivial
  · split
    · rename_i ok
      obtain ⟨valid,checked⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨(m.checkRun_iff keep actions setup run).mp valid,fun _ _ => m.ranks_bound keep actions checked⟩
    · trivial

/-- Maximize the number of consecutive qualifying inputs after any setup.
The depth limit applies to state discovery. A cycle inside the discovered
region proves unboundedness even when other branches remain unexplored. -/
def longestRun (limit : Nat) : RunResult A :=
  let reached := m.explore actions limit
  let states := reached.paths.keys
  -- Ignore exits only while locating cycles. Verify every candidate
  -- against the original system and predicate.
  let inside := fun s a c => (reached.complete || reached.paths.contains c.state) && keep s a c
  let (rank,paths,best) := m.rankRuns inside actions states
  match states.find? (fun s => !rank.contains s) with
  | none =>
    if reached.complete then
      m.verifyRun keep actions rank (reached.paths.getD best []).reverse (paths.getD best []) false
    else .cutoff
  | some s =>
    match m.traceCycle inside actions rank s states.length with
    | none => .invalidCertificate
    | some (prefixPath,loop) => m.verifyRun keep actions rank
        ((reached.paths.getD s []).reverse ++ prefixPath) loop true

theorem longestRun_sound (limit : Nat) :
    m.RunSpec keep actions (m.longestRun keep actions limit) := by
  simp only [longestRun]
  split
  · split
    · apply verifyRun_sound
    · trivial
  · split
    · trivial
    · apply verifyRun_sound

end System
end Gamelib
