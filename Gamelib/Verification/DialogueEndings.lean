import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Dialogue
import Gamelib.Verification.Recovery.Analysis

namespace Gamelib.Dialogue

/-- A menu error takes priority over any claims about endings. -/
inductive Completion (A : Type) where
  | menu (path : List (Input A))
  | trapped (path : List (Input A))
  | loop (setup cycle escape : List (Input A))
  | bounded (shortest longest : List (Input A))
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

namespace Script

variable {N S A P K R E : Type} [DecidableEq A]
  (d : Script N S A P K R E) (actions : List A)

def finished (s : N × S) := (d.ending? s.1).isSome

def EndsFrom (s : N × S) (path : List (Input A)) : Prop :=
  ∃ c, d.system.runFrom s path = some c ∧ d.finished c.state

/-- Every playable prefix has a continuation to an ending. -/
def CanFinish : Prop :=
  ∀ path c, d.system.replay path = some c → ∃ rest, d.EndsFrom c.state rest

def CompletionSpec : Completion A → Prop
  | .menu path => d.HasProblem actions path
  | .trapped path => ∃ c, d.system.replay path = some c ∧ ∀ rest, ¬ d.EndsFrom c.state rest
  | .loop setup cycle escape =>
    d.CanFinish ∧ cycle ≠ [] ∧ ∃ c, d.system.replay setup = some c ∧
      d.system.endpoint c.state cycle = some c.state ∧ d.EndsFrom c.state escape
  | .bounded shortest longest =>
    d.CanFinish ∧ d.EndsFrom d.system.initial shortest ∧ d.EndsFrom d.system.initial longest ∧
      (∀ xs, d.EndsFrom d.system.initial xs → shortest.length ≤ xs.length) ∧
      ∀ xs c, d.system.replay xs = some c →
        xs.length ≤ longest.length ∧ (xs.length = longest.length → d.finished c.state)
  | .cutoff | .invalidCertificate => True

variable [BEq N] [Hashable N] [BEq S] [Hashable S]

private abbrev Dist (N S : Type) [BEq N] [Hashable N] [BEq S] [Hashable S] :=
  Std.HashMap (N × S) Nat

-- Remove endings first. A predecessor becomes ready after its last outgoing
-- edge reaches a ranked state. Store a shared suffix for the longest route.
private def ranks (dist : Dist N S) : Dist N S × Std.HashMap (N × S) (List (Input A)) := Id.run do
  let mut incoming : Std.HashMap (N × S) (List (N × S)) := ∅
  let mut pending : Dist N S := ∅
  let mut rank : Dist N S := ∅
  let mut paths : Std.HashMap (N × S) (List (Input A)) := ∅
  let mut layer := #[]
  for (s,_) in dist.toList do
    if d.finished s then
      layer := layer.push s
      rank := rank.insert s 0
      paths := paths.insert s []
    else
      let mut count := 0
      for i in inputs actions do
        if let some c := d.step s i then
          incoming := incoming.insert c.state (s :: incoming.getD c.state [])
          count := count+1
      pending := pending.insert s count
  for depth in [:dist.size] do
    if layer.isEmpty then break
    let mut next := #[]
    for t in layer do
      for s in incoming.getD t [] do
        let left := pending.getD s 0 - 1
        pending := pending.insert s left
        if left == 0 then
          for i in inputs actions do
            if let some c := d.step s i then
              if rank[c.state]? == some depth then
                rank := rank.insert s (depth+1)
                paths := paths.insert s (i :: paths.getD c.state [])
                next := next.push s
                break
    layer := next
  return (rank,paths)

private def checkRank (rank : Dist N S) :=
  rank.toList.all fun (s,k) =>
    (k != 0 || d.finished s) && (inputs actions).all fun i =>
      (d.step s i).all fun c => rank[c.state]?.any (· < k)

-- Unranked states can follow unranked successors until a state repeats.
private def findLoop (dist rank : Dist N S) : Option (List (Input A) × List (Input A)) := Id.run do
  let mut seen : Dist N S := ∅
  let mut path := #[]
  let mut s := d.system.initial
  for _ in [:dist.size+1] do
    if let some k := seen[s]? then
      return some (path.toList.take k,path.toList.drop k)
    seen := seen.insert s path.size
    for i in inputs actions do
      if let some c := d.step s i then
        if !rank.contains c.state then
          path := path.push i
          s := c.state
          break
  return none

private def classify (dist : Dist N S) : Completion A := Id.run do
  let (rank,paths) := d.ranks actions dist
  let start := d.system.initial
  if let some longest := paths[start]? then
    let some shortest := d.system.recoveryPath (inputs actions) dist start | return .invalidCertificate
    if rank[start]? == some longest.length && d.checkRank actions rank &&
        (d.system.endpoint start longest).any d.finished then
      return .bounded shortest longest
  else
    let some (setup,cycle) := d.findLoop actions dist rank | return .invalidCertificate
    let some s := d.system.endpoint start setup | return .invalidCertificate
    let some escape := d.system.recoveryPath (inputs actions) dist s | return .invalidCertificate
    if !cycle.isEmpty && d.system.endpoint s cycle == some s &&
        (d.system.endpoint s escape).any d.finished then
      return .loop setup cycle escape
  return .invalidCertificate

/-- Check menu coverage, recoverability and termination in that order.
The depth limit applies to discovering states, not to the longest conversation. -/
def completion (limit : Nat) : Completion A :=
  match d.audit actions limit with
  | .found path => .menu path
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate
  | .unreachable =>
    match d.system.recovery (inputs actions) limit d.finished with
    | .safe dist => d.classify actions dist
    | .trapped path => .trapped path
    | .cutoff => .cutoff
    | .invalidCertificate => .invalidCertificate

variable [LawfulBEq N] [LawfulBEq S] {limit : Nat} {dist : Dist N S}

private theorem covered (auditOk : d.audit actions limit = .unreachable)
    {s : N × S} (reach : d.system.Reachable s) {path : List (Input A)} {c : Change (N × S) E}
    (run : d.system.runFrom s path = some c) : ∀ i ∈ path, i ∈ inputs actions := by
  apply d.system.run_covered _ reach run
  intro t seen
  exact d.step_covered actions t ((d.problem_none actions t).mpr
    (d.audit_unreachable actions auditOk seen))

private theorem rank_bound {rank : Dist N S} (checked : d.checkRank actions rank)
    {s : N × S} {k : Nat} (known : rank[s]? = some k)
    {xs : List (Input A)} (allowed : ∀ i ∈ xs, i ∈ inputs actions)
    {c : Change (N × S) E} (run : d.system.runFrom s xs = some c) :
    xs.length ≤ k ∧ (xs.length = k → d.finished c.state) := by
  induction xs generalizing s k c with
  | nil =>
    simp [System.runFrom] at run
    subst c
    have row := List.all_eq_true.mp checked (s,k) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr known)
    simp at row ⊢
    grind
  | cons a rest ih =>
    cases step : d.system.step s a with
    | none => simp [System.runFrom,step] at run
    | some next =>
      cases tail : d.system.runFrom next.state rest with
      | none => simp [System.runFrom,step,tail] at run
      | some last =>
        simp [System.runFrom,step,tail] at run
        subst c
        have row := List.all_eq_true.mp checked (s,k) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr known)
        have edge := List.all_eq_true.mp (Bool.and_eq_true_iff.mp row).2 a (allowed a (by simp))
        change d.step s a = some next at step
        obtain ⟨n,hit,lt⟩ : ∃ n, rank[next.state]? = some n ∧ n < k := by
          simpa [step,Option.any_eq_true] using edge
        obtain ⟨le,done⟩ := ih hit (List.forall_mem_cons.mp allowed).2 tail
        simp only [List.length_cons]
        exact ⟨by omega,fun eq => done (by omega)⟩

private theorem safe (auditOk : d.audit actions limit = .unreachable)
    (check : d.system.checkRecovery (inputs actions) d.finished dist) : d.CanFinish := by
  intro path c run
  obtain ⟨_,hit⟩ := d.system.recovery_replay check (d.covered actions auditOk .start run) run
  obtain ⟨xs,_,_,ends⟩ := d.system.recovery_witness check hit
  exact ⟨xs,ends⟩

private theorem classify_spec (auditOk : d.audit actions limit = .unreachable)
    (check : d.system.checkRecovery (inputs actions) d.finished dist) :
    d.CompletionSpec actions (d.classify actions dist) := by
  have can := d.safe actions auditOk check
  unfold classify
  dsimp only [Id.run]
  split
  · rename_i longest _
    split
    · rename_i shortest found
      split
      · rename_i valid
        simp only [Bool.and_eq_true,beq_iff_eq] at valid
        obtain ⟨⟨known,ranked⟩,endOk⟩ := valid
        obtain ⟨_,start⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp check).1
        obtain ⟨xs,res,len,_,ends⟩ := d.system.recoveryPath_spec check start
        rw [found] at res
        cases res
        refine ⟨can,ends,?_,?_,?_⟩
        · simpa only [EndsFrom,System.endpoint_eq,Option.any_map,Function.comp_def,Option.any_eq_true] using endOk
        · rintro path ⟨c,run,goal⟩
          obtain ⟨_,_,_,best⟩ := d.system.recovery_distance check start
            (d.covered actions auditOk .start run) run
          rw [len]; exact best goal
        · intro path c run
          exact d.rank_bound actions ranked known (d.covered actions auditOk .start run) run
      · trivial
    · trivial
  · split
    · split
      · rename_i s setupRun
        split
        · split
          · rename_i valid
            simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,beq_iff_eq] at valid
            obtain ⟨⟨nonempty,cycle⟩,ends⟩ := valid
            rw [System.endpoint_eq,Option.map_eq_some_iff] at setupRun
            obtain ⟨c,run,rfl⟩ := setupRun
            refine ⟨can,nonempty,c,run,cycle,?_⟩
            simpa only [EndsFrom,System.endpoint_eq,Option.any_map,Function.comp_def,Option.any_eq_true] using ends
          · trivial
        · trivial
      · trivial
    · trivial

theorem completion_spec (limit : Nat) :
    d.CompletionSpec actions (d.completion actions limit) := by
  have audit := d.audit_spec actions limit
  unfold completion
  cases eq : d.audit actions limit <;> rw [eq] at audit
  case found => exact audit.1
  case cutoff => trivial
  case invalidCertificate => trivial
  case unreachable =>
    have recov := d.system.recovery_sound (inputs actions) limit d.finished
    cases h : d.system.recovery (inputs actions) limit d.finished <;> rw [h] at recov
    case safe => exact d.classify_spec actions eq recov
    case trapped =>
      obtain ⟨_,_,c,run,trap⟩ := recov
      refine ⟨c,run,?_⟩
      rintro rest ⟨last,tail,goal⟩
      have seen := d.system.run_reachable .start run
      have miss := trap rest (d.covered actions eq seen tail) last tail
      simp [miss] at goal
    case cutoff => trivial
    case invalidCertificate => trivial

/-- Repeat the reported cycle any number of times, then take the exit. -/
theorem loop_ends {setup cycle escape : List (Input A)}
    (result : d.completion actions limit = .loop setup cycle escape) (count : Nat) :
    d.EndsFrom d.system.initial (setup ++ (List.replicate count cycle).flatten ++ escape) := by
  have spec := d.completion_spec actions limit
  rw [result] at spec
  obtain ⟨_,_,c,run,back,exitPath⟩ := spec
  rw [System.endpoint_eq,Option.map_eq_some_iff] at back
  obtain ⟨turn,step,same⟩ := back
  have laps : d.EndsFrom c.state ((List.replicate count cycle).flatten ++ escape) := by
    induction count with
    | zero => exact exitPath
    | succ k ih =>
      obtain ⟨last,tail,done⟩ := ih
      refine ⟨⟨last.state,turn.signals ++ last.signals⟩,?_,done⟩
      rw [List.replicate_succ,List.flatten_cons,List.append_assoc,System.run_append]
      simp [step,same,tail]
  obtain ⟨last,tail,done⟩ := laps
  refine ⟨⟨last.state,c.signals ++ last.signals⟩,?_,done⟩
  unfold System.replay at run
  rw [List.append_assoc,System.run_append]
  simp [run,tail]


end Script

/-- Access to an ending selected by its result and final game state. -/
inductive EndingAccess (A : Type) where
  | menu (path : List (Input A))
  | impossible
  | lost (path alternative : List (Input A))
  | available (shortest : List (Input A))
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

namespace Script

variable {N S A P K R E : Type} [DecidableEq A]
  (d : Script N S A P K R E) (actions : List A) (accept : R → S → Bool)

def matchesEnding (s : N × S) := (d.ending? s.1).any fun r => accept r s.2

def MatchesFrom (s : N × S) (path : List (Input A)) : Prop :=
  ∃ c, d.system.runFrom s path = some c ∧ d.matchesEnding accept c.state

def ShortestEnding (s : N × S) (path : List (Input A)) : Prop :=
  d.MatchesFrom accept s path ∧ ∀ xs, d.MatchesFrom accept s xs → path.length ≤ xs.length

def AccessSpec : EndingAccess A → Prop
  | .menu path => d.HasProblem actions path
  | .impossible => ∀ xs, ¬ d.MatchesFrom accept d.system.initial xs
  | .lost path alternative =>
    path ≠ [] ∧ (∃ c, d.system.replay path = some c ∧ ∀ xs, ¬ d.MatchesFrom accept c.state xs) ∧
      ∃ prev, d.system.replay path.dropLast = some prev ∧ d.ShortestEnding accept prev.state alternative
  | .available shortest => d.ShortestEnding accept d.system.initial shortest ∧
      ∀ path c, d.system.replay path = some c → ∃ rest, d.MatchesFrom accept c.state rest
  | .cutoff | .invalidCertificate => True

variable [BEq N] [Hashable N] [BEq S] [Hashable S]

/-- The final input of a lost path closes the route. Replay the alternative
from the preceding state. A shortcut from the opening can make the alternative
longer than the exploration depth, so use the state count for that search. -/
def endingAccess (limit : Nat) : EndingAccess A :=
  match d.audit actions limit with
  | .found path => .menu path
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate
  | .unreachable =>
    match d.system.recovery (inputs actions) limit (d.matchesEnding accept) with
    | .safe dist =>
      match d.system.recoveryPath (inputs actions) dist d.system.initial with
      | some shortest => .available shortest
      | none => .invalidCertificate
    | .trapped path =>
      if path.isEmpty then .impossible
      else
        match d.system.replay path.dropLast with
        | none => .invalidCertificate
        | some prev =>
          let size := (d.system.explore (inputs actions) limit).paths.size
          match ({d.system with initial := prev.state}).findRoute (inputs actions) size
              (d.matchesEnding accept) with
          | .found alternative => .lost path alternative
          | _ => .invalidCertificate
    | .cutoff => .cutoff
    | .invalidCertificate => .invalidCertificate

variable [LawfulBEq N] [LawfulBEq S]

theorem endingAccess_spec (limit : Nat) :
    d.AccessSpec actions accept (d.endingAccess actions accept limit) := by
  have audit := d.audit_spec actions limit
  unfold endingAccess
  cases eq : d.audit actions limit <;> rw [eq] at audit
  case found => exact audit.1
  case cutoff => trivial
  case invalidCertificate => trivial
  case unreachable =>
    have recov := d.system.recovery_sound (inputs actions) limit (d.matchesEnding accept)
    cases h : d.system.recovery (inputs actions) limit (d.matchesEnding accept) <;> rw [h] at recov
    case cutoff => trivial
    case invalidCertificate => trivial
    case safe dist =>
      obtain ⟨_,start⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp recov).1
      obtain ⟨xs,res,len,_,ends⟩ := d.system.recoveryPath_spec recov start
      simp only [res]
      refine ⟨⟨ends,?_⟩,?_⟩
      · rintro path ⟨c,run,goal⟩
        obtain ⟨_,_,_,best⟩ := d.system.recovery_distance recov start
          (d.covered actions eq .start run) run
        rw [len]
        exact best goal
      · intro path c run
        obtain ⟨_,hit⟩ := d.system.recovery_replay recov (d.covered actions eq .start run) run
        obtain ⟨rest,_,_,done⟩ := d.system.recovery_witness recov hit
        exact ⟨rest,done⟩
    case trapped path =>
      obtain ⟨_,_,c,run,trap⟩ := recov
      have lost : ∀ xs, ¬ d.MatchesFrom accept c.state xs := by
        rintro xs ⟨last,tail,goal⟩
        have seen := d.system.run_reachable .start run
        have miss := trap xs (d.covered actions eq seen tail) last tail
        simp [miss] at goal
      simp only
      split
      · rename_i empty
        simp at empty
        subst path
        simp [System.replay,System.runFrom] at run
        subst c
        exact lost
      · rename_i ne
        split
        · trivial
        · rename_i prev before
          split
          · rename_i alt found
            have route := System.findRoute_sound _ found
            refine ⟨by simpa using ne,⟨c,run,lost⟩,prev,before,?_,?_⟩
            · simpa only [System.replay_from,MatchesFrom] using route.1.2
            · rintro xs ⟨last,tail,done⟩
              apply route.2.2 xs
              exact ⟨d.covered actions eq (d.system.run_reachable .start before) tail,
                last,by simpa only [System.replay_from] using tail,done⟩
          · trivial

/-- Replacing the last input reaches the requested ending from the opening.
No extension of the original path reaches it. -/
theorem lost_alternative {limit : Nat} {path alternative : List (Input A)}
    (result : d.endingAccess actions accept limit = .lost path alternative) :
    d.MatchesFrom accept d.system.initial (path.dropLast ++ alternative) ∧
      ∀ rest, ¬ d.MatchesFrom accept d.system.initial (path ++ rest) := by
  have spec := d.endingAccess_spec actions accept limit
  rw [result] at spec
  obtain ⟨_,⟨c,run,lost⟩,prev,before,⟨last,tail,done⟩,_⟩ := spec
  unfold System.replay at before run
  constructor
  · exact ⟨⟨last.state,prev.signals ++ last.signals⟩,
      by simp [System.run_append,before,tail],done⟩
  · rintro rest ⟨out,replay,goal⟩
    cases h : d.system.runFrom c.state rest with
    | none => simp [System.run_append,run,h] at replay
    | some final =>
      simp [System.run_append,run,h] at replay
      subst out
      exact lost rest ⟨final,h,goal⟩

end Script
end Gamelib.Dialogue
