import Std.Data.HashMap
import Gamelib.Simulation.Dynamics.Basic

/-! Check a recovery distance table and extract shortest paths and first actions. -/

namespace Gamelib.System

variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)

/-- Actions that reduce the recorded distance to a goal by one. -/
def recoveryKeys (actions : List A) (dist : Std.HashMap S Nat) (s : S) :=
  actions.filter fun a => (m.step s a).any fun out =>
    dist[out.state]?.any fun n => dist[s]? == some (n+1)

/-- Check a closed table of minimum distances. Each non-goal needs one
descending edge, and no edge may skip a level toward the goal. -/
def checkRecovery (actions : List A) (goal : S → Bool) (dist : Std.HashMap S Nat) : Bool :=
  (dist[m.initial]?).isSome && dist.toList.all fun (s,d) =>
    (goal s == (d == 0)) &&
    (goal s || !(m.recoveryKeys actions dist s).isEmpty) &&
    actions.all fun a => (m.step s a).all fun out => dist[out.state]?.any fun n => d ≤ n+1

private theorem check_rows [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {dist : Std.HashMap S Nat} (h : m.checkRecovery actions goal dist)
    {s : S} {d : Nat} (hit : dist[s]? = some d) :
    (goal s ↔ d = 0) ∧
    (goal s ∨ m.recoveryKeys actions dist s ≠ []) ∧
    ∀ a ∈ actions, ∀ c, m.step s a = some c →
      ∃ n, dist[c.state]? = some n ∧ d ≤ n+1 := by
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (s,d)
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,List.all_eq_true] at row
  obtain ⟨⟨eq,next⟩,all⟩ := row
  refine ⟨by simp [eq],next,?_⟩
  intro a mem c step
  simpa [step,Option.any_eq_true] using all a mem

private def descend (actions : List A) (dist : Std.HashMap S Nat) :
    Nat → S → List A → Option (List A)
  | 0, _, rev => some rev.reverse
  | n+1, s, rev =>
    match (m.recoveryKeys actions dist s).head? with
    | none => none
    | some a =>
      match m.step s a with
      | none => none
      | some c => descend actions dist n c.state (a :: rev)

/-- Follow a checked distance table. Break ties by the supplied action order.
States outside the table give none. A goal gives some []. -/
def recoveryPath (actions : List A) (dist : Std.HashMap S Nat) (s : S) : Option (List A) :=
  dist[s]?.bind fun d => m.descend actions dist d s []

private theorem descend_spec {actions : List A} {goal : S → Bool}
    {dist : Std.HashMap S Nat} (h : ∀ t n, dist[t]? = some n →
      (goal t ↔ n = 0) ∧ (goal t ∨ m.recoveryKeys actions dist t ≠ []))
    {s : S} {d : Nat} (hit : dist[s]? = some d) (rev : List A) :
    ∃ path : List A, m.descend actions dist d s rev = some (rev.reverse ++ path) ∧
      path.length = d ∧ (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, m.runFrom s path = some out ∧ goal out.state := by
  induction d generalizing s rev with
  | zero => exact ⟨[],by simp [descend],rfl,by simp,⟨s,[]⟩,rfl,(h _ _ hit).1.mpr rfl⟩
  | succ n ih =>
    obtain ⟨eq,done | step⟩ := h _ _ hit
    · exact (Nat.succ_ne_zero _ (eq.mp done)).elim
    cases first : m.recoveryKeys actions dist s with
    | nil => exact (step first).elim
    | cons b bs =>
      have chosen : b ∈ m.recoveryKeys actions dist s := by simp [first]
      simp only [recoveryKeys,List.mem_filter,Option.any_eq_true,hit,beq_iff_eq,
        Option.some.injEq] at chosen
      obtain ⟨inside,next,go,j,level,len⟩ := chosen
      cases Nat.succ.inj len
      obtain ⟨path,res,size,allowed,out,run,yes⟩ := ih level (b::rev)
      refine ⟨b::path,?_,by simp [size],List.forall_mem_cons.mpr ⟨inside,allowed⟩,
        ⟨out.state,next.signals ++ out.signals⟩,by simp [runFrom,go,run],yes⟩
      simpa [descend,first,go] using res

/-- A table with a descending action at each non-goal row yields a path of
the recorded length. Minimality also requires a lower bound on every alternative. -/
theorem recoveryPath_of_descent {actions : List A} {goal : S → Bool}
    {dist : Std.HashMap S Nat} (rows : ∀ t n, dist[t]? = some n →
      (goal t ↔ n = 0) ∧ (goal t ∨ m.recoveryKeys actions dist t ≠ []))
    {s : S} {d : Nat} (hit : dist[s]? = some d) :
    ∃ path : List A, m.recoveryPath actions dist s = some path ∧
      path.length = d ∧ (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, m.runFrom s path = some out ∧ goal out.state := by
  simpa [recoveryPath,hit] using m.descend_spec rows hit []

theorem recoveryPath_spec [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {dist : Std.HashMap S Nat} (h : m.checkRecovery actions goal dist)
    {s : S} {d : Nat} (hit : dist[s]? = some d) :
    ∃ path : List A, m.recoveryPath actions dist s = some path ∧
      path.length = d ∧ (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, m.runFrom s path = some out ∧ goal out.state := by
  exact m.recoveryPath_of_descent (goal := goal) (actions := actions)
    (fun _ _ mem => ⟨(m.check_rows h mem).1,(m.check_rows h mem).2.1⟩) hit

theorem recovery_witness [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {dist : Std.HashMap S Nat} (h : m.checkRecovery actions goal dist)
    {s : S} {d : Nat} (hit : dist[s]? = some d) :
    ∃ path : List A, path.length = d ∧ (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, m.runFrom s path = some out ∧ goal out.state := by
  obtain ⟨path,_,ok⟩ := m.recoveryPath_spec h hit
  exact ⟨path,ok⟩

theorem recovery_distance [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {dist : Std.HashMap S Nat} (h : m.checkRecovery actions goal dist)
    {s : S} {d : Nat} (hit : dist[s]? = some d)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions)
    {out : Change S E} (run : m.runFrom s path = some out) :
    ∃ n, dist[out.state]? = some n ∧ d ≤ path.length + n ∧ (goal out.state → d ≤ path.length) := by
  induction path generalizing s d out with
  | nil =>
    simp [runFrom] at run
    subst out
    exact ⟨d,hit,by simp,fun yes => Nat.le_of_eq ((m.check_rows h hit).1.mp yes)⟩
  | cons a path ih =>
    rw [List.forall_mem_cons] at allowed
    cases act : m.step s a with
    | none => simp [runFrom,act] at run
    | some c =>
      cases tail : m.runFrom c.state path with
      | none => simp [runFrom,act,tail] at run
      | some rest =>
        simp [runFrom,act,tail] at run
        subst out
        obtain ⟨k,rank,le⟩ := (m.check_rows h hit).2.2 a allowed.1 c act
        obtain ⟨n,found,bound,done⟩ := ih rank allowed.2 tail
        refine ⟨n,found,by simp only [List.length_cons]; omega,?_⟩
        intro yes
        have := done yes
        simp only [List.length_cons]
        omega

theorem recovery_replay [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {dist : Std.HashMap S Nat} (h : m.checkRecovery actions goal dist)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions)
    {out : Change S E} (run : m.replay path = some out) :
    ∃ n, dist[out.state]? = some n := by
  obtain ⟨_,start⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp h).1
  obtain ⟨n,hit,_⟩ := m.recovery_distance h start allowed run
  exact ⟨n,hit⟩

/-- Check that the table covers setup moves, including moves forbidden on return. -/
def coversSetup (actions : List A) (dist : Std.HashMap S Nat) :=
  dist.toList.all fun (s,_) => actions.all fun a =>
    (m.step s a).all fun out => dist[out.state]?.isSome

/-- A table closed under setup moves contains every endpoint reached from a listed state. -/
theorem coversSetup_run [LawfulBEq S] {actions : List A} {dist : Std.HashMap S Nat}
    (closed : m.coversSetup actions dist) {s : S} {d : Nat} (hit : dist[s]? = some d)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions)
    {out : Change S E} (run : m.runFrom s path = some out) :
    ∃ n, dist[out.state]? = some n := by
  induction path generalizing s d out with
  | nil =>
    simp [runFrom] at run
    subst out
    exact ⟨d,hit⟩
  | cons a path ih =>
    cases step : m.step s a with
    | none => simp [runFrom,step] at run
    | some c =>
      have row := List.all_eq_true.mp closed (s,d)
        (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
      have next := List.all_eq_true.mp row a (allowed a (by simp))
      obtain ⟨n,level⟩ := Option.isSome_iff_exists.mp
        (show dist[c.state]?.isSome by simpa [step] using next)
      cases tail : m.runFrom c.state path with
      | none => simp [runFrom,step,tail] at run
      | some last =>
        simp [runFrom,step,tail] at run
        subst out
        exact ih (out := last) level (List.forall_mem_cons.mp allowed).2 tail

/-- The suggested actions are exactly the first actions of shortest escapes. -/
theorem mem_recoveryKeys [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {dist : Std.HashMap S Nat} (ok : m.checkRecovery actions goal dist)
    {s : S} {d : Nat} (hit : dist[s]? = some d) (a : A) :
    a ∈ m.recoveryKeys actions dist s ↔
      ∃ rest : List A, rest.length + 1 = d ∧ (∀ k ∈ a :: rest, k ∈ actions) ∧
        ∃ out, m.runFrom s (a :: rest) = some out ∧ goal out.state := by
  simp only [recoveryKeys,List.mem_filter,Option.any_eq_true,hit,beq_iff_eq,Option.some.injEq]
  constructor
  · rintro ⟨mem,c,step,n,rank,rfl⟩
    obtain ⟨rest,len,allowed,last,run,yes⟩ := m.recovery_witness ok rank
    exact ⟨rest,by omega,List.forall_mem_cons.mpr ⟨mem,allowed⟩,
      ⟨last.state,c.signals ++ last.signals⟩,by simp [runFrom,step,run],yes⟩
  · rintro ⟨rest,len,allowed,out,run,yes⟩
    rw [List.forall_mem_cons] at allowed
    cases step : m.step s a with
    | none => simp [runFrom,step] at run
    | some c =>
      cases tail : m.runFrom c.state rest with
      | none => simp [runFrom,step,tail] at run
      | some last =>
        simp [runFrom,step,tail] at run
        subst out
        obtain ⟨n,rank,le⟩ := (m.check_rows ok hit).2.2 a allowed.1 c step
        obtain ⟨_,_,_,bound⟩ := m.recovery_distance ok rank allowed.2 tail
        have := bound yes
        exact ⟨allowed.1,c,rfl,n,rank,by omega⟩

end Gamelib.System
