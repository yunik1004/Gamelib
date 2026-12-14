import Gamelib.Verification.Reachability

namespace Gamelib

inductive RecoveryResult (S A : Type) [BEq S] [Hashable S] where
  | safe (distances : Std.HashMap S Nat)
  | trapped (path : List A)
  | cutoff
  | invalidCertificate

inductive WorstRecovery (A : Type) where
  | longest (setup escape : List A)
  | trapped (path : List A)
  | cutoff
  | invalidCertificate
  deriving DecidableEq, Repr

namespace System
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

private theorem descend_spec [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {dist : Std.HashMap S Nat} (h : m.checkRecovery actions goal dist)
    {s : S} {d : Nat} (hit : dist[s]? = some d) (rev : List A) :
    ∃ path : List A, m.descend actions dist d s rev = some (rev.reverse ++ path) ∧
      path.length = d ∧ (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, m.runFrom s path = some out ∧ goal out.state := by
  induction d generalizing s rev with
  | zero => exact ⟨[],by simp [descend],rfl,by simp,⟨s,[]⟩,rfl,(m.check_rows h hit).1.mpr rfl⟩
  | succ n ih =>
    obtain ⟨eq,done | step,_⟩ := m.check_rows h hit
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

theorem recoveryPath_spec [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {dist : Std.HashMap S Nat} (h : m.checkRecovery actions goal dist)
    {s : S} {d : Nat} (hit : dist[s]? = some d) :
    ∃ path : List A, m.recoveryPath actions dist s = some path ∧
      path.length = d ∧ (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, m.runFrom s path = some out ∧ goal out.state := by
  simpa [recoveryPath,hit] using m.descend_spec h hit []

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

-- Use reverse breadth-first search. Treat any exit from the explored region as
-- a possible recovery so that an unknown successor cannot create a false trap.
private def distances (actions : List A) (goal : S → Bool) (reached : Reachability S A) :
    Std.HashMap S Nat := Id.run do
  let mut incoming : Std.HashMap S (List S) := ∅
  let mut dist : Std.HashMap S Nat := ∅
  let mut layer : Array S := #[]
  for (s,_) in reached.paths.toList do
    let mut seed := goal s
    for a in actions do
      if let some out := m.step s a then
        if reached.paths.contains out.state then
          incoming := incoming.insert out.state (s :: incoming.getD out.state [])
        else
          seed := true
    if seed then
      dist := dist.insert s 0
      layer := layer.push s
  for d in [:reached.paths.size] do
    if layer.isEmpty then break
    let mut next := #[]
    for t in layer do
      for s in incoming.getD t [] do
        unless dist.contains s do
          dist := dist.insert s (d+1)
          next := next.push s
    layer := next
  return dist

variable [DecidableEq A]

private def certifyTrap (actions : List A) (limit : Nat) (goal : S → Bool)
    (region : Std.HashMap S Nat) : RecoveryResult S A :=
  match m.findRoute actions limit region.contains with
  | .found path =>
    match m.replay path with
    | some out =>
      if ({m with initial := out.state}).excludes actions goal none region then
        .trapped path
      else .invalidCertificate
    | none => .invalidCertificate
  | _ => .invalidCertificate

/-- Check whether a goal remains reachable after every successful input sequence.
A closed trap can be certified before exploration covers the whole system. -/
def recovery (actions : List A) (limit : Nat) (goal : S → Bool) : RecoveryResult S A :=
  let reached := m.explore actions limit
  let dist := m.distances actions goal reached
  if dist.size < reached.paths.size then
    let region := reached.paths.fold (fun (r : Std.HashMap S Nat) s _ =>
      if dist.contains s then r else r.insert s 0) ∅
    m.certifyTrap actions limit goal region
  else if !reached.complete then .cutoff
  else if m.checkRecovery actions goal dist then .safe dist
  else .invalidCertificate

def RecoverySpec (actions : List A) (limit : Nat) (goal : S → Bool) :
    RecoveryResult S A → Prop
  | .safe dist => m.checkRecovery actions goal dist
  | .trapped path => path.length ≤ limit ∧ (∀ a ∈ path, a ∈ actions) ∧
    ∃ out, m.replay path = some out ∧
      ∀ rest, (∀ a ∈ rest, a ∈ actions) → ∀ last,
        m.runFrom out.state rest = some last → goal last.state = false
  | .cutoff | .invalidCertificate => True

private theorem certifyTrap_sound [LawfulBEq S] (actions : List A) (limit : Nat)
    (goal : S → Bool) (region : Std.HashMap S Nat) :
    m.RecoverySpec actions limit goal (m.certifyTrap actions limit goal region) := by
  unfold certifyTrap
  split
  · rename_i path found
    split
    · rename_i out run
      split
      · rename_i cert
        have route := m.findRoute_sound found
        refine ⟨route.2.1,route.1.1,out,run,?_⟩
        intro rest allowed last replay
        apply Bool.eq_false_iff.mpr
        intro yes
        have r : ({m with initial := out.state}).replay rest = some last := by
          rw [replay_from]; exact replay
        obtain ⟨_,bad,_⟩ := ({m with initial := out.state}).excludes_sound cert
          (path := rest) ⟨allowed,last,r,yes⟩
        contradiction
      · trivial
    · trivial
  · trivial

theorem recovery_sound [LawfulBEq S] (actions : List A) (limit : Nat) (goal : S → Bool) :
    m.RecoverySpec actions limit goal (m.recovery actions limit goal) := by
  unfold recovery
  dsimp only
  split
  · exact m.certifyTrap_sound actions limit goal _
  · split
    · trivial
    · split
      · assumption
      · trivial

omit [DecidableEq A] in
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

/-- Find a state with the greatest minimum distance to a goal. Return a
shortest setup and a shortest escape, or preserve the trap diagnostic. -/
def worstRecovery (actions : List A) (limit : Nat) (goal : S → Bool) : WorstRecovery A :=
  match m.recovery actions limit goal with
  | .safe dist =>
    match m.peak actions limit (fun s => dist.getD s 0) with
    | .exact _ setup =>
      match m.replay setup with
      | some out =>
        match m.recoveryPath actions dist out.state with
        | some path => .longest setup path
        | none => .invalidCertificate
      | none => .invalidCertificate
    | _ => .invalidCertificate
  | .trapped path => .trapped path
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

def Escapes (actions : List A) (goal : S → Bool) (s : S) (path : List A) :=
  (∀ a ∈ path, a ∈ actions) ∧ ∃ out, m.runFrom s path = some out ∧ goal out.state

def WorstRecoverySpec (actions : List A) (limit : Nat) (goal : S → Bool) :
    WorstRecovery A → Prop
  | .longest setup escape =>
    setup.length ≤ limit ∧ (∀ a ∈ setup, a ∈ actions) ∧
    (∃ out, m.replay setup = some out ∧ m.Escapes actions goal out.state escape ∧
      ∀ path, m.Escapes actions goal out.state path → escape.length ≤ path.length) ∧
    ∀ xs, (∀ a ∈ xs, a ∈ actions) → ∀ other, m.replay xs = some other →
      ∃ path, m.Escapes actions goal other.state path ∧ path.length ≤ escape.length ∧
        (xs.length < setup.length → path.length < escape.length)
  | .trapped path => m.RecoverySpec actions limit goal (.trapped path)
  | .cutoff | .invalidCertificate => True

theorem worstRecovery_sound [LawfulBEq S] (actions : List A) (limit : Nat) (goal : S → Bool) :
    m.WorstRecoverySpec actions limit goal (m.worstRecovery actions limit goal) := by
  have result := m.recovery_sound actions limit goal
  unfold worstRecovery
  cases h : m.recovery actions limit goal <;> rw [h] at result
  case trapped => exact result
  case cutoff | invalidCertificate => trivial
  case safe dist =>
    dsimp only
    have valid : m.checkRecovery actions goal dist := result
    have peak := m.peak_sound actions limit (fun s => dist.getD s 0)
    cases eq : m.peak actions limit (fun s => dist.getD s 0) with
    | throughLimit | invalidCertificate => trivial
    | exact value setup =>
      rw [eq] at peak
      obtain ⟨⟨⟨allowed,out,run,attained⟩,bound,shortest⟩,upper⟩ := peak
      obtain ⟨d,hit⟩ := m.recovery_replay valid allowed run
      have same : d = value := by simpa [Std.HashMap.getD_eq_getD_getElem?,hit] using attained
      subst value
      obtain ⟨escape,found,len,keys,last,exit,done⟩ := m.recoveryPath_spec valid hit
      dsimp only
      simp only [run,found]
      refine ⟨bound,allowed,⟨out,run,⟨keys,last,exit,done⟩,?_⟩,?_⟩
      · rintro path ⟨inside,c,steps,yes⟩
        obtain ⟨_,_,_,le⟩ := m.recovery_distance valid hit inside steps
        exact Nat.le_trans (Nat.le_of_eq len) (le yes)
      · intro xs inside other replay
        obtain ⟨n,rank⟩ := m.recovery_replay valid inside replay
        obtain ⟨path,size,good⟩ := m.recovery_witness valid rank
        have le : n ≤ d := by
          simpa [Std.HashMap.getD_eq_getD_getElem?,rank] using upper xs inside other replay
        refine ⟨path,good,by omega,?_⟩
        intro lt
        have ne : n ≠ d := by
          intro equal
          have minLen := shortest xs ⟨inside,other,replay,by
            simp [Std.HashMap.getD_eq_getD_getElem?,rank,equal]⟩
          omega
        omega

end System
end Gamelib
