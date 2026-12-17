import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Recovery.Certificate
import Gamelib.Verification.Recovery.Paths

/-! Find closed traps or certify recovery from every state or from selected triggers. -/

namespace Gamelib

inductive RecoveryResult (S A : Type) [BEq S] [Hashable S] where
  | safe (distances : Std.HashMap S Nat)
  | trapped (path : List A)
  | cutoff
  | invalidCertificate

/-- A conditional recovery check distinguishes unreachable triggers from
triggers that always admit a path to the goal. -/
inductive ConditionalRecovery (S A : Type) [BEq S] [Hashable S] where
  | inactive
  | safe (setup : List A) (distances : Std.HashMap S Nat)
  | trapped (path : List A)
  | cutoff
  | invalidCertificate

namespace System
variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)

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

private def certifyTrap (back : System S A E) (actions : List A) (limit : Nat) (goal : S → Bool)
    (region : Std.HashMap S Nat) : RecoveryResult S A :=
  match m.findRoute actions limit region.contains with
  | .found path =>
    match m.replay path with
    | some out =>
      if ({back with initial := out.state}).excludes actions goal none region then
        .trapped path
      else .invalidCertificate
    | none => .invalidCertificate
  | _ => .invalidCertificate

private def analyzeRecovery (back : System S A E) (extra : Std.HashMap S Nat → Bool)
    (actions : List A) (limit : Nat) (goal : S → Bool) : RecoveryResult S A :=
  let reached := m.explore actions limit
  let dist := back.distances actions goal reached
  if dist.size < reached.paths.size then
    let region := reached.paths.fold (fun (r : Std.HashMap S Nat) s _ =>
      if dist.contains s then r else r.insert s 0) ∅
    m.certifyTrap back actions limit goal region
  else if !reached.complete then .cutoff
  else if back.checkRecovery actions goal dist && extra dist then .safe dist
  else .invalidCertificate

/-- The setup uses the original system. The return uses back, and extra
checks any additional conditions on the distance table. -/
def ReturnSpec (back : System S A E) (extra : Std.HashMap S Nat → Bool)
    (actions : List A) (limit : Nat) (goal : S → Bool) :
    RecoveryResult S A → Prop
  | .safe dist => back.checkRecovery actions goal dist ∧ extra dist
  | .trapped path => path.length ≤ limit ∧ (∀ a ∈ path, a ∈ actions) ∧
    ∃ out, m.replay path = some out ∧
      ∀ rest, (∀ a ∈ rest, a ∈ actions) → ∀ last,
        back.runFrom out.state rest = some last → goal last.state = false
  | .cutoff | .invalidCertificate => True

private theorem certifyTrap_sound [LawfulBEq S] (back : System S A E) (extra : Std.HashMap S Nat → Bool)
    (actions : List A) (limit : Nat) (goal : S → Bool)
    (region : Std.HashMap S Nat) :
    m.ReturnSpec back extra actions limit goal (m.certifyTrap back actions limit goal region) := by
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
        have r : ({back with initial := out.state}).replay rest = some last := by
          rw [replay_from]; exact replay
        obtain ⟨_,bad,_⟩ := ({back with initial := out.state}).excludes_sound cert
          (path := rest) ⟨allowed,last,r,yes⟩
        contradiction
      · trivial
    · trivial
  · trivial

private theorem analyze_sound [LawfulBEq S] (back : System S A E) (extra : Std.HashMap S Nat → Bool)
    (actions : List A) (limit : Nat) (goal : S → Bool) :
    m.ReturnSpec back extra actions limit goal (m.analyzeRecovery back extra actions limit goal) := by
  unfold analyzeRecovery
  dsimp only
  split
  · exact m.certifyTrap_sound back extra actions limit goal _
  · split
    · trivial
    · split
      · exact Bool.and_eq_true_iff.mp (by assumption)
      · trivial

/-- Check whether a goal remains reachable after every successful input sequence.
A closed trap can be certified before exploration covers the whole system. -/
def recovery (actions : List A) (limit : Nat) (goal : S → Bool) :=
  m.analyzeRecovery m (fun _ => true) actions limit goal

def RecoverySpec (actions : List A) (limit : Nat) (goal : S → Bool) :
    RecoveryResult S A → Prop
  | .safe dist => m.checkRecovery actions goal dist
  | .trapped path => path.length ≤ limit ∧ (∀ a ∈ path, a ∈ actions) ∧
    ∃ out, m.replay path = some out ∧
      ∀ rest, (∀ a ∈ rest, a ∈ actions) → ∀ last,
        m.runFrom out.state rest = some last → goal last.state = false
  | .cutoff | .invalidCertificate => True

/-- Explore all setup inputs but require each return step to pass allow. -/
def recoveryWith (actions : List A) (limit : Nat) (goal : S → Bool)
    (allow : S → A → Change S E → Bool) :=
  m.analyzeRecovery (m.permitting allow) (m.coversSetup actions) actions limit goal

theorem recovery_sound [LawfulBEq S] (actions : List A) (limit : Nat) (goal : S → Bool) :
    m.RecoverySpec actions limit goal (m.recovery actions limit goal) := by
  have h := m.analyze_sound m (fun _ => true) actions limit goal
  unfold recovery
  cases res : m.analyzeRecovery m (fun _ => true) actions limit goal <;> rw [res] at h
  · exact h.1
  · exact h
  · trivial
  · trivial

theorem recoveryWith_sound [LawfulBEq S] (actions : List A) (limit : Nat) (goal : S → Bool)
    (allow : S → A → Change S E → Bool) :
    m.ReturnSpec (m.permitting allow) (m.coversSetup actions) actions limit goal
      (m.recoveryWith actions limit goal allow) :=
  m.analyze_sound _ _ actions limit goal

/-- From every reachable state, the suggested return is legal in the original
system and shortest among returns that obey the rule. -/
theorem recoveryWith_path [LawfulBEq S] {actions : List A} {limit : Nat} {goal : S → Bool}
    {allow : S → A → Change S E → Bool} {dist : Std.HashMap S Nat}
    (safe : m.recoveryWith actions limit goal allow = .safe dist)
    {setup : List A} (keys : ∀ a ∈ setup, a ∈ actions)
    {out : Change S E} (run : m.replay setup = some out) :
    ∃ path : List A, (m.permitting allow).recoveryPath actions dist out.state = some path ∧
      dist[out.state]? = some path.length ∧ (∀ a ∈ path, a ∈ actions) ∧
      (∃ last, (m.permitting allow).runFrom out.state path = some last ∧
        m.runFrom out.state path = some last ∧ goal last.state) ∧
      ∀ other, (m.permitting allow).Escapes actions goal out.state other →
        path.length ≤ other.length := by
  have cert := m.recoveryWith_sound actions limit goal allow
  rw [safe] at cert
  obtain ⟨checked,closed⟩ := cert
  obtain ⟨_,start⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨d,hit⟩ := m.coversSetup_run closed (s := m.initial) start keys run
  obtain ⟨path,found,len,allowed,last,back,yes⟩ :=
    (m.permitting allow).recoveryPath_spec checked hit
  refine ⟨path,found,by rw [len,hit],allowed,⟨last,back,m.permitting_run back,yes⟩,?_⟩
  rintro other ⟨allowed',last',back',yes'⟩
  obtain ⟨_,_,_,minimal⟩ := (m.permitting allow).recovery_distance checked hit allowed' back'
  rw [len]
  exact minimal yes'

private def descends (actions : List A) (goal : S → Bool) (dist : Std.HashMap S Nat) :=
  dist.toList.all fun (s,n) =>
    (goal s == (n == 0)) && (goal s || !(m.recoveryKeys actions dist s).isEmpty)

/-- An absent distance denotes a state with no route. Any edge into a state
with a distance must give its source a distance at most one larger. -/
private def lowerBoundAt (actions : List A) (goal : S → Bool)
    (dist : Std.HashMap S Nat) (s : S) : Bool :=
  (!goal s || dist[s]? == some 0) && actions.all fun a =>
    (m.step s a).all fun out => dist[out.state]?.all fun n =>
      dist[s]?.any fun d => d ≤ n+1

omit [DecidableEq A] in
private theorem lowerBound_run [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {allow : S → A → Change S E → Bool} {depth dist : Std.HashMap S Nat}
    (cert : m.excludes actions (fun s =>
      !(m.permitting allow).lowerBoundAt actions goal dist s) none depth)
    {xs : List A} {out : Change S E} (keys : ∀ a ∈ xs, a ∈ actions)
    (run : m.replay xs = some out) {path : List A}
    (esc : (m.permitting allow).Escapes actions goal out.state path) :
    ∃ d, dist[out.state]? = some d ∧ d ≤ path.length := by
  induction path generalizing xs out
  all_goals
    have row : (m.permitting allow).lowerBoundAt actions goal dist out.state := by
      apply Classical.byContradiction
      intro h
      obtain ⟨_,bad,_⟩ := m.excludes_sound cert (path := xs)
        ⟨keys,out,run,by simpa using h⟩
      contradiction
    obtain ⟨zero,edges⟩ := Bool.and_eq_true_iff.mp row
    obtain ⟨allowed,last,exit,done⟩ := esc
  case nil =>
    simp [runFrom] at exit
    cases exit
    exact ⟨0,by simpa [done] using zero,by simp⟩
  case cons a path ih =>
    rw [List.forall_mem_cons] at allowed
    cases step : (m.permitting allow).step out.state a with
    | none => simp [runFrom,step] at exit
    | some next =>
      cases tail : (m.permitting allow).runFrom next.state path with
      | none => simp [runFrom,step,tail] at exit
      | some final =>
        simp [runFrom,step,tail] at exit
        cases exit
        have orig : m.step out.state a = some next := (Option.filter_eq_some_iff.mp step).1
        have more : m.replay (xs ++ [a]) =
            some ⟨next.state,out.signals ++ next.signals⟩ := by
          unfold replay at run ⊢
          simp [run_append,run,runFrom,orig]
        obtain ⟨n,hit,le⟩ := ih (by simp; grind) more ⟨allowed.2,final,tail,done⟩
        have edge := List.all_eq_true.mp edges a allowed.1
        simp [step,hit,Option.any_eq_true] at edge
        obtain ⟨d,level,bound⟩ := edge
        exact ⟨d,level,by simp; omega⟩

/-- Search for a reachable trigger with no legal continuation to the goal.
The return rule applies to the continuation only. Leaving the trigger
does not count as success unless the goal is reached. -/
def recoveryWhen (actions : List A) (limit : Nat) (trigger goal : S → Bool)
    (allow : S → A → Change S E → Bool := fun _ _ _ => true) : ConditionalRecovery S A :=
  match m.findRoute actions limit trigger with
  | .unreachable => .inactive
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate
  | .found setup =>
    let back := m.permitting allow
    let search := m.exploreDepths actions limit
    let reached := search.1
    let dist := back.distances actions goal reached
    match m.findRoute actions limit (fun s => trigger s && !dist.contains s) with
    | .found path =>
      let region := reached.paths.fold (fun (r : Std.HashMap S Nat) s _ =>
        if dist.contains s then r else r.insert s 0) ∅
      match m.replay path with
      | some out =>
        if ({back with initial := out.state}).excludes actions goal none region then
          .trapped path
        else .invalidCertificate
      | none => .invalidCertificate
    | .unreachable =>
      if back.descends actions goal dist &&
          m.excludes actions (fun s => !back.lowerBoundAt actions goal dist s) none search.2
      then .safe setup dist else .invalidCertificate
    | .cutoff => .cutoff
    | .invalidCertificate => .invalidCertificate

def ConditionalSpec (actions : List A) (limit : Nat) (trigger goal : S → Bool)
    (allow : S → A → Change S E → Bool) : ConditionalRecovery S A → Prop
  | .inactive => ∀ path, ¬ m.Reaches actions trigger path
  | .safe setup dist =>
    m.RouteSpec actions limit trigger (.found setup) ∧
    ∀ path, (∀ a ∈ path, a ∈ actions) → ∀ out, m.replay path = some out → trigger out.state →
      ∃ rest, (m.permitting allow).recoveryPath actions dist out.state = some rest ∧
        (m.permitting allow).Escapes actions goal out.state rest
  | .trapped path => path.length ≤ limit ∧ (∀ a ∈ path, a ∈ actions) ∧
    ∃ out, m.replay path = some out ∧ trigger out.state ∧
      ∀ rest, ¬ (m.permitting allow).Escapes actions goal out.state rest
  | .cutoff | .invalidCertificate => True

/-- Every reachable trigger has an exact distance and a shortest permitted
continuation, even if other reachable states have no escape. -/
theorem recoveryWhen_optimal [LawfulBEq S] {actions : List A} {limit : Nat}
    {trigger goal : S → Bool} {allow : S → A → Change S E → Bool}
    {setup : List A} {dist : Std.HashMap S Nat}
    (safe : m.recoveryWhen actions limit trigger goal allow = .safe setup dist)
    {path : List A} {out : Change S E} (keys : ∀ a ∈ path, a ∈ actions)
    (run : m.replay path = some out) (yes : trigger out.state) :
    ∃ rest, (m.permitting allow).recoveryPath actions dist out.state = some rest ∧
      dist[out.state]? = some rest.length ∧
      (m.permitting allow).Escapes actions goal out.state rest ∧
      ∀ other, (m.permitting allow).Escapes actions goal out.state other →
        rest.length ≤ other.length := by
  unfold recoveryWhen at safe
  dsimp only at safe
  split at safe <;> try contradiction
  split at safe
  · split at safe <;> first | contradiction | split at safe <;> contradiction
  all_goals try contradiction
  split at safe <;> try contradiction
  rename_i checked
  cases safe
  let back := m.permitting allow
  let table := back.distances actions goal (m.exploreDepths actions limit).1
  obtain ⟨down,cert⟩ := Bool.and_eq_true_iff.mp checked
  have inside : table.contains out.state := by
    apply Classical.byContradiction
    intro no
    have absent : m.findRoute actions limit (fun s => trigger s && !table.contains s) =
        .unreachable := by assumption
    exact m.findRoute_sound absent path ⟨keys,out,run,Bool.and_eq_true_iff.mpr ⟨yes,by simpa using no⟩⟩
  obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp
    (show table[out.state]?.isSome from by simpa using inside)
  have rows : ∀ s n, table[s]? = some n →
      (goal s ↔ n = 0) ∧ (goal s ∨ back.recoveryKeys actions table s ≠ []) := by
    intro s n mem
    have row := List.all_eq_true.mp down (s,n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr mem)
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at row
    exact ⟨by simp [row.1],row.2⟩
  obtain ⟨rest,result,len,esc⟩ := back.recoveryPath_of_descent rows hit
  refine ⟨rest,result,len.symm ▸ hit,esc,?_⟩
  intro other alt
  obtain ⟨n,rank,le⟩ := m.lowerBound_run cert keys run alt
  rw [hit] at rank
  cases rank
  exact len ▸ le

theorem recoveryWhen_sound [LawfulBEq S] (actions : List A) (limit : Nat)
    (trigger goal : S → Bool) (allow : S → A → Change S E → Bool := fun _ _ _ => true) :
    m.ConditionalSpec actions limit trigger goal allow (m.recoveryWhen actions limit trigger goal allow) := by
  unfold recoveryWhen
  split
  · exact m.findRoute_sound (by assumption : m.findRoute actions limit trigger = .unreachable)
  · trivial
  · trivial
  rename_i setup found
  dsimp only
  split
  · rename_i path trapped
    have route := m.findRoute_sound trapped
    split
    · rename_i out run
      split
      · rename_i cert
        obtain ⟨⟨allowed,c,h,yes⟩,bound,_⟩ := route
        rw [run] at h
        cases h
        refine ⟨bound,allowed,out,run,(Bool.and_eq_true_iff.mp yes).1,?_⟩
        rintro rest ⟨keys,last,back,done⟩
        let ret := {m.permitting allow with initial := out.state}
        have replay : ret.replay rest = some last := by
          unfold ret
          rw [replay_from]
          exact back
        obtain ⟨_,bad,_⟩ := ret.excludes_sound cert (path := rest) ⟨keys,last,replay,done⟩
        contradiction
      · trivial
    · trivial
  · rename_i absent
    split
    · rename_i checked
      refine ⟨m.findRoute_sound found,?_⟩
      intro path keys out run yes
      let dist := (m.permitting allow).distances actions goal (m.exploreDepths actions limit).1
      have safe : m.recoveryWhen actions limit trigger goal allow = .safe setup dist := by
        simp only [recoveryWhen,found,absent,checked,ite_true]
        rfl
      obtain ⟨rest,result,_,esc,_⟩ := m.recoveryWhen_optimal safe keys run yes
      exact ⟨rest,result,esc⟩
    · trivial
  · trivial
  · trivial

end System
end Gamelib
