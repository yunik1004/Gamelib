import Gamelib.Verification.Reachability.Peak
import Gamelib.Verification.Recovery.Analysis

/-! Find a reachable state with the longest minimum return path. -/

namespace Gamelib

inductive WorstRecovery (A : Type) where
  | longest (setup escape : List A)
  | trapped (path : List A)
  | cutoff
  | invalidCertificate
  deriving DecidableEq, Repr

namespace System
variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)
variable [DecidableEq A]

private def worstFrom (back : System S A E) (actions : List A) (limit : Nat) :
    RecoveryResult S A → WorstRecovery A
  | .safe dist =>
    match m.peak actions limit (fun s => dist.getD s 0) with
    | .exact _ setup =>
      match m.replay setup with
      | some out =>
        match back.recoveryPath actions dist out.state with
        | some path => .longest setup path
        | none => .invalidCertificate
      | none => .invalidCertificate
    | _ => .invalidCertificate
  | .trapped path => .trapped path
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

/-- Find a state with the greatest minimum distance to a goal. Return a
shortest setup and a shortest escape, or preserve the trap diagnostic. -/
def worstRecovery (actions : List A) (limit : Nat) (goal : S → Bool) : WorstRecovery A :=
  m.worstFrom m actions limit (m.recovery actions limit goal)

/-- Find the longest minimum return when only the return leg must satisfy allow. -/
def worstRecoveryWith (actions : List A) (limit : Nat) (goal : S → Bool)
    (allow : S → A → Change S E → Bool) : WorstRecovery A :=
  m.worstFrom (m.permitting allow) actions limit (m.recoveryWith actions limit goal allow)

def WorstReturnSpec (back : System S A E) (actions : List A) (limit : Nat) (goal : S → Bool) :
    WorstRecovery A → Prop
  | .longest setup escape =>
    setup.length ≤ limit ∧ (∀ a ∈ setup, a ∈ actions) ∧
    (∃ out, m.replay setup = some out ∧ back.Escapes actions goal out.state escape ∧
      ∀ path, back.Escapes actions goal out.state path → escape.length ≤ path.length) ∧
    ∀ xs, (∀ a ∈ xs, a ∈ actions) → ∀ other, m.replay xs = some other →
      ∃ path, back.Escapes actions goal other.state path ∧ path.length ≤ escape.length ∧
        (xs.length < setup.length → path.length < escape.length)
  | .trapped path => m.ReturnSpec back (fun _ => true) actions limit goal (.trapped path)
  | .cutoff | .invalidCertificate => True

private theorem worstSafe_sound [LawfulBEq S] (back : System S A E)
    (actions : List A) (limit : Nat) (goal : S → Bool) (dist : Std.HashMap S Nat)
    (valid : back.checkRecovery actions goal dist)
    (covered : ∀ {xs : List A} {out : Change S E}, (∀ a ∈ xs, a ∈ actions) →
      m.replay xs = some out → ∃ n, dist[out.state]? = some n) :
    m.WorstReturnSpec back actions limit goal (m.worstFrom back actions limit (.safe dist)) := by
  rw [worstFrom]
  have peak := m.peak_sound actions limit (fun s => dist.getD s 0)
  cases eq : m.peak actions limit (fun s => dist.getD s 0) with
  | throughLimit | invalidCertificate => trivial
  | exact value setup =>
    rw [eq] at peak
    obtain ⟨⟨⟨allowed,out,run,attained⟩,bound,shortest⟩,upper⟩ := peak
    obtain ⟨d,hit⟩ := covered allowed run
    have same : d = value := by simpa [Std.HashMap.getD_eq_getD_getElem?,hit] using attained
    subst value
    obtain ⟨escape,found,len,keys,last,exit,done⟩ := back.recoveryPath_spec valid hit
    dsimp only
    simp only [run,found]
    refine ⟨bound,allowed,⟨out,run,⟨keys,last,exit,done⟩,?_⟩,?_⟩
    · rintro path ⟨inside,c,steps,yes⟩
      obtain ⟨_,_,_,le⟩ := back.recovery_distance valid hit inside steps
      exact Nat.le_trans (Nat.le_of_eq len) (le yes)
    · intro xs inside other replay
      obtain ⟨n,rank⟩ := covered inside replay
      obtain ⟨path,size,good⟩ := back.recovery_witness valid rank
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
    have valid : m.checkRecovery actions goal dist := result
    have spec := m.worstSafe_sound m actions limit goal dist valid
      (fun keys run => m.recovery_replay valid keys run)
    cases eq : m.worstFrom m actions limit (.safe dist) <;> rw [eq] at spec <;> exact spec

theorem worstRecoveryWith_sound [LawfulBEq S] (actions : List A) (limit : Nat) (goal : S → Bool)
    (allow : S → A → Change S E → Bool) :
    m.WorstReturnSpec (m.permitting allow) actions limit goal
      (m.worstRecoveryWith actions limit goal allow) := by
  have result := m.recoveryWith_sound actions limit goal allow
  unfold worstRecoveryWith
  cases h : m.recoveryWith actions limit goal allow <;> rw [h] at result
  case trapped => exact result
  case cutoff | invalidCertificate => trivial
  case safe dist =>
    obtain ⟨valid,closed⟩ := result
    obtain ⟨_,start⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp valid).1
    exact m.worstSafe_sound (m.permitting allow) actions limit goal dist valid
      (fun keys run => m.coversSetup_run closed (s := m.initial) start keys run)

/-- Replaying both legs on the original system preserves the order of events. -/
theorem worstRecoveryWith_replay [LawfulBEq S] {actions : List A} {limit : Nat}
    {goal : S → Bool} {allow : S → A → Change S E → Bool} {setup escape : List A}
    (found : m.worstRecoveryWith actions limit goal allow = .longest setup escape) :
    ∃ entry last, m.replay setup = some entry ∧
      (m.permitting allow).runFrom entry.state escape = some last ∧ goal last.state ∧
      m.replay (setup ++ escape) = some ⟨last.state,entry.signals ++ last.signals⟩ := by
  have spec := m.worstRecoveryWith_sound actions limit goal allow
  rw [found] at spec
  obtain ⟨_,_,⟨entry,run,⟨_,last,back,done⟩,_⟩,_⟩ := spec
  exact ⟨entry,last,run,back,done,m.replay_permitting_append run back⟩

/-- No trigger yields none. A zero-length recovery from a reachable trigger
is a longest result with an empty continuation. -/
def worstRecoveryWhen (actions : List A) (limit : Nat) (trigger goal : S → Bool)
    (allow : S → A → Change S E → Bool := fun _ _ _ => true) : Option (WorstRecovery A) :=
  match m.recoveryWhen actions limit trigger goal allow with
  | .inactive => none
  | .trapped path => some (.trapped path)
  | .cutoff => some .cutoff
  | .invalidCertificate => some .invalidCertificate
  | .safe _ dist =>
    let score := fun s => if trigger s then dist.getD s 0 + 1 else 0
    match m.peak actions limit score with
    | .exact (_+1) setup =>
      match m.replay setup with
      | some out =>
        match (m.permitting allow).recoveryPath actions dist out.state with
        | some rest => some (.longest setup rest)
        | none => some .invalidCertificate
      | none => some .invalidCertificate
    | _ => some .invalidCertificate

theorem worstRecoveryWhen_none [LawfulBEq S] {actions : List A} {limit : Nat}
    {trigger goal : S → Bool} {allow : S → A → Change S E → Bool}
    (found : m.worstRecoveryWhen actions limit trigger goal allow = none) :
    ∀ path, ¬ m.Reaches actions trigger path := by
  have spec := m.recoveryWhen_sound actions limit trigger goal allow
  unfold worstRecoveryWhen at found
  cases eq : m.recoveryWhen actions limit trigger goal allow <;> rw [eq] at found spec
  case inactive => exact spec
  all_goals simp only at found; repeat' first | contradiction | split at found

theorem worstRecoveryWhen_trapped [LawfulBEq S] {actions : List A} {limit : Nat}
    {trigger goal : S → Bool} {allow : S → A → Change S E → Bool} {path : List A}
    (found : m.worstRecoveryWhen actions limit trigger goal allow = some (.trapped path)) :
    m.ConditionalSpec actions limit trigger goal allow (.trapped path) := by
  have spec := m.recoveryWhen_sound actions limit trigger goal allow
  unfold worstRecoveryWhen at found
  cases eq : m.recoveryWhen actions limit trigger goal allow <;> rw [eq] at found spec
  case trapped other => simp at found; exact found ▸ spec
  all_goals simp at found
  repeat' first | (solve | simp at found) | split at found

/-- No trigger, a trapped trigger or a longest minimum escape. A cutoff
or a failed certificate gives no guarantee about unvisited states. -/
def WorstConditionalSpec (actions : List A) (limit : Nat) (trigger goal : S → Bool)
    (allow : S → A → Change S E → Bool) : Option (WorstRecovery A) → Prop
  | none => m.ConditionalSpec actions limit trigger goal allow .inactive
  | some (.trapped path) => m.ConditionalSpec actions limit trigger goal allow (.trapped path)
  | some (.longest setup rest) =>
    setup.length ≤ limit ∧ (∀ a ∈ setup, a ∈ actions) ∧
    (∃ out, m.replay setup = some out ∧ trigger out.state ∧
      (m.permitting allow).Escapes actions goal out.state rest ∧
      ∀ other, (m.permitting allow).Escapes actions goal out.state other →
        rest.length ≤ other.length) ∧
    ∀ xs, (∀ a ∈ xs, a ∈ actions) → ∀ c, m.replay xs = some c → trigger c.state →
      ∃ ys, (m.permitting allow).Escapes actions goal c.state ys ∧ ys.length ≤ rest.length ∧
        (xs.length < setup.length → ys.length < rest.length)
  | some .cutoff | some .invalidCertificate => True

/-- The returned continuation is shortest for the given setup. Every other
trigger has a continuation at least as short, strictly shorter if its setup
has fewer actions. -/
theorem worstRecoveryWhen_longest [LawfulBEq S] {actions : List A} {limit : Nat}
    {trigger goal : S → Bool} {allow : S → A → Change S E → Bool} {setup rest : List A}
    (found : m.worstRecoveryWhen actions limit trigger goal allow = some (.longest setup rest)) :
    setup.length ≤ limit ∧ (∀ a ∈ setup, a ∈ actions) ∧
    (∃ out, m.replay setup = some out ∧ trigger out.state ∧
      (m.permitting allow).Escapes actions goal out.state rest ∧
      ∀ other, (m.permitting allow).Escapes actions goal out.state other →
        rest.length ≤ other.length) ∧
    ∀ xs, (∀ a ∈ xs, a ∈ actions) → ∀ c, m.replay xs = some c → trigger c.state →
      ∃ ys, (m.permitting allow).Escapes actions goal c.state ys ∧ ys.length ≤ rest.length ∧
        (xs.length < setup.length → ys.length < rest.length) := by
  unfold worstRecoveryWhen at found
  split at found <;> try solve | simp at found
  rename_i entry dist safe
  dsimp only at found
  split at found <;> try solve | simp at found
  rename_i n path peak
  have h := m.peak_sound actions limit (fun s => if trigger s then dist.getD s 0 + 1 else 0)
  rw [peak] at h
  obtain ⟨⟨⟨keys,out,run,attained⟩,bound,shortest⟩,upper⟩ := h
  have active : trigger out.state := by
    cases eq : trigger out.state with
    | true => rfl
    | false => simp [eq] at attained
  obtain ⟨escape,res,hit,legal,opt⟩ := m.recoveryWhen_optimal safe keys run active
  simp only [run,res,Option.some.injEq,WorstRecovery.longest.injEq] at found
  obtain ⟨rfl,rfl⟩ := found
  have len : escape.length = n := by
    simpa [active,Std.HashMap.getD_eq_getD_getElem?,hit] using attained
  subst n
  refine ⟨bound,keys,⟨out,run,active,legal,opt⟩,?_⟩
  intro xs allowed c replay yes
  obtain ⟨ys,_,level,route,_⟩ := m.recoveryWhen_optimal safe allowed replay yes
  have le : ys.length ≤ escape.length := by
    simpa [yes,Std.HashMap.getD_eq_getD_getElem?,level] using upper xs allowed c replay
  refine ⟨ys,route,le,?_⟩
  intro lt
  have ne : ys.length ≠ escape.length := by
    intro eq
    exact Nat.not_le.mpr lt (shortest xs ⟨allowed,c,replay,by
      simp [yes,Std.HashMap.getD_eq_getD_getElem?,level,eq]⟩)
  omega

theorem worstRecoveryWhen_sound [LawfulBEq S] (actions : List A) (limit : Nat)
    (trigger goal : S → Bool) (allow : S → A → Change S E → Bool := fun _ _ _ => true) :
    m.WorstConditionalSpec actions limit trigger goal allow
      (m.worstRecoveryWhen actions limit trigger goal allow) := by
  cases h : m.worstRecoveryWhen actions limit trigger goal allow with
  | none => exact m.worstRecoveryWhen_none h
  | some result =>
    cases result with
    | longest => exact m.worstRecoveryWhen_longest h
    | trapped => exact m.worstRecoveryWhen_trapped h
    | cutoff | invalidCertificate => trivial

/-- A longest conditional recovery reaches a trigger and replays both legs
on the original system, with the return policy applied after the setup. -/
theorem worstRecoveryWhen_replay [LawfulBEq S] {actions : List A} {limit : Nat}
    {trigger goal : S → Bool} {allow : S → A → Change S E → Bool} {setup escape : List A}
    (found : m.worstRecoveryWhen actions limit trigger goal allow = some (.longest setup escape)) :
    ∃ entry last, m.replay setup = some entry ∧ trigger entry.state ∧
      (m.permitting allow).runFrom entry.state escape = some last ∧ goal last.state ∧
      m.replay (setup ++ escape) = some ⟨last.state,entry.signals ++ last.signals⟩ := by
  obtain ⟨_,_,⟨entry,run,active,⟨_,last,back,done⟩,_⟩,_⟩ := m.worstRecoveryWhen_longest found
  exact ⟨entry,last,run,active,back,done,m.replay_permitting_append run back⟩

end System
end Gamelib
