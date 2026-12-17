import Gamelib.Verification.Reachability.Path
import Std.Data.HashMap

/-! Check distance certificates that exclude goals up to a bound or at every depth. -/

namespace Gamelib.System

variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)

/-- Check distances on a goal-free region. A finite bound excludes paths strictly
shorter than the bound. With no bound every successor must stay in the region. -/
def excludesBy (actions : S → List A) (goal : S → Bool) (bound : Option Nat)
    (depth : Std.HashMap S Nat) : Bool :=
  depth[m.initial]? == some 0 &&
  depth.toList.all fun (s,d) =>
    !bound.all (d < ·) || (!goal s && (!bound.all (d+1 < ·) || (actions s).all fun a =>
      (m.step s a).all fun out => depth[out.state]?.any (· ≤ d+1)))

def excludes (actions : List A) (goal : S → Bool) (bound : Option Nat)
    (depth : Std.HashMap S Nat) : Bool :=
  m.excludesBy (fun _ => actions) goal bound depth

private theorem excludes_run [LawfulBEq S] {actions : S → List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludesBy actions goal bound depth = true)
    {s : S} {d : Nat} (level : depth[s]? = some d)
    {path : List A} (allowed : m.Permitted actions s path)
    (short : ∀ b, bound = some b → d + path.length < b)
    {out : Change S E} (run : m.runFrom s path = some out) :
    goal out.state = false ∧ ∃ n, depth[out.state]? = some n ∧ n ≤ d + path.length := by
  induction path generalizing s d out with
  | nil =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 (s,d)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr level)
    simp [runFrom] at run
    subst out
    refine ⟨?_,d,level,by simp⟩
    cases bound <;> simp_all [Option.all] <;> omega
  | cons a rest ih =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 (s,d)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr level)
    have here : bound.all (d < ·) = true := by
      cases bound <;> simp_all [Option.all] <;> omega
    have next : bound.all (d+1 < ·) = true := by
      cases bound <;> simp_all [Option.all] <;> omega
    simp only [here,next,Bool.not_true,Bool.false_or,Bool.and_eq_true] at row
    have edge := List.all_eq_true.mp row.2 a allowed.1
    obtain ⟨c,last,step,tail,rfl⟩ := m.runFrom_cons_iff.mp run
    cases lev : depth[c.state]? with
    | none => simp [step,lev] at edge
    | some n =>
      simp [step,lev] at edge
      obtain ⟨ok,k,eq,le⟩ := ih (out := last) lev (allowed.2 c step) (by
        intro b hb
        have := short b hb
        simp at this
        omega) tail
      exact ⟨ok,k,eq,by simp; omega⟩

/-- A passing distance certificate bounds the recorded depth by the length of every
replay inside the checked range. -/
theorem excludesBy_depth [LawfulBEq S] {actions : S → List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludesBy actions goal bound depth)
    {path : List A} (allowed : m.Permitted actions m.initial path)
    (short : ∀ b, bound = some b → path.length < b)
    {s : S} (run : m.endpoint m.initial path = some s) :
    ∃ n, depth[s]? = some n ∧ n ≤ path.length := by
  rw [endpoint_eq] at run
  obtain ⟨out,replay,rfl⟩ := Option.map_eq_some_iff.mp run
  have initial := beq_iff_eq.mp (Bool.and_eq_true_iff.mp check).1
  simpa using (m.excludes_run check initial allowed (by simpa using short) replay).2

/-- A passing distance certificate bounds the recorded depth by the length of every
replay inside the checked range. -/
theorem excludes_depth [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludes actions goal bound depth)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions)
    (short : ∀ b, bound = some b → path.length < b)
    {s : S} (run : m.endpoint m.initial path = some s) :
    ∃ n, depth[s]? = some n ∧ n ≤ path.length := by
  exact m.excludesBy_depth check (m.permitted_fixed actions allowed) short run

theorem excludesBy_sound [LawfulBEq S] {actions : S → List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludesBy actions goal bound depth = true)
    {path : List A} (reaches : m.ReachesBy actions goal path) :
    ∃ b, bound = some b ∧ b ≤ path.length := by
  obtain ⟨allowed,out,run,yes⟩ := reaches
  have initial := beq_iff_eq.mp (Bool.and_eq_true_iff.mp check).1
  by_cases h : ∃ b, bound = some b ∧ b ≤ path.length
  · exact h
  have no := m.excludes_run check initial allowed (by
    intro b hb
    have : ¬ b ≤ path.length := fun le => h ⟨b,hb,le⟩
    omega) run
  simp [yes] at no

theorem excludes_sound [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludes actions goal bound depth = true)
    {path : List A} (reaches : m.Reaches actions goal path) :
    ∃ b, bound = some b ∧ b ≤ path.length := by
  exact m.excludesBy_sound check ((m.reachesBy_fixed actions goal path).mpr reaches)

end Gamelib.System
