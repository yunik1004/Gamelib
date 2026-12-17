namespace Gamelib.Inquiry

/-- A player may choose the next question after seeing the previous reply. -/
inductive Tree (Q R H : Type) where
  | guess (value : H)
  | ask (question : Q) (branches : List (R × Tree Q R H))
  deriving Repr

variable {S Q R H : Type} [DecidableEq R]
variable (reply : Q → S → R) (secret : S → H) (questions : List Q)

/-- Follow one scenario. Reject unavailable questions, missing branches and
questions beyond the budget. A guess costs no questions. -/
def run [DecidableEq Q] (s : S) : Nat → Tree Q R H → Option H
  | _, .guess h => some h
  | 0, .ask _ _ => none
  | n+1, .ask q branches =>
    if q ∈ questions then (branches.lookup (reply q s)).bind (run s n) else none

/-- A nonempty set of scenarios must all lead to their own correct answer. -/
def Solves [DecidableEq Q] (cases : List S) (budget : Nat) (tree : Tree Q R H) : Prop :=
  cases ≠ [] ∧ ∀ s ∈ cases, run reply questions s budget tree = some (secret s)

variable (cost : Q → Nat)

/-- Charge each question before following the reply. The depth bound also
limits free questions. -/
def runWith [DecidableEq Q] (s : S) : Nat → Nat → Tree Q R H → Option H
  | _, _, .guess h => some h
  | 0, _, .ask _ _ => none
  | n+1, money, .ask q bs =>
    if q ∈ questions ∧ cost q ≤ money then
      (bs.lookup (reply q s)).bind (runWith s n (money - cost q))
    else none

def SolvesWith [DecidableEq Q] (cases : List S) (depth money : Nat) (tree : Tree Q R H) : Prop :=
  cases ≠ [] ∧ ∀ s ∈ cases, runWith reply questions cost s depth money tree = some (secret s)

/-- Scenarios giving this reply, in input order. -/
def branch (cases : List S) (q : Q) (r : R) :=
  cases.filter fun s => reply q s == r

variable [DecidableEq Q]

/-- For every reply that occurs, the first matching subtree solves
all corresponding scenarios within the remaining limits. -/
theorem SolvesWith.child {cases : List S} {n money : Nat} {q : Q} {bs : List (R × Tree Q R H)}
    (sol : SolvesWith reply secret questions cost cases (n+1) money (.ask q bs))
    (r : R) (mem : r ∈ cases.map (reply q)) :
    (q ∈ questions ∧ cost q ≤ money) ∧ ∃ tree, bs.lookup r = some tree ∧
      SolvesWith reply secret questions cost (branch reply cases q r) n (money - cost q) tree := by
  obtain ⟨s,inside,rfl⟩ := List.mem_map.mp mem
  have one := sol.2 s inside
  rw [runWith] at one
  split at one
  · rename_i avail
    obtain ⟨tree,found,_⟩ := Option.bind_eq_some_iff.mp one
    refine ⟨avail,tree,found,List.ne_nil_of_mem (a := s) (List.mem_filter.mpr ⟨inside,by simp⟩),?_⟩
    intro x m
    have ⟨mx,e⟩ := List.mem_filter.mp m
    have good := sol.2 x mx
    rw [runWith,ite_eq_left avail,beq_iff_eq.mp e,found] at good
    exact good
  · contradiction

theorem runWith_eq {x y : S} (depth money : Nat) (tree : Tree Q R H)
    (same : ∀ q ∈ questions, cost q ≤ money → reply q x = reply q y) :
    runWith reply questions cost x depth money tree = runWith reply questions cost y depth money tree := by
  induction depth generalizing money tree with
  | zero => cases tree <;> rfl
  | succ depth ih =>
    cases tree with
    | guess => rfl
    | ask q bs =>
      rw [runWith,runWith]
      split
      · rename_i ok
        rw [same q ok.1 ok.2]
        cases bs.lookup (reply q y) with
        | none => rfl
        | some t => exact ih _ t (fun a m le => same a m (by omega))
      · rfl

theorem runWith_free (s : S) (n : Nat) (tree : Tree Q R H) :
    runWith reply questions (fun _ => 0) s n 0 tree = run reply questions s n tree := by
  induction n generalizing tree with
  | zero => cases tree <;> rfl
  | succ n ih =>
    cases tree with
    | guess => rfl
    | ask q bs =>
      simp only [runWith,run,Nat.le_refl,and_true,Nat.sub_zero]
      rw [funext ih]

theorem solvesWith_free_iff (cases : List S) (n : Nat) (tree : Tree Q R H) :
    SolvesWith reply secret questions (fun _ => 0) cases n 0 tree ↔
      Solves reply secret questions cases n tree := by
  simp only [SolvesWith,Solves,runWith_free]

end Gamelib.Inquiry
