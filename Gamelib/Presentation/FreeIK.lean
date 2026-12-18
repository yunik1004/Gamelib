import Gamelib.Core.Radical

/-! Construct a nearest reachable tip without intermediate pins or angular limits. -/

namespace Gamelib.Animation.FreeIK

/-- The inner and outer radii reached by the remaining links. -/
structure Shell where
  inner : Rat
  outer : Rat
  deriving Repr, DecidableEq

def Shell.prepend (s : Shell) (a : Rat) : Shell :=
  ⟨max 0 (max (s.inner-a) (a-s.outer)),s.outer+a⟩

def shell : List Rat → Shell
  | [] => ⟨0,0⟩
  | a :: rest => (shell rest).prepend a

/-- In a frame pointing from the current joint to the selected tip,
the next joint is (along, √acrossSq). At zero remaining distance choose
any unit axis. Rotate the frame toward the tip after each link. -/
structure Step where
  along : Rat
  acrossSq : Rat
  deriving Repr, DecidableEq

def Step.bounds? (step : Step) (precision : Nat) :=
  Radical.sqrtBounds? step.acrossSq precision

/-- Pick the smallest radius in the tail shell that closes the triangle. -/
def residual (s : Shell) (a r : Rat) := max s.inner (max (r-a) (a-r))

def turn (a r d : Rat) : Step :=
  let x := if r = 0 then a else (r*r + a*a - d*d)/(2*r)
  ⟨x,a*a-x*x⟩

def build (r : Rat) : List Rat → List Step
  | [] => []
  | a :: rest =>
    let d := residual (shell rest) a r
    turn a r d :: build d rest

-- Accumulate the suffix shells from tip to root. Store each shell before
-- prepending the link that needs it, then consume the rows in root order.
private abbrev Cache := Shell × List (Rat × Shell)

private def prepare (ls : List Rat) : Cache :=
  ls.foldr (fun a c => (c.1.prepend a, (a,c.1) :: c.2)) (⟨0,0⟩,[])

private theorem prepare_shell (ls : List Rat) : (prepare ls).1 = shell ls := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    change (prepare rest).1.prepend a = _
    rw [ih,shell]

private def emit (r : Rat) (acc : List Step) : List (Rat × Shell) → List Step
  | [] => acc.reverse
  | (a,s) :: rows =>
    let d := residual s a r
    emit d (turn a r d :: acc) rows

private theorem emit_eq (ls : List Rat) (r : Rat) (acc : List Step) :
    emit r acc (prepare ls).2 = acc.reverse ++ build r ls := by
  induction ls generalizing r acc with
  | nil => simp [prepare,emit,build]
  | cons a rest ih =>
    change emit r acc ((a,(prepare rest).1) :: (prepare rest).2) = _
    rw [prepare_shell,emit,ih,build]
    simp

private def buildFast (r : Rat) (ls : List Rat) := emit r [] (prepare ls).2

@[csimp] private theorem build_fast : build = buildFast := by
  funext r ls
  simp [buildFast,emit_eq]

private def shellFast (ls : List Rat) :=
  ls.foldr (fun a s => s.prepend a) (⟨0,0⟩ : Shell)

@[csimp] private theorem shell_fast : shell = shellFast := by
  funext ls
  induction ls with
  | nil => rfl
  | cons a rest ih => rw [shell,ih]; rfl

structure Pose where
  reach : Rat
  error : Rat
  steps : List Step
  deriving Repr, DecidableEq

/-- Use the target distance along the initial frame axis. Negative lengths
or distances fail. Out-of-reach targets produce the nearest reachable tip.
The result retains exact radicals even when no rational joint exists. -/
def solve? (lengths : List Rat) (distance : Rat) : Option Pose := do
  guard (0 ≤ distance ∧ ∀ a ∈ lengths, 0 ≤ a)
  let s := shell lengths
  let r := max s.inner (min distance s.outer)
  return ⟨r,max (r-distance) (distance-r),build r lengths⟩

theorem shell_valid (lengths : List Rat) (ok : ∀ a ∈ lengths, 0 ≤ a) :
    0 ≤ (shell lengths).inner ∧ (shell lengths).inner ≤ (shell lengths).outer := by
  induction lengths with
  | nil => simp [shell]
  | cons a rest ih =>
    simp only [List.forall_mem_cons] at ok
    have := ih ok.2
    simp only [shell,Shell.prepend,Rat.max_def]
    grind

theorem residual_spec {s : Shell} {a r : Rat} (ha : 0 ≤ a)
    (hs : s.inner ≤ s.outer) (lo : (s.prepend a).inner ≤ r) (hi : r ≤ (s.prepend a).outer) :
    let d := residual s a r
    s.inner ≤ d ∧ d ≤ s.outer ∧ r-a ≤ d ∧ a-r ≤ d ∧ d ≤ r+a ∧ 0 ≤ r := by
  simp only [Shell.prepend,residual,Rat.max_def] at *
  grind

theorem build_length (r : Rat) (lengths : List Rat) :
    (build r lengths).length = lengths.length := by
  induction lengths generalizing r with
  | nil => rfl
  | cons _ _ ih => simp [build,ih]

end Gamelib.Animation.FreeIK
