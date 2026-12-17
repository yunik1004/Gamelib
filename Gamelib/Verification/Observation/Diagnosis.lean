import Gamelib.Verification.Observation.Recording

/-! Compare the initial observations and accepted steps of one supplied input list. -/

namespace Gamelib.Observation

variable {S T A E F V W : Type} (left : Observation S E V W) (right : Observation T F V W)
  (first : System S A E) (second : System T A F)

variable [DecidableEq V] [DecidableEq W]

/-- A missing outcome means that game rejected the input. Step indices start at one. -/
inductive Difference (A V W : Type) where
  | initial (before after : V)
  | step (index : Nat) (action : A) (before after : Option (V × List W))
  deriving Repr, DecidableEq

def Difference.index : Difference A V W → Nat
  | .initial .. => 0
  | .step n .. => n

private def scan (s : S) (t : T) (offset : Nat) : List A → Option (Difference A V W)
  | [] => none
  | a :: rest =>
    match first.step s a, second.step t a with
    | none, none => none
    | some x, none => some (.step (offset+1) a (some (left.read x)) none)
    | none, some y => some (.step (offset+1) a none (some (right.read y)))
    | some x, some y =>
      let u := left.read x
      let v := right.read y
      if u = v then scan x.state y.state (offset+1) rest
      else some (.step (offset+1) a (some u) (some v))

/-- Compare a recording in one pass without storing the history of either game. -/
def diagnose (path : List A) :=
  let x := left.state first.initial
  let y := right.state second.initial
  if x = y then left.scan right first second first.initial second.initial 0 path
  else some (.initial x y)

private def StepSpec (path : List A) (xs ys : List (V × List W)) (offset : Nat) :
    Option (Difference A V W) → Prop
  | none => xs = ys
  | some (.initial ..) => False
  | some (.step i a u v) =>
    ∃ n, i = offset + n + 1 ∧ path[n]? = some a ∧ xs.take n = ys.take n ∧
      xs[n]? = u ∧ ys[n]? = v ∧ u ≠ v

private theorem scan_spec (s : S) (t : T) (offset : Nat) (path : List A) :
    StepSpec path (left.steps first s path) (right.steps second t path) offset
      (left.scan right first second s t offset path) := by
  induction path generalizing s t offset with
  | nil => rfl
  | cons a rest ih =>
    rw [scan,steps,steps]
    cases x : first.step s a <;> cases y : second.step t a
    · rfl
    · exact ⟨0,rfl,rfl,rfl,rfl,rfl,by simp⟩
    · exact ⟨0,rfl,rfl,rfl,rfl,rfl,by simp⟩
    rename_i out next
    dsimp only
    split
    · rename_i same
      have tail := ih out.state next.state (offset+1)
      cases h : left.scan right first second out.state next.state (offset+1) rest <;>
        rw [h] at tail
      case none => rw [same]; exact congrArg (List.cons _) tail
      case some d =>
        cases d with
        | initial => contradiction
        | step i b u v =>
          obtain ⟨n,idx,act,prev,l,r,ne⟩ := tail
          exact ⟨n+1,by omega,act,by simp [same,prev],l,r,ne⟩
    · rename_i ne
      exact ⟨0,rfl,rfl,rfl,rfl,rfl,by simpa using ne⟩

/-- The observations agree up to the reported input. Both outcomes come from the
corresponding position in the actual recordings. -/
theorem diagnose_sound (path : List A) :
    let x := left.record first path
    let y := right.record second path
    match left.diagnose right first second path with
    | none => x = y
    | some (.initial u v) => x.1 = u ∧ y.1 = v ∧ u ≠ v
    | some (.step i a u v) =>
      x.1 = y.1 ∧ ∃ n, i = n+1 ∧ path[n]? = some a ∧ x.2.take n = y.2.take n ∧
        x.2[n]? = u ∧ y.2[n]? = v ∧ u ≠ v := by
  simp only [record,diagnose]
  by_cases same : left.state first.initial = right.state second.initial
  · rw [ite_eq_left same]
    have spec := left.scan_spec right first second first.initial second.initial 0 path
    cases h : left.scan right first second first.initial second.initial 0 path <;> rw [h] at spec
    case none => exact Prod.ext same spec
    case some d =>
      cases d with
      | initial => contradiction
      | step => exact ⟨same,by simpa [StepSpec] using spec⟩
  · rw [ite_eq_right same]; exact ⟨rfl,rfl,same⟩

theorem diagnose_iff (path : List A) :
    left.diagnose right first second path = none ↔
      left.record first path = right.record second path := by
  have cert := left.diagnose_sound right first second path
  cases h : left.diagnose right first second path <;> rw [h] at cert
  case none => exact iff_of_true rfl cert
  case some d =>
    apply iff_of_false (by simp)
    intro eq
    cases d with
    | initial =>
      obtain ⟨l,r,ne⟩ := cert
      exact ne (l.symm.trans ((congrArg Prod.fst eq).trans r))
    | step =>
      obtain ⟨_,n,_,_,_,l,r,ne⟩ := cert
      exact ne (l.symm.trans ((congrArg (fun p => p.2[n]?) eq).trans r))

/-- A prefix distinguishes the games exactly when it reaches the reported position. -/
theorem diagnose_first {path : List A} {d : Difference A V W}
    (hit : left.diagnose right first second path = some d) :
    d.index ≤ path.length ∧ ∀ k,
      left.record first (path.take k) ≠ right.record second (path.take k) ↔ d.index ≤ k := by
  have cert := left.diagnose_sound right first second path
  rw [hit] at cert
  cases d with
  | initial =>
    obtain ⟨l,r,ne⟩ := cert
    have diff : left.state first.initial ≠ right.state second.initial :=
      fun eq => ne (l.symm.trans (eq.trans r))
    simp [Difference.index,record,diff]
  | step i a u v =>
    obtain ⟨same,n,rfl,act,prev,l,r,ne⟩ := cert
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp act
    refine ⟨lt,fun k => ?_⟩
    dsimp only [record] at same prev l r
    simp only [record,steps_take,Prod.mk.injEq,same,true_and,Difference.index,ne_eq]
    by_cases hk : n < k
    · refine iff_of_true ?_ hk
      intro eq
      have g := congrArg (fun (xs : List (V × List W)) => xs[n]?) eq
      simp only [List.getElem?_take_of_lt hk,l,r] at g
      exact ne g
    · have eq := congrArg (List.take k) prev
      simp only [List.take_take,Nat.min_eq_left (Nat.le_of_not_lt hk)] at eq
      exact iff_of_false (fun neq => neq eq) hk

end Gamelib.Observation
