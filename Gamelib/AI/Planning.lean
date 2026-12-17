import Gamelib.Verification.Reachability.Explore

namespace Gamelib

/-- Stateless behavior trees. A leaf can complete, fail, or request an action this tick. -/
inductive Status (A : Type) where
  | success | failure | running (action : A)
  deriving Repr, DecidableEq

abbrev Behavior (S A : Type) := S → Status A

namespace Behavior
variable {S A : Type}

def condition (test : S → Bool) : Behavior S A :=
  fun s => if test s then .success else .failure

def sequence (children : List (Behavior S A)) : Behavior S A :=
  fun s => (children.findSome? fun child => match child s with
    | .success => none
    | result => some result).getD .success

def selector (children : List (Behavior S A)) : Behavior S A :=
  fun s => (children.findSome? fun child => match child s with
    | .failure => none
    | result => some result).getD .failure

/-- Ties keep the first enabled action. -/
def utility (actions : List A) (score : S → A → Option Int) : Behavior S A :=
  fun s => Id.run do
    let mut best : Option (A × Int) := none
    for a in actions do
      if let some v := score s a then
        if best.all (fun b => b.2 < v) then best := some (a,v)
    return best.elim .failure (fun b => .running b.1)

private def eligible (b : Behavior S A) (s : S) :=
  match b s with
  | .failure => false
  | _ => true

private def shadowAt (children : List (Behavior S A)) (states : List S)
    (row : Behavior S A × Nat) :=
  let enabled := states.filter (eligible row.1)
  if !enabled.isEmpty && enabled.all (fun s => (children.take row.2).any (eligible · s))
  then some row.2 else none

/-- Return the zero-based indices of children that can act in at least one
sampled state but lose to an earlier child in every state where they can act. -/
def shadowed (children : List (Behavior S A)) (states : List S) :=
  children.zipIdx.filterMap (shadowAt children states)

-- A child wins exactly the states it accepts that no earlier child accepted.
private def scan (openStates covered : List S) (i : Nat) (rev : List Nat) :
    List (Behavior S A) → List Nat
  | [] => rev.reverse
  | b :: bs =>
    let (wins,rest) := openStates.partition (eligible b)
    let hidden := wins.isEmpty && covered.any (eligible b)
    scan rest (wins.reverseAux covered) (i+1) (if hidden then i :: rev else rev) bs

private theorem scan_eq (states openStates covered : List S) (rev : List Nat)
    (prior bs : List (Behavior S A))
    (free : ∀ s, s ∈ openStates ↔ s ∈ states ∧ ¬prior.any (eligible · s))
    (taken : ∀ s, s ∈ covered ↔ s ∈ states ∧ prior.any (eligible · s)) :
    scan openStates covered prior.length rev bs =
      rev.reverse ++ (bs.zipIdx prior.length).filterMap (shadowAt (prior ++ bs) states) := by
  induction bs generalizing prior openStates covered rev with
  | nil => simp [scan]
  | cons b bs ih =>
    have test : ((openStates.filter (eligible b)).isEmpty && covered.any (eligible b)) =
        (!(states.filter (eligible b)).isEmpty &&
          (states.filter (eligible b)).all fun s => prior.any (eligible · s)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff,List.any_eq_true,
        List.all_eq_true,List.mem_filter,Bool.not_eq_true',List.isEmpty_eq_false_iff,ne_eq,free,taken]
      grind
    have next := ih (openStates.filter (not ∘ eligible b))
      ((openStates.filter (eligible b)).reverseAux covered) (prior := prior ++ [b])
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
      List.append_assoc,List.singleton_append] at next
    have go := fun rev => next rev (by simp [free]; grind)
      (by simp [List.reverseAux_eq,free,taken]; grind)
    rw [scan,List.partition_eq_filter_filter,List.zipIdx_cons,List.filterMap_cons]
    simp only [go,shadowAt,List.take_left,test]
    split <;> simp

private def shadowedTR (children : List (Behavior S A)) (states : List S) :=
  scan states [] 0 [] children

@[csimp] private theorem shadowed_eq : @shadowed = @shadowedTR := by
  funext S A children states
  simpa [shadowed,shadowedTR] using
    (scan_eq states states [] [] [] children (by simp) (by simp)).symm

end Behavior

namespace System
variable {S A E : Type} (m : System S A E)

/-- Goal-oriented planning for unit-cost actions. The search follows actual preconditions. -/
def plan [BEq S] [Hashable S] (choices : List A) (goal : S) (limit : Nat) :=
  m.routeTo choices limit (· == goal)

def invalidActions (policy : Behavior S A) (states : List S) :=
  states.filterMap fun s => match policy s with
    | .running a => if (m.step s a).isNone then some (s,a) else none
    | _ => none

end System
end Gamelib
