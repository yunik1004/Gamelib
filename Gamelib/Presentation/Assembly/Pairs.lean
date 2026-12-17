import Gamelib.Presentation.Assembly.Audit

/-! Compare mounted assets within an assembly or across two revisions. -/

namespace Gamelib

structure MountPair (I S R : Type) where
  left : MountPath I S
  right : MountPath I S
  rules : List R
  deriving DecidableEq, Repr

/-- Generate one comparison per pair of positions, earlier path first.
Empty and singleton lists generate no comparisons. -/
def MountPair.allPairs {I S R : Type} (rules : List R) :
    List (MountPath I S) → List (MountPair I S R)
  | [] => []
  | p :: ps => ps.map (fun q => ⟨p,q,rules⟩) ++ allPairs rules ps

inductive MountPairIssue (I S R : Type) where
  | invalid (problem : AssetIssue I S)
  | missingLeft (left right : MountPath I S)
  | missingRight (left right : MountPath I S)
  | rejected (left right : MountPath I S) (leftId rightId : I) (rule : R)
  deriving DecidableEq, Repr

inductive MountChangeIssue (I S R C : Type) where
  | before (issue : MountIssue I S R)
  | after (issue : MountIssue I S R)
  | comparison (issue : MountPairIssue I S C)
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] (parts : Assembly I S D)
    (test : R → Asset I D → Asset I D → Bool)

private def checkPair (after : Assembly I S D) (pair : MountPair I S R) : List (MountPairIssue I S R) :=
  let l := pair.left
  let r := pair.right
  match parts.resolve l.root l.path, after.resolve r.root r.path with
  | none, none => [.missingLeft l r, .missingRight l r]
  | none, some _ => [.missingLeft l r]
  | some _, none => [.missingRight l r]
  | some a, some b =>
    (pair.rules.filter fun rule => !test rule a b).map (.rejected l r a.id b.id ·)

/-- Compare mounted assets in the supplied direction. Both paths must resolve,
even when the pair has no rules. Structural errors take precedence. -/
def auditPairs (pairs : List (MountPair I S R)) : List (MountPairIssue I S R) :=
  match parts.issues with
  | [] => pairs.flatMap (parts.checkPair test parts)
  | errors => errors.map .invalid

def MeetsAcross (after : Assembly I S D) (pair : MountPair I S R) : Prop :=
  ∃ a b, parts.resolve pair.left.root pair.left.path = some a ∧
    after.resolve pair.right.root pair.right.path = some b ∧
    ∀ r ∈ pair.rules, test r a b

def MeetsPair (pair : MountPair I S R) : Prop := parts.MeetsAcross test parts pair

private theorem checkPair_iff (after : Assembly I S D) (pair : MountPair I S R) :
    parts.checkPair test after pair = [] ↔ parts.MeetsAcross test after pair := by
  unfold checkPair MeetsAcross
  dsimp only
  cases parts.resolve pair.left.root pair.left.path <;>
    cases after.resolve pair.right.root pair.right.path <;>
      simp [List.filter_eq_nil_iff]

theorem auditPairs_iff (pairs : List (MountPair I S R)) :
    parts.auditPairs test pairs = [] ↔
      parts.issues = [] ∧ ∀ pair ∈ pairs, parts.MeetsPair test pair := by
  unfold auditPairs MeetsPair
  cases parts.issues <;> simp [List.flatMap_eq_nil_iff,checkPair_iff]

theorem auditPairs_allPairs_iff (rules : List R) (paths : List (MountPath I S)) :
    parts.auditPairs test (MountPair.allPairs rules paths) = [] ↔
      parts.issues = [] ∧ paths.Pairwise (fun p q => parts.MeetsPair test ⟨p,q,rules⟩) := by
  rw [auditPairs_iff]
  apply and_congr_right
  intro _
  induction paths with
  | nil => simp [MountPair.allPairs]
  | cons p ps ih =>
    simp only [MountPair.allPairs,List.forall_mem_append,List.forall_mem_map,
      List.pairwise_cons,ih]

variable {B : Type} (after : Assembly I S D) (accept : B → Asset I D → Bool)
  (beforeRules afterRules : List (MountSpec I S B)) (pairs : List (MountPair I S R))

/-- Audit each snapshot once. Compare earlier left paths against later
right paths only after both snapshots satisfy their own rules. -/
def auditChange : List (MountChangeIssue I S B R) :=
  let issues := (parts.audit accept beforeRules).map MountChangeIssue.before ++
    (after.audit accept afterRules).map MountChangeIssue.after
  if issues.isEmpty then
    (pairs.flatMap (parts.checkPair test after)).map MountChangeIssue.comparison
  else issues

theorem auditChange_iff :
    parts.auditChange test after accept beforeRules afterRules pairs = [] ↔
      parts.audit accept beforeRules = [] ∧ after.audit accept afterRules = [] ∧
        ∀ pair ∈ pairs, parts.MeetsAcross test after pair := by
  unfold auditChange
  dsimp only
  split <;> simp [List.flatMap_eq_nil_iff,checkPair_iff] at * <;> grind

end Assembly
end Gamelib
