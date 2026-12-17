import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Feedback.Lag

/-! Compare the signed lag between two sets of accepted cues. -/

namespace Gamelib.CueRule

/-- Zero-based positions in the recording and the target tick minus the source tick. -/
structure LagIssue where
  sourceIndex : Nat
  targetIndex : Nat
  actual : Int
  deriving DecidableEq, Repr

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (source target : CueRule E C I) (trace : Timeline Nat (Cue E C I)) (lag : Interval Int)

/-- Report every accepted pair outside the inclusive lag interval. Visit sources
in recording order and targets in recording order for each source. Keep duplicates
and pair a cue with itself if both rules accept it. Check counts separately with
`CueRule.satisfied` because an absent source or target gives no pairs. -/
def lagIssues : List LagIssue :=
  let rows := trace.zipIdx
  let sources := rows.filter fun (a,_) => source.accepts a
  let targets := rows.filter fun (b,_) => target.accepts b
  sources.flatMap fun (a,i) =>
    targets.filterMap fun (b,j) =>
      let actual := (b.atTime : Int) - a.atTime
      if lag.contains actual then none else some ⟨i,j,actual⟩

-- Each block covers adjacent accepted targets in recording order.
private inductive Block where
  | leaf (tick index : Nat)
  | branch (lo hi : Nat) (left right : Block)

private def Block.bounds : Block → Nat × Nat
  | .leaf t _ => (t,t)
  | .branch lo hi _ _ => (lo,hi)

private def Block.rows : Block → List (Nat × Nat)
  | .leaf t j => [(t,j)]
  | .branch _ _ l r => l.rows ++ r.rows

private def violation (t i : Nat) (row : Nat × Nat) : Option LagIssue :=
  let delta := (row.1 : Int) - t
  if lag.contains delta then none else some ⟨i,row.2,delta⟩

private def Block.emit (lag : Interval Int) (t i : Nat) : Block → List LagIssue → List LagIssue
  | .leaf u j, acc =>
    match violation lag t i (u,j) with
    | none => acc
    | some issue => issue :: acc
  | .branch lo hi l r, acc =>
    if fitsLag lag t (some (lo,hi)) then acc
    else l.emit lag t i (r.emit lag t i acc)

private def Block.Sound (b : Block) : Prop :=
  (∀ row ∈ b.rows, b.bounds.1 ≤ row.1 ∧ row.1 ≤ b.bounds.2) ∧
  ∀ lag t i acc, b.emit lag t i acc = b.rows.filterMap (violation lag t i) ++ acc

private abbrev Chunk := { b : Block // b.Sound }

private def singleton (row : Nat × Nat) : Chunk :=
  ⟨.leaf row.1 row.2,by
    constructor
    · simp [Block.rows,Block.bounds]
    · intro lag t i acc
      cases h : violation lag t i (row.1,row.2) <;> simp [Block.rows,Block.emit,h]⟩

private def join (l r : Chunk) : Chunk :=
  let lo := min l.val.bounds.1 r.val.bounds.1
  let hi := max l.val.bounds.2 r.val.bounds.2
  let b := Block.branch lo hi l.val r.val
  have inside : ∀ row ∈ b.rows, lo ≤ row.1 ∧ row.1 ≤ hi := by
    intro row mem
    simp only [b,Block.rows,List.mem_append] at mem
    unfold lo hi
    cases mem with
    | inl m => have := l.property.1 _ m; omega
    | inr m => have := r.property.1 _ m; omega
  ⟨b,inside,by
    intro lag t i acc
    rw [Block.emit]
    split
    · rename_i fits
      simp only [fitsLag,decide_eq_true_eq] at fits
      rw [List.filterMap_eq_nil_iff.mpr (by
        intro row mem
        have := inside row mem
        unfold violation
        exact ite_eq_left (by unfold Interval.contains; omega)),List.nil_append]
    · simp only [b,Block.rows,List.filterMap_append,l.property.2,r.property.2,List.append_assoc]⟩

-- One slot per power of two. A carry joins adjacent blocks of the same size.
private abbrev Forest := List (Option Chunk)

private def carry (b : Chunk) : Forest → Forest
  | [] => [some b]
  | none :: rest => some b :: rest
  | some a :: rest => none :: carry (join b a) rest

private def flattenBlocks (bs : Forest) :=
  bs.flatMap fun slot => slot.toList.flatMap fun b => b.val.rows

private theorem carry_rows (b : Chunk) (bs : Forest) :
    flattenBlocks (carry b bs) = b.val.rows ++ flattenBlocks bs := by
  induction bs generalizing b with
  | nil => simp [carry,flattenBlocks]
  | cons a rest ih =>
    cases a with
    | none => simp [carry,flattenBlocks]
    | some a =>
      change flattenBlocks (carry (join b a) rest) = _
      rw [ih]
      simp [flattenBlocks,join,Block.rows]

private def blocks (xs : List (Nat × Nat)) : Forest :=
  xs.foldr (fun row bs => carry (singleton row) bs) []

private theorem blocks_rows (xs : List (Nat × Nat)) :
    flattenBlocks (blocks xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change flattenBlocks (carry (singleton x) (blocks xs)) = _
    rw [carry_rows,ih]
    rfl

private def reportBlocks (bs : Forest) (t i : Nat) :=
  bs.foldr (fun slot acc => slot.elim acc fun b => b.val.emit lag t i acc) []

private theorem reportBlocks_eq (bs : Forest) (t i : Nat) :
    reportBlocks lag bs t i = (flattenBlocks bs).filterMap (violation lag t i) := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    cases a with
    | none => exact ih
    | some b =>
      change b.val.emit lag t i (reportBlocks lag bs t i) = _
      rw [b.property.2,ih]
      simp [flattenBlocks,List.filterMap_append]

private abbrev Entry (E C I : Type) := Timed Nat (Cue E C I) × Nat

-- Scan at most two failing rows directly. Otherwise build the index once
-- outside the source loop and reuse it for the entire report.
private def checkTargets (targets failures : List (Entry E C I)) : List LagIssue :=
  if failures.tail.tail.isEmpty then
    failures.flatMap fun (a,i) =>
      targets.filterMap fun row => violation lag a.atTime i (row.1.atTime,row.2)
  else
    let index := blocks (targets.map fun row => (row.1.atTime,row.2))
    failures.flatMap fun (a,i) => reportBlocks lag index a.atTime i

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem checkTargets_eq (targets failures : List (Entry E C I)) :
    checkTargets lag targets failures = failures.flatMap fun (a,i) =>
      targets.filterMap fun row => violation lag a.atTime i (row.1.atTime,row.2) := by
  unfold checkTargets
  split
  · rfl
  · simp only [reportBlocks_eq,blocks_rows,List.filterMap_map]
    rfl

-- Compute both endpoints on the filtered rows, so each rule checks each
-- cue only once. Keep the unsorted targets for reporting original indices.
private def sparseIssues : List LagIssue :=
  let rows := trace.zipIdx
  let targets := rows.filter fun (b,_) => target.accepts b
  if h : targets = [] then [] else
    let time := fun row => (row : Timed Nat (Cue E C I) × Nat).1.atTime
    let lo := time (targets.minOn time h)
    let hi := time (targets.maxOn time h)
    let failures := rows.filter fun (a,_) =>
      source.accepts a && !fitsLag lag a.atTime (some (lo,hi))
    checkTargets lag targets failures

@[csimp] private theorem lagIssues_fast : @lagIssues = @sparseIssues := by
  funext E C I _ _ _ source target trace lag
  unfold lagIssues sparseIssues
  dsimp only
  generalize trace.zipIdx.filter (fun (b,_) => target.accepts b) = targets
  split
  · rename_i empty
    simp [empty]
  · rename_i nonempty
    have fuse (bounds : Option (Nat × Nat)) :
        trace.zipIdx.filter (fun (a,_) => source.accepts a && !fitsLag lag a.atTime bounds) =
          (trace.zipIdx.filter fun (a,_) => source.accepts a).filter
            (fun (a,_) => !fitsLag lag a.atTime bounds) := by
      simp only [List.filter_filter,Bool.and_comm]
    rw [checkTargets_eq,fuse]
    generalize trace.zipIdx.filter (fun (a,_) => source.accepts a) = sources
    induction sources with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨a,i⟩ := x
      simp only [List.filter_cons,List.flatMap_cons,ih]
      split
      · rfl
      rename_i safe
      apply (congrArg (· ++ _) _).trans (List.nil_append _)
      apply List.filterMap_eq_nil_iff.mpr
      rintro ⟨b,j⟩ mem
      let time := fun row => (row : Timed Nat (Cue E C I) × Nat).1.atTime
      have lower := List.apply_minOn_le_of_mem (f := time) mem
      have upper := List.le_apply_maxOn_of_mem (f := time) mem
      simp [fitsLag] at safe
      dsimp only [time] at lower upper
      dsimp only
      exact ite_eq_left (by unfold Interval.contains; omega)

theorem mem_lagIssues (issue : LagIssue) :
    issue ∈ source.lagIssues target trace lag ↔
      ∃ a b, trace[issue.sourceIndex]? = some a ∧ trace[issue.targetIndex]? = some b ∧
        source.accepts a ∧ target.accepts b ∧
        issue.actual = (b.atTime : Int) - a.atTime ∧ ¬lag.contains issue.actual := by
  simp only [lagIssues,List.mem_flatMap,List.mem_filterMap,Prod.exists,List.mem_filter,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨a,i,⟨ha,sa⟩,b,j,⟨hb,tb⟩,hit⟩
    split at hit
    · contradiction
    · rename_i bad
      cases hit
      exact ⟨a,b,ha,hb,sa,tb,rfl,bad⟩
  · rintro ⟨a,b,ha,hb,sa,tb,eq,bad⟩
    exact ⟨a,issue.sourceIndex,⟨ha,sa⟩,b,issue.targetIndex,⟨hb,tb⟩,by
      rw [← eq,ite_eq_right bad]⟩

theorem lagIssues_eq_nil_iff :
    source.lagIssues target trace lag = [] ↔
      ∀ a ∈ trace, source.accepts a → ∀ b ∈ trace, target.accepts b →
        lag.contains ((b.atTime : Int) - a.atTime) := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro empty a ha sa b hb tb
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
    apply Decidable.byContradiction
    intro bad
    exact empty ⟨i,j,(b.atTime : Int) - a.atTime⟩
      ((source.mem_lagIssues target trace lag _).mpr ⟨a,b,hi,hj,sa,tb,rfl,bad⟩)
  · intro ok issue mem
    obtain ⟨a,b,ha,hb,sa,tb,eq,bad⟩ := (source.mem_lagIssues target trace lag issue).mp mem
    rw [eq] at bad
    exact bad (ok a (List.mem_of_getElem? ha) sa b (List.mem_of_getElem? hb) tb)

end Gamelib.CueRule
