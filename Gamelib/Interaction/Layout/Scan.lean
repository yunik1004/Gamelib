import Gamelib.Time.BookingScan
import Gamelib.Verification.Assignment.Choices.Validation

/-! Skip later bookings once their starts reach the end of the current window.
Scan the original order when the schedule is unsorted. -/

namespace Gamelib.LayoutScan
open Assignment
open Assignment.Internal (rowIssue? pairIssue? rowIssues pairs pairs_eq)

private abbrev Entry (I T C : Type) := (Booking I T × C) × Nat

variable {I T C : Type}
  (clear : Booking I T × C → Booking I T × C → Bool)
  (apart : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b)

open BookingScan.Internal (start)

include apart in
private theorem skip (a b : Entry I T C) (h : a.1.1.slot.stop ≤ b.1.1.slot.start) :
    pairIssue? clear a b = none := by simp [pairIssue?,apart _ _ h]

private theorem pairs_same (xs : List (Entry I T C)) :
    BookingScan.Internal.pairs (pairIssue? clear) xs = pairs clear xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [BookingScan.Internal.pairs,pairs,ih]

/-- Check separation for a complete list of placements, without testing option
membership or requiring equality on slot values. -/
def separated (ps : List (Booking I T × C))
    (_apart : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  BookingScan.separated clear ps _apart

theorem separated_iff (ps : List (Booking I T × C))
    (bound : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :
    separated clear ps bound ↔ ps.Pairwise (fun a b => clear a b) := by
  exact BookingScan.separated_iff clear ps bound

variable (options : Booking I T → List C) (fits : Booking I T × C → Bool)
  [DecidableEq C] (items : List (Booking I T)) (slots : List C)

/-- Collect failures in input order, limiting pair comparisons on chronological schedules.
Use with a compatibility test that accepts disjoint windows. -/
private def scanAll : List ChoiceIssue :=
  if items.length ≠ slots.length then [.count items.length slots.length] else
    let ps := items.zipWith Prod.mk slots
    let errors := rowIssues options fits ps
    if errors.isEmpty then
      let xs := ps.zipIdx
      BookingScan.Internal.collect (pairIssue? clear) (TimeOrder.check start xs) [] xs
    else errors

include apart in
private theorem scanAll_eq :
    scanAll clear options fits items slots = choiceIssues clear options fits items slots := by
  unfold scanAll choiceIssues
  split
  · rfl
  dsimp only
  split
  · rw [BookingScan.Internal.collect_eq _ (skip clear apart) _ _ _ (TimeOrder.check_iff ..).mp]
    rw [pairs_same]
    exact pairs_eq clear _ _ 0 List.drop_zero
  · rfl

/-- Stop at the first failure. The same condition on disjoint windows applies as for `issues`. -/
private def scanFirst : Option ChoiceIssue :=
  if items.length ≠ slots.length then some (.count items.length slots.length) else
    let xs := (items.zipWith Prod.mk slots).zipIdx
    match xs.findSome? (rowIssue? options fits) with
    | some hit => some hit
    | none => BookingScan.Internal.first (pairIssue? clear) (TimeOrder.check start xs) xs

include apart in
private theorem scanFirst_eq :
    scanFirst clear options fits items slots = (scanAll clear options fits items slots).head? := by
  unfold scanFirst scanAll
  split
  · rfl
  dsimp only
  rw [← List.head?_filterMap]
  unfold rowIssues
  cases (items.zipWith Prod.mk slots).zipIdx.filterMap (rowIssue? options fits) with
  | nil =>
    simp only [List.head?_nil,List.isEmpty_nil,ite_true]
    rw [BookingScan.Internal.first_eq _ (skip clear apart) _ _ (TimeOrder.check_iff ..).mp,
      BookingScan.Internal.collect_eq _ (skip clear apart) _ _ _ (TimeOrder.check_iff ..).mp]
    rfl
  | cons => rfl

/-- Collect assignment issues in input order. The compatibility rule must
accept a booking that ends before or at the start of the next one. -/
def issues (_apart : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  choiceIssues clear options fits items slots

/-- Stop at the first assignment issue, preserving the original indices. -/
def firstIssue? (_apart : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  firstChoiceIssue? clear options fits items slots

/-- Validate a placement without collecting its failures. -/
def check (_apart : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  checkChoices clear options fits items slots

private def allFast (_apart : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  scanAll clear options fits items slots

private def firstFast (_apart : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  scanFirst clear options fits items slots

private def checkFast (_apart : ∀ a b, a.1.slot.stop ≤ b.1.slot.start → clear a b) :=
  (scanFirst clear options fits items slots).isNone

@[csimp] private theorem issues_fast : @issues = @allFast := by
  funext I T C clear options fits inst items slots apart
  exact (scanAll_eq clear apart options fits items slots).symm

@[csimp] private theorem firstIssue_fast : @firstIssue? = @firstFast := by
  funext I T C clear options fits inst items slots apart
  rw [firstIssue?,firstFast,scanFirst_eq clear apart,scanAll_eq clear apart,firstChoiceIssue?_eq]

@[csimp] private theorem check_fast : @check = @checkFast := by
  funext I T C clear options fits inst items slots apart
  apply Bool.eq_iff_iff.mpr
  rw [check,checkFast,scanFirst_eq clear apart,scanAll_eq clear apart,
    Option.isNone_iff_eq_none,List.head?_eq_none_iff,choiceIssues_eq_nil_iff]

end Gamelib.LayoutScan
