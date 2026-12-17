import Gamelib.Core.Foundation.Sum

/-! Format text from literals and slots, then bound or measure its display size. -/

namespace Gamelib

inductive TextPart (V : Type) where
  | literal (text : String)
  | slot (name : V)
  deriving DecidableEq, Repr

namespace TextPart
variable {V : Type}

def slots (parts : List (TextPart V)) : List V :=
  parts.filterMap fun
    | .literal _ => none
    | .slot v => some v

def format (parts : List (TextPart V)) (value : V → String) : String :=
  String.join (parts.map fun
    | .literal text => text
    | .slot v => value v)

/-- Count each occurrence of a slot against its own value budget. -/
def extent (parts : List (TextPart V)) (measure : String → Nat) (cap : V → Nat) : Nat :=
  sumBy (fun
    | .literal text => measure text
    | .slot v => cap v) parts

/-- A subadditive metric bounds the assembled string by the sum of part budgets. -/
theorem format_le (parts : List (TextPart V)) (value : V → String) (measure : String → Nat)
    (cap : V → Nat) (empty : measure "" = 0)
    (append : ∀ x y, measure (x ++ y) ≤ measure x + measure y)
    (bounded : ∀ v ∈ slots parts, measure (value v) ≤ cap v) :
    measure (format parts value) ≤ extent parts measure cap := by
  induction parts with
  | nil => simp [format,extent,empty]
  | cons part parts ih =>
    cases part with
    | literal text =>
      change ∀ v ∈ slots parts, measure (value v) ≤ cap v at bounded
      simp only [format,List.map_cons,String.join_cons,extent,sumBy_eq,List.sum_cons]
      exact Nat.le_trans (append _ _) (Nat.add_le_add_left (ih bounded) _)
    | slot v =>
      change ∀ i ∈ v :: slots parts, measure (value i) ≤ cap i at bounded
      rw [List.forall_mem_cons] at bounded
      simp only [format,List.map_cons,String.join_cons,extent,sumBy_eq,List.sum_cons]
      exact Nat.le_trans (append _ _) (Nat.add_le_add bounded.1 (ih bounded.2))

/-- Exact slot lengths give the exact character count of the assembled label. -/
theorem format_length_eq (parts : List (TextPart V)) (value : V → String) (size : V → Nat)
    (exactSize : ∀ v ∈ slots parts, (value v).length = size v) :
    (format parts value).length = extent parts String.length size := by
  induction parts with
  | nil => rfl
  | cons part parts ih =>
    cases part with
    | literal text =>
      simp only [format,List.map_cons,String.join_cons,String.length_append,extent,sumBy_eq,List.sum_cons]
      exact congrArg (text.length + ·) (ih exactSize)
    | slot v =>
      change ∀ i ∈ v :: slots parts, (value i).length = size i at exactSize
      rw [List.forall_mem_cons] at exactSize
      simp only [format,List.map_cons,String.join_cons,String.length_append,extent,sumBy_eq,List.sum_cons]
      rw [exactSize.1]
      exact congrArg (size v + ·) (ih exactSize.2)

theorem format_length_le (parts : List (TextPart V)) (value : V → String) (cap : V → Nat)
    (bounded : ∀ v ∈ slots parts, (value v).length ≤ cap v) :
    (format parts value).length ≤ extent parts String.length cap :=
  format_le parts value String.length cap rfl (by intros; simp) bounded

theorem format_bytes_le (parts : List (TextPart V)) (value : V → String) (cap : V → Nat)
    (bounded : ∀ v ∈ slots parts, (value v).utf8ByteSize ≤ cap v) :
    (format parts value).utf8ByteSize ≤ extent parts String.utf8ByteSize cap :=
  format_le parts value String.utf8ByteSize cap rfl (by intros; simp) bounded

end TextPart

/-- Measure the final display string using the caller's font, code point or cell metric. -/
def textFits (measure : String → Nat) (limit : Nat) (value : String) : Bool :=
  measure value ≤ limit

end Gamelib
