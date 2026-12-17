import Gamelib.Verification.Save.Conversion

/-! Check a batch of stored records in order and locate failed conversions. -/

namespace Gamelib.Migration

variable {S A E T B F D R : Type} [DecidableEq T] (m : Migration S A E T B F)
  (source : SaveCodec S D) (target : SaveCodec T R)

private def convertFrom (offset : Nat) (rev : List R) :
    List D → Except (Nat × ConversionIssue S T R) (List R)
  | [] => .ok rev.reverse
  | d :: ds =>
    match m.checkedConvert source target d with
    | .error issue => .error (offset,issue)
    | .ok result => convertFrom (offset+1) (result :: rev) ds

/-- Convert records in input order, keeping duplicates. Stop at the first failure
and return its zero-based index and reason without any partial result. -/
def checkedBatch (records : List D) := m.convertFrom source target 0 [] records

private def issueAt (row : D × Nat) :=
  match m.checkedConvert source target row.1 with
  | .ok _ => none
  | .error issue => some (row.2,issue)

/-- Check every record and list the first failed stage of each unsuccessful
conversion in input order, with the original zero-based record index. -/
def conversionIssues (records : List D) :=
  records.zipIdx.filterMap (m.issueAt source target)

theorem mem_conversionIssues (records : List D) (i : Nat) (issue : ConversionIssue S T R) :
    (i,issue) ∈ m.conversionIssues source target records ↔
      ∃ d, records[i]? = some d ∧ m.checkedConvert source target d = .error issue := by
  simp only [conversionIssues,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  apply exists_congr
  intro d
  cases h : m.checkedConvert source target d <;> simp [issueAt,h] <;> grind

private theorem convertFrom_ok_iff (offset : Nat) (rev : List R) (records : List D)
    (results : List R) :
    m.convertFrom source target offset rev records = .ok results ↔
      rev.reverse.map Except.ok ++ records.map (m.checkedConvert source target) =
        results.map Except.ok := by
  induction records generalizing offset rev with
  | nil =>
    simp only [convertFrom,Except.ok.injEq,List.map_nil,List.append_nil]
    constructor
    · rintro rfl; rfl
    · intro h
      simpa [show (Except.toOption ∘ Except.ok : R → Option R) = some from rfl] using
        congrArg (List.filterMap Except.toOption) h
  | cons d ds ih =>
    cases h : m.checkedConvert source target d with
    | ok r => simp [convertFrom,h,ih]
    | error issue =>
      simp only [convertFrom,h,List.map_cons]
      have bad : (Except.error issue : Except _ R) ∉ results.map Except.ok := by simp
      grind

theorem checkedBatch_ok_iff (records : List D) (results : List R) :
    m.checkedBatch source target records = .ok results ↔
      records.map (m.checkedConvert source target) = results.map Except.ok := by
  simpa [checkedBatch] using m.convertFrom_ok_iff source target 0 [] records results

private theorem convertFrom_bound (offset : Nat) (rev : List R) (records : List D)
    (i : Nat) (issue : ConversionIssue S T R)
    (fail : m.convertFrom source target offset rev records = .error (i,issue)) :
    offset ≤ i := by
  induction records generalizing offset rev with
  | nil => contradiction
  | cons d ds ih =>
    cases h : m.checkedConvert source target d with
    | error e => simp [convertFrom,h] at fail; omega
    | ok r =>
      have := ih (offset+1) (r :: rev) (by simpa [convertFrom,h] using fail)
      omega

private theorem convertFrom_error_iff (offset : Nat) (rev : List R) (records : List D)
    (i : Nat) (issue : ConversionIssue S T R) :
    m.convertFrom source target offset rev records = .error (offset+i,issue) ↔
      (∃ d, records[i]? = some d ∧ m.checkedConvert source target d = .error issue) ∧
      ∀ d ∈ records.take i, ∃ result, m.checkedConvert source target d = .ok result := by
  induction records generalizing offset rev i with
  | nil => simp [convertFrom]
  | cons d ds ih =>
    cases h : m.checkedConvert source target d with
    | error e => cases i <;> simp [convertFrom,h]
    | ok r =>
      cases i with
      | zero =>
        simp [convertFrom,h]
        intro fail
        have := m.convertFrom_bound source target _ _ _ _ _ fail
        omega
      | succ i =>
        rw [convertFrom,h]
        rw [show offset + i.succ = offset + 1 + i by omega]
        simpa [h] using ih (offset+1) (r :: rev) i

theorem checkedBatch_error_iff (records : List D) (i : Nat) (issue : ConversionIssue S T R) :
    m.checkedBatch source target records = .error (i,issue) ↔
      (∃ d, records[i]? = some d ∧ m.checkedConvert source target d = .error issue) ∧
      ∀ d ∈ records.take i, ∃ result, m.checkedConvert source target d = .ok result := by
  simpa [checkedBatch] using m.convertFrom_error_iff source target 0 [] records i issue

theorem checkedBatch_error_iff_head (records : List D) (i : Nat) (issue : ConversionIssue S T R) :
    m.checkedBatch source target records = .error (i,issue) ↔
      (m.conversionIssues source target records).head? = some (i,issue) := by
  suffices ∀ offset rev, m.convertFrom source target offset rev records = .error (i,issue) ↔
      ((records.zipIdx offset).filterMap (m.issueAt source target)).head? = some (i,issue) from
    this 0 []
  induction records with
  | nil => simp [convertFrom]
  | cons d ds ih =>
    intro offset rev
    cases h : m.checkedConvert source target d with
    | error e => simp [convertFrom,List.zipIdx_cons,issueAt,h]
    | ok r =>
      simp only [convertFrom,h,List.zipIdx_cons,List.filterMap_cons,issueAt]
      exact ih _ _

end Gamelib.Migration
