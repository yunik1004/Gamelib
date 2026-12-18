import Gamelib.Logic.Specification
import Gamelib.Core.Foundation.Types

/-! Record project requirements, proof scope and executable examples under stable keys. -/

namespace Gamelib.DesignDoc

/-- Proofs cover the declared domain. Samples cover only the supplied cases. -/
inductive Evidence {D : Type} (rule : Requirement D) where
  | pending
  | sampleWith (reference : String) (cases : List D) (dec : DecidablePred rule.holds)
  | proof (reference : String) (valid : ∀ d, rule.holds d)

/-- Failed indices refer to the original zero-based sample order. -/
inductive Status where
  | unchecked
  | tested (source : String) (count : Nat) (failed : List Nat)
  | proved (source : String)
  deriving Repr, DecidableEq

variable {D K : Type} {rule : Requirement D}

def Evidence.sample (source : String) (cases : List D) [dec : DecidablePred rule.holds] : Evidence rule :=
  .sampleWith source cases dec

def Evidence.status : Evidence rule → Status
  | .pending => .unchecked
  | .sampleWith source cases dec =>
    letI := dec
    if cases.isEmpty then .unchecked
    else .tested source cases.length
      (cases.zipIdx.filterMap fun (d,i) => if rule.holds d then none else some i)
  | .proof source _ => .proved source

theorem Evidence.proved_all (ev : Evidence rule) {source : String}
    (h : ev.status = .proved source) : ∀ d, rule.holds d := by
  cases ev with
  | proof _ valid => exact valid
  | pending => simp [status] at h
  | sampleWith => simp [status] at h; grind

/-- Recheck every proposed change against all supplied subsystem checks. -/
def repairs (checks : List (Check D)) (candidates : List (K × D)) :=
  candidates.filter fun (_,d) => Check.passes checks d

theorem mem_repairs (checks : List (Check D)) (candidates : List (K × D)) (k : K) (d : D) :
    (k,d) ∈ repairs checks candidates ↔ (k,d) ∈ candidates ∧ ∀ c ∈ checks, c.test d := by
  simp [repairs,Check.passes,List.all_eq_true]

/-- Only the evidence adapters create assessments. A display status by itself
cannot mark a requirement as proved. -/
structure Assessment where
  private mk ::
  status : Status
  deriving Repr, DecidableEq

inductive Content where
  | declaration
  | requirement (assessment : Assessment)
  | asset (revision : String)
  | parameter (amount : Rat) (unit : String)
  deriving Repr, DecidableEq

/-- Dependencies point from a consumer to the keys it uses. Keys identify
entries across revisions, even when the display label changes. -/
structure Row (K : Type) where
  key : K
  label : String
  content : Content
  uses : List K := []
  revision : String := ""
  deriving Repr, DecidableEq

/-- Derive a report entry from evidence for this specific predicate. -/
def requirement (key : K) (r : Requirement D) (e : Evidence r) (uses : List K := []) :
    Row K := {key, label := r.label, content := .requirement ⟨e.status⟩, uses}

/-- Attach the input order and failed indices of an executable subsystem check. -/
def checked (key : K) (rule : Check D) (reference : String) (cases : List D)
    (uses : List K := []) : Row K :=
  requirement key rule.toRequirement (.sampleWith reference cases
    (fun d => inferInstanceAs (Decidable (rule.test d = true)))) uses

/-- Project a tagged quantity into the unit chosen by this column. -/
def parameter {U : Type} (key : K) (label unit : String) (value : Quantity U Rat) : Row K :=
  { key, label, content := .parameter value.value unit }

/-- Assets and parameters do not count as rules. -/
structure Coverage where
  proved : Nat := 0
  sampled : Nat := 0
  failed : Nat := 0
  unchecked : Nat := 0
  deriving Repr, DecidableEq

def Content.status? : Content → Option Status
  | .requirement a => some a.status
  | _ => none

def coverage (rows : List (Row K)) : Coverage :=
  rows.foldl (fun c r => match r.content.status? with
    | some (.proved _) => { c with proved := c.proved + 1 }
    | some (.tested _ 0 _) | some .unchecked =>
      { c with unchecked := c.unchecked + 1 }
    | some (.tested _ _ []) => { c with sampled := c.sampled + 1 }
    | some (.tested ..) => { c with failed := c.failed + 1 }
    | _ => c) {}

end Gamelib.DesignDoc
