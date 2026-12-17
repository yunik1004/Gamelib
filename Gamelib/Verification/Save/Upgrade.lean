import Gamelib.Verification.Save.Conversion

/-! Check both encoders when the original checkpoint is available. -/

namespace Gamelib.Migration

/-- Report the first problem, starting with the old format's round trip. -/
inductive CheckpointIssue (S D T R : Type) where
  | source (issue : SaveCodec.Issue S D)
  | conversion (issue : ConversionIssue S T R)
  deriving DecidableEq, Repr

variable {S A E T B F D R : Type} [DecidableEq S] [DecidableEq T]
  (m : Migration S A E T B F) (source : SaveCodec S D) (target : SaveCodec T R)

/-- Compare the old save with the original state before checking migration.
Once the old state round-trips, reuse it without decoding the save again. -/
def checkpointIssue? (s : S) : Option (CheckpointIssue S D T R) :=
  match source.diagnose s with
  | some issue => some (.source issue)
  | none =>
    match m.checkedWrite target s with
    | .error issue => some (.conversion issue)
    | .ok _ => none

theorem checkpointIssue?_eq_none (s : S) :
    m.checkpointIssue? source target s = none ↔
      source.decode (source.encode s) = some s ∧
      ∃ t, m.load s = some t ∧ m.preserves s t ∧ target.decode (target.encode t) = some t := by
  have success :
      (∃ data, m.checkedWrite target s = .ok data) ↔
      ∃ t, m.load s = some t ∧ m.preserves s t ∧ target.decode (target.encode t) = some t := by
    simp only [checkedWrite_ok_iff]
    constructor
    · rintro ⟨_,t,load,progress,rfl,ok⟩
      exact ⟨t,load,progress,ok⟩
    · rintro ⟨t,load,progress,ok⟩
      exact ⟨_,t,load,progress,rfl,ok⟩
  rw [← source.diagnose_iff,← success]
  unfold checkpointIssue?
  cases source.diagnose s <;> cases m.checkedWrite target s <;> simp

theorem checkpointIssue?_source_iff (s : S) (issue : SaveCodec.Issue S D) :
    m.checkpointIssue? source target s = some (.source issue) ↔
      source.diagnose s = some issue := by
  unfold checkpointIssue?
  cases source.diagnose s <;> cases m.checkedWrite target s <;> simp

theorem checkpointIssue?_conversion_iff (s : S) (issue : ConversionIssue S T R) :
    m.checkpointIssue? source target s = some (.conversion issue) ↔
      source.decode (source.encode s) = some s ∧
        m.checkedConvert source target (source.encode s) = .error issue := by
  unfold checkpointIssue? checkedConvert
  cases h : source.diagnose s with
  | none =>
    rw [(source.diagnose_iff s).mp h]
    simp only [true_and]
    cases m.checkedWrite target s <;> simp
  | some e => simp [← source.diagnose_iff,h]

/-- A clean checkpoint supplies both codec guarantees. Compatibility still
requires the translated actions and signals to agree on reachable states. -/
theorem resume_checked (old : System S A E) (updated : System T B F)
    (ok : m.Compatible old updated) {s : S} (reach : old.Reachable s)
    (clean : m.checkpointIssue? source target s = none)
    {path : List A} {out : Change S E} (run : old.runFrom s path = some out) :
    ∃ data t final, m.checkedConvert source target (source.encode s) = .ok data ∧
      target.decode data = some t ∧ m.preserves s t ∧
      updated.runFrom t (path.flatMap m.action) = some ⟨final,out.signals.flatMap m.event⟩ ∧
      m.load out.state = some final ∧ m.preserves out.state final := by
  obtain ⟨read,t,load,keep,write⟩ := (m.checkpointIssue?_eq_none source target s).mp clean
  obtain ⟨final,finish,progress,replay⟩ := m.resume old updated ok reach load run
  exact ⟨_,t,final,(m.checkedConvert_ok_iff source target _ _).mpr
    ⟨s,t,read,load,keep,rfl,write⟩,write,keep,replay,finish,progress⟩

end Gamelib.Migration
