import Gamelib.Simulation.Dynamics.Basic
namespace Gamelib

/-- Rows are evaluated in order for transitions, outcomes and event mappings. -/
structure Clause (Input Output : Type) where
  label : String
  accepts : Input → Bool
  produce : Input → Output

abbrev Decision (I O : Type) := List (Clause I O)

variable {I O : Type}
def onValue (label : String) (condition : I → Bool) (value : O) : Clause I O :=
  ⟨label,condition,fun _ => value⟩

namespace Decision

def explain (rows : Decision I O) (input : I) : Option (String × O) := do
  let row ← rows.find? (fun r => r.accepts input)
  return (row.label,row.produce input)

def run (rows : Decision I O) (input : I) : Option O :=
  (explain rows input).map Prod.snd

def allOutputs (rows : Decision I O) (input : I) : List O :=
  rows.filterMap fun r => if r.accepts input then some (r.produce input) else none

def labels (rows : Decision I O) (input : I) : List String :=
  (rows.filter (fun r => r.accepts input)).map Clause.label

structure Audit (I : Type) where
  gaps : List I
  overlaps : List (I × List String)
  unused : List String
  duplicates : List String
  deriving Repr

/-- An unused row never wins priority on the supplied inputs. -/
def audit (rows : Decision I O) (inputs : List I) : Audit I :=
  let indexed := rows.zipIdx
  let cases := inputs.map fun x =>
    (x, indexed.filterMap fun (row,i) =>
      if row.accepts x then some (i,row.label) else none)
  let names := rows.map Clause.label
  let chosen := cases.filterMap fun (_,hits) => hits.head?.map Prod.fst
  { gaps := cases.filterMap fun (x,hits) => if hits.isEmpty then some x else none
    overlaps := cases.filterMap fun (x,hits) =>
      if hits.length > 1 then some (x,hits.map Prod.snd) else none
    unused := indexed.filterMap fun (r,i) => if chosen.contains i then none else some r.label
    duplicates := names.eraseDups.filter fun n => names.count n > 1 }

def Audit.unique (a : Audit I) : Bool :=
  a.gaps.isEmpty && a.overlaps.isEmpty && a.duplicates.isEmpty

def system {S A E : Type} (rows : Decision (S × A) (Change S E)) (start : S) :
    System S A E := ⟨start,fun s a => run rows (s,a)⟩

theorem first (row : Clause I O) (rest : Decision I O) (x : I)
    (h : row.accepts x = true) : run (row :: rest) x = some (row.produce x) := by
  simp [run, explain, List.find?, h]

theorem skip (row : Clause I O) (rest : Decision I O) (x : I)
    (h : row.accepts x = false) : run (row :: rest) x = run rest x := by
  simp [run, explain, List.find?, h]

theorem covered (rows : Decision I O) (x : I) (h : (labels rows x).length = 1) :
    (run rows x).isSome = true := by
  induction rows with
  | nil => simp [labels] at h
  | cons r rest ih =>
    cases e : r.accepts x with
    | true => simp [first r rest x e]
    | false =>
      rw [skip r rest x e]
      exact ih (by simpa [labels,e] using h)

def resolve (rows : Decision I O) (unique : ∀ x, (labels rows x).length = 1) (x : I) : O :=
  (run rows x).get (covered rows x (unique x))

theorem resolve_eq (rows : Decision I O) (unique : ∀ x, (labels rows x).length = 1)
    (x : I) (y : O) : resolve rows unique x = y ↔ run rows x = some y := by
  unfold resolve
  have get_iff (o : Option O) (h : o.isSome = true) : o.get h = y ↔ o = some y := by
    cases o <;> first | contradiction | simp
  exact get_iff _ _

end Decision
end Gamelib
