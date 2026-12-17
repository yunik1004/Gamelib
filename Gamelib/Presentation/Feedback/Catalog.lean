
namespace Gamelib

/-- An asset can support more than one channel. Duplicate IDs remain ambiguous. -/
structure Catalog (Id Channel : Type) where
  entries : List (Id × List Channel)

inductive BindingIssue where
  | missing | ambiguous | wrongChannel
  deriving DecidableEq, Repr

variable {I C : Type} [DecidableEq I] [DecidableEq C]

/-- Resolve all rows for a single asset ID. Duplicate rows remain ambiguous. -/
def Catalog.resolve (rows : List (I × List C)) (channel : C) : Option BindingIssue :=
  match rows with
  | [] => some .missing
  | [(_, channels)] => if channels.contains channel then none else some .wrongChannel
  | _ => some .ambiguous

def Catalog.issue (catalog : Catalog I C) (key : I) (channel : C) : Option BindingIssue :=
  Catalog.resolve (catalog.entries.filter (·.1 == key)) channel

end Gamelib
