import Gamelib.Core.Grouping.Ordered
import Gamelib.Presentation.Feedback.Catalog

namespace Gamelib.Catalog
variable {I C : Type} [DecidableEq C] [Ord I] (catalog : Catalog I C)

/-- Keep every row for an ID so duplicate declarations remain ambiguous. -/
structure Prepared (I C : Type) [Ord I] where
  private mk ::
  private entries : Std.TreeMap I (List (I × List C))

def prepare : Prepared I C := ⟨groupByKey Prod.fst catalog.entries⟩

def Prepared.issue (idx : Prepared I C) (key : I) (channel : C) :=
  Catalog.resolve (idx.entries.getD key []) channel

theorem prepare_eq [DecidableEq I] [Std.TransOrd I] [Std.LawfulEqOrd I] :
    catalog.prepare.issue = catalog.issue := by
  funext key channel
  simp only [prepare,Prepared.issue,issue,groupByKey_lookup]

end Gamelib.Catalog
