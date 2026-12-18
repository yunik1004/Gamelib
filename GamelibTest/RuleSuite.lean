import Gamelib.Logic.RuleSuite

namespace GamelibTest.RuleSuite
open Gamelib
def count : RuleSuite String Nat := ⟨[("count",⟨"at least one",fun n => 1 ≤ n⟩)]⟩
def flag : RuleSuite String Bool := ⟨[("active",⟨"active",id⟩)]⟩
def whole : RuleSuite String (Nat × Bool) :=
  (count.on Prod.fst).combine (flag.on Prod.snd)
#guard whole.audit [(0,1,true),(1,0,false),(2,1,false)] ==
  [(1,"count","at least one"),(1,"active","active"),(2,"active","active")]
#guard whole.repairs [(0,1,true),(1,0,false),(2,1,false)] == [(0,1,true)]
#guard DesignDoc.coverage (whole.evidence "boot" [(1,true),(2,false)]) == ⟨0,1,1,0⟩
#guard (whole.audit ((List.range 100000).map fun i => (i,i+1,true))).isEmpty
end GamelibTest.RuleSuite
