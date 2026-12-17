import Gamelib.Tactic.Logic

namespace GamelibTest.Specification
open Gamelib

private def stock := Gamelib.Specification.ofChecks "stock" [⟨"positive",fun n : Nat => 0 < n⟩]
  ["review opening quantity"]
private def price := Gamelib.Specification.ofChecks "price" [⟨"cap",fun n : Nat => n ≤ 10⟩]
private def offer : Gamelib.Specification (Nat × Nat) :=
  (stock.on Prod.fst).combine (price.on Prod.snd)
#guard offer.review == ["review opening quantity"]
example : offer.Valid (1,10) := by
  simp only [offer,stock,price,game_simps]
  decide
example : ¬offer.Valid (0,10) := by
  simp only [offer,stock,price,Gamelib.Specification.combine_iff,Gamelib.Specification.on_iff,
    Gamelib.Specification.ofChecks_iff]
  decide

private def allowed (limit : Nat) (spent : Nat) := decide (spent ≤ limit)
private def checks : List (Check (Nat × Nat)) := [⟨"reserve",fun x => x.2 < x.1⟩]
#guard (Rulebook.audit allowed checks 1 [2]).possible == []
#guard !(Rulebook.audit allowed checks 1 [2]).passed
#guard (Rulebook.audit allowed checks 1 [0,2]).passed
#guard (Rulebook.audit allowed checks 1 [0,1,2]).violations == [(1,["reserve"])]
example : ¬(Rulebook.ofChecks allowed checks).Valid 1 := by
  rw [← Rulebook.exhaustive_iff allowed checks 1 [0,1] [] (by
    intro n h
    simp [allowed] at h
    simp
    omega)]
  decide

end GamelibTest.Specification
