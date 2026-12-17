import Gamelib.Tactic.Attr
import Gamelib.Verification.Balance.Growth
import Gamelib.Verification.Cover.Basic
import Gamelib.Verification.Cover.Search
import Gamelib.Verification.Markov.Basic
import Gamelib.Verification.Model.Basic
import Gamelib.Verification.Model.CTL
import Gamelib.Verification.Model.Lasso

/-! Model checking, fairness, balance, invariant laws and covers. -/

attribute [game_simps]
  Gamelib.Growth.firstJump_iff
  Gamelib.Model.valid_iff
  Gamelib.Model.atom_iff
  Gamelib.Model.deadlocks_iff
  Gamelib.Lasso.strongFair_iff
  Gamelib.Chain.invariantLaw_iff
  Gamelib.Cover.validate_iff
  Gamelib.Cover.solve_iff
  Gamelib.Cover.exactFit_iff
  Gamelib.Model.indexedValid_eq
  Gamelib.Lasso.followsIndexed_eq
