import Gamelib.Core.Memo

open Gamelib

private inductive Level where
  | base | bonus | final
  deriving DecidableEq

private def reward : Level → Option Nat
  | .base => some 0
  | .bonus => none
  | .final => some 5

private def saved := memoList [.bonus,.base,.bonus] reward

#guard saved.run .bonus == none
#guard saved.run .base == some 0
#guard saved.run .final == some 5
#guard (memoList [] reward).run .final == some 5

example : saved.run = reward := memoList_eq _ _

#guard saved.runMany [.final,.base,.bonus,.final] == [some 5,some 0,none,some 5]
#guard (saved.runMany [.bonus])[0]? == some none
#guard (saved.runMany [.bonus])[1]? == none

example (keys : List Level) : saved.runMany keys = keys.map reward := by
  simp [saved]
