import Gamelib.Core.Threshold.Prefix

namespace GamelibTest.ThresholdPrefix
open Gamelib.Threshold

private def spend (budget : Nat) (costs : List Nat) : Option Nat :=
  if costs.sum ≤ budget then some (budget - costs.sum) else none

private def agrees (budget : Nat) (costs : List Nat) :=
  match checkPrefixes (spend budget) costs with
  | .ok left => costs.sum ≤ budget && left == budget - costs.sum
  | .error i => (List.range costs.length).find? (fun j => (costs.take (j+1)).sum > budget) == some i

#guard agrees 0 []
#guard agrees 0 [1]
#guard agrees 5 [0,3,2,0,1]
#guard (List.range 128).all fun n =>
  (List.range (n+2)).all fun budget => agrees budget (List.replicate n 1)

example (budget : Nat) (costs : List Nat) :
    (checkPrefixes (spend budget) costs).toOption = spend budget costs :=
  checkPrefixes_toOption _ _

end GamelibTest.ThresholdPrefix
