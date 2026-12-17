import Gamelib.Core.Deck.Index

namespace GamelibTest.DeckIndex
open Gamelib

private def deck := Deck.prepare ["map","key","key","coin","bell"]
#guard deck.size == 5
#guard (deck.draw? 5).isNone
#guard ((Deck.prepare ([] : List Nat)).draw? 0).isNone
#guard match deck.draw? 2 with
  | none => false
  | some (card,next) =>
    card == "key" && next.size == 4 && next.toList == ["map","key","coin","bell"] &&
      (next.draw? 2).map Prod.fst == some "coin" &&
      (deck.draw? 2).map Prod.fst == some "key" && (next.draw? 4).isNone

-- Check every prefix of every draw order, including removal of the last card.
private def check : Nat → Deck.Index Nat → List Nat → Bool
  | 0,idx,xs => idx.partitionPoint (fun _ => true) == 0 && xs.isEmpty && idx.size == 0 && idx.toList.isEmpty && (idx.draw? 0).isNone
  | n+1,idx,xs =>
    idx.size == n+1 && idx.toList == xs && (idx.draw? (n+1)).isNone &&
    ((List.range 10).all fun k => idx.partitionPoint (· ≥ k) == xs.findIdx (· ≥ k)) &&
    (List.range (n+1)).all fun i =>
      match idx.draw? i with
      | none => false
      | some (x,next) => xs[i]? == some x && check n next (xs.take i ++ xs.drop (i+1))

example : ((List.range 9).all fun n => check n (Deck.prepare (List.range n)) (List.range n)) =
    true := by native_decide

end GamelibTest.DeckIndex
