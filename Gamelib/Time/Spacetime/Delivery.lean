import Gamelib.Time.Order.Delivery
import Gamelib.Time.Spacetime.Basic

namespace Gamelib.Timed
variable {E : Type} (xs : Timeline Nat E)

/-- Deliver events after the previous observation through the current one. -/
def between (previous current : Nat) :=
  xs.filter fun x => previous < x.atTime && x.atTime ≤ current

theorem between_append (ordered : xs.Pairwise fun a b => a.atTime ≤ b.atTime)
    (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    between xs a c = between xs a b ++ between xs b c :=
  TimeOrder.between_append atTime xs ordered a b c ab bc

/-- Consume the due prefix of a chronological queue and retain the future tail. -/
def drain (through : Nat) : Timeline Nat E × Timeline Nat E :=
  let due := fun x : Timed Nat E => decide (x.atTime ≤ through)
  (xs.takeWhile due,xs.dropWhile due)

/-- Rejoining the due prefix and the remaining queue recovers the input,
even when timestamps are out of order. -/
theorem drain_append (through : Nat) :
    (drain xs through).1 ++ (drain xs through).2 = xs :=
  List.takeWhile_append_dropWhile

theorem drain_spec (ordered : xs.Pairwise fun a b => a.atTime ≤ b.atTime) (through : Nat) :
    drain xs through =
      (xs.filter (fun x => x.atTime ≤ through),xs.filter (fun x => through < x.atTime)) :=
  TimeOrder.drain_spec atTime xs ordered through

private def drainFast (through : Nat) := TimeOrder.drain atTime xs through

@[csimp] private theorem drain_fast : @drain = @drainFast := rfl

theorem drain_next (ordered : xs.Pairwise fun a b => a.atTime ≤ b.atTime)
    (a b : Nat) (le : a ≤ b) :
    drain (drain xs a).2 b = (between xs a b,(drain xs b).2) :=
  TimeOrder.drain_next atTime xs ordered a b le

theorem drain_idle (a b : Nat) (le : b ≤ a) :
    drain (drain xs a).2 b = ([],(drain xs a).2) :=
  TimeOrder.drain_idle atTime xs a b le

theorem drain_max (a b : Nat) :
    drain xs (max a b) =
      ((drain xs a).1 ++ (drain (drain xs a).2 b).1,(drain (drain xs a).2 b).2) :=
  TimeOrder.drain_max atTime xs a b

end Gamelib.Timed
