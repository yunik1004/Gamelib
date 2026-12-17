import Gamelib.Time.WindowPeak

namespace GamelibTest.WindowPeak
open Gamelib

private def ramp (t : Nat) := t
private def ceilingAt (_ b : Nat) := b-1
private theorem covers (a b t : Nat) (_ : a ≤ t) (hi : t < b) : ramp t ≤ ceilingAt a b := by
  unfold ramp ceilingAt
  omega

private def tick : Window := ⟨4,5,by decide⟩
#guard tick.peakBy ramp ceilingAt covers == (4,4)
#guard tick.firstAbove ramp ceilingAt covers 3 == some 4
#guard tick.firstAbove ramp ceilingAt covers 4 == none
#guard Window.improvePeak ramp ceilingAt covers (2,2) 5 0 == (2,2)

private def long : Window := ⟨7,10^50,by decide⟩
#guard long.peakBy ramp ceilingAt covers == (10^50-1,10^50-1)
#guard long.firstAbove ramp ceilingAt covers (10^40) == some (10^40+1)

private def pulse (bits t : Nat) := (bits / 2^(t % 10)) % 2
private theorem bounded (bits a b t : Nat) (_ : a ≤ t) (_ : t < b) : pulse bits t ≤ 1 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

-- The midpoint and end probes can tie a peak in the first half.
private def span : Window := ⟨3,34,by decide⟩
#guard Window.improvePeak (pulse 16) (fun _ _ => 1) (bounded 16) (44,1) 3 31 == (44,1)
#guard (List.range 1024).all fun bits =>
  let ticks := List.range' span.start (span.stop - span.start)
  let score := pulse bits
  let best := ticks.foldl (fun x t => if x.2 < score t then (t,score t) else x)
    (span.start,score span.start)
  span.peakBy score (fun _ _ => 1) (bounded bits) == best &&
    span.firstAbove score (fun _ _ => 1) (bounded bits) 0 == ticks.find? (fun t => score t > 0) &&
    span.firstAbove score (fun _ _ => 1) (bounded bits) 1 == none

end GamelibTest.WindowPeak
