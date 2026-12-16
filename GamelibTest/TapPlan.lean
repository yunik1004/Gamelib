import Gamelib.Interaction.TapPlan
import Gamelib.Interaction.Rhythm.Cues

namespace GamelibTest.TapPlan
open Gamelib

private def tap (key start first last : Nat) (lo : start ≤ first := by decide)
    (hi : first ≤ last := by decide) : InputCue Nat :=
  .press ⟨key,start,⟨first,last,hi⟩,last,lo,Nat.le_refl _⟩

private def rest (key a b : Nat) (h : a ≤ b := by decide) : InputCue Nat :=
  .rest key ⟨a,b,h⟩

private def failed (cs : List (InputCue Nat)) : Option Nat :=
  match InputCue.plan cs with
  | .error i => some i
  | .ok _ => none

#guard (InputCue.plan ([] : List (InputCue Nat))).toOption == some []
#guard (InputCue.plan [rest 0 0 10]).toOption == some []
#guard failed [rest 0 3 5,tap 0 0 1 4,rest 0 1 2] == some 1
#guard (InputCue.plan [rest 0 3 5,tap 0 0 1 4,rest 0 1 1]).toOption == some [⟨2,0⟩]
#guard failed [tap 0 1 5 6,tap 0 2 3 4] == some 1
#guard (InputCue.plan [tap 0 4 5 6,tap 0 1 3 4]).toOption == some [⟨5,0⟩,⟨3,0⟩]
#guard (InputCue.plan [tap 0 0 5 6,tap 0 1 3 5]).toOption == some [⟨5,0⟩,⟨5,0⟩]
#guard (InputCue.plan [tap 0 0 1 (10^12),rest 0 0 (10^12-1)]).toOption == some [⟨10^12,0⟩]

private def passes (cs : List (InputCue Nat)) (xs : Timeline Nat Nat) :=
  (InputCue.judge cs (InputCue.tapTrace xs) 4).results.all (·.1 == .hit)

private def small (i : Nat) : Bool :=
  let a := i%3
  let b := i/3%3
  let k := i/9%2
  let left := i/18%3
  let right := left + i/54%2
  let x := a - i/108%3
  let y := b - i/324%3
  let cs := [tap 0 x a (a+1) (by unfold x; omega) (by omega),
    rest 0 left right (by unfold right; omega),
    tap k y b (b+1) (by unfold y; omega) (by omega)]
  let brute := (List.range 4).any fun t =>
    (List.range 4).any fun u => passes cs [⟨t,0⟩,⟨u,k⟩]
  match InputCue.plan cs with
  | .ok xs => brute && passes cs xs
  | .error _ => !brute

#guard (List.range 972).all small

private def fromBeats : Bool := Id.run do
  let m : Tempo := { bpm := 120, ticksPerMinute := 60000 }
  let .ok cs := BeatCue.compile (m.toMap.change 2 60)
    [.press 0 (Tempo.around 2 1) (Tempo.around 2 (1/4)),
     .rest 0 (Tempo.around 2 (1/8))] | return false
  return (InputCue.plan cs).toOption == some [⟨875,0⟩]

#guard fromBeats

private def reversedRows := [tap 0 5 5 9,tap 0 1 4 4]
#guard InputCue.planSpaced (fun _ => 3) reversedRows == some [⟨7,0⟩,⟨4,0⟩]
#guard InputCue.greatestGap reversedRows 20 == some 5
#guard InputCue.greatestGap reversedRows 2 == some 2
#guard InputCue.greatestGap (rest 0 4 4 :: reversedRows) 20 == none
#guard InputCue.greatestGap [tap 0 0 1 1,tap 0 0 1 1] 20 == some 0
#guard InputCue.greatestGap [tap 0 0 1 1,tap 1 0 1 1] 20 == some 20
#guard InputCue.planSpaced (fun k => if k == 0 then 2 else 0)
    [tap 0 0 1 1,tap 1 0 1 1,tap 1 0 1 1,tap 0 0 1 3] ==
  some [⟨1,0⟩,⟨1,1⟩,⟨1,1⟩,⟨3,0⟩]
#guard InputCue.planSpaced (fun _ => 10^12)
    [tap 0 5 5 (10^12+4),tap 0 0 4 4] == some [⟨10^12+4,0⟩,⟨4,0⟩]
#guard InputCue.planSpaced (fun _ => 10^12)
    [tap 0 0 0 (10^12),tap 0 0 0 (10^12-1)] == none

private def separated (a b g : Nat) := a+g ≤ b || b+g ≤ a

private def checkGap (i : Nat) : Bool :=
  let a := i%3
  let b := i/3%3
  let c := i/9%3
  let g := i/27%4
  let x := a - i/108%3
  let y := b - i/324%3
  let z := c - i/972%3
  let cs := [tap 0 x a (a+1) (by unfold x; omega) (by omega),
    tap 0 y b (b+1) (by unfold y; omega) (by omega),
    tap 0 z c (c+1) (by unfold z; omega) (by omega)] ++
    (if i%2 == 0 then [rest 0 1 1] else [])
  let brute := [a,a+1].any fun t => [b,b+1].any fun u => [c,c+1].any fun v =>
    separated t u g && separated t v g && separated u v g &&
      passes cs [⟨t,0⟩,⟨u,0⟩,⟨v,0⟩]
  match InputCue.planSpaced (fun _ => g) cs with
  | some [r,s,t] => brute && passes cs [r,s,t] && separated r.atTime s.atTime g &&
      separated r.atTime t.atTime g && separated s.atTime t.atTime g
  | some _ => false
  | none => !brute

#guard (List.range 2916).all checkGap

private def timing (k : Nat) : InputCue.Timing :=
  if k == 0 then { hold := 2 } else { hold := 1, recovery := 2, gap := 4 }

private def reverseHold := [tap 0 5 5 5,tap 0 3 3 3]
private def reverseTrace := InputCue.heldTrace timing [⟨5,0⟩,⟨3,0⟩]
#guard InputCue.planHeld timing reverseHold == some [⟨5,0⟩,⟨3,0⟩]
#guard reverseTrace == [⟨3,0,true⟩,⟨5,0,false⟩,⟨5,0,true⟩,⟨7,0,false⟩]
#guard (InputCue.judge reverseHold reverseTrace 7).results == [(.hit,some 2),(.hit,some 0)]
#guard InputCue.planHeld timing [tap 0 3 3 3,rest 0 5 5] == none
#guard InputCue.planHeld timing [tap 0 3 3 3,rest 0 6 6] == some [⟨3,0⟩]
#guard InputCue.planHeld timing [tap 0 0 0 1,rest 0 1 1] == none
#guard InputCue.planHeld timing [tap 1 0 0 0,tap 1 0 1 4] == some [⟨0,1⟩,⟨4,1⟩]
#guard InputCue.planHeld timing [tap 1 0 0 0,tap 0 0 0 0] == some [⟨0,1⟩,⟨0,0⟩]
#guard InputCue.greatestHold timing [tap 0 3 3 3,rest 0 8 9] 10 == some 4
#guard InputCue.greatestHold timing [tap 1 0 0 0,tap 1 1 6 6] 10 == some 4
#guard InputCue.greatestHold timing [tap 0 3 3 3,rest 0 5 5] 10 == none
#guard InputCue.greatestHold timing [tap 0 3 3 3] 10 == some 10

private def checkHold (i : Nat) : Bool :=
  let a := i%4
  let b := i/4%4
  let h := i/16%3
  let r := i/48%3
  let g := i/144%4
  let s := i/576%6
  let rule := fun _ : Nat => ({hold := h, recovery := r, gap := g} : InputCue.Timing)
  let cs := [tap 0 a a (a+1) (Nat.le_refl _) (by omega),rest 0 s s (Nat.le_refl _),
    tap 0 b b (b+1) (Nat.le_refl _) (by omega)]
  let feasible := fun t u : Nat =>
    let x := min t u
    let y := max t u
    let trace : Timeline Nat (KeyChange Nat) :=
      [⟨x,0,true⟩,⟨x+h,0,false⟩,⟨y,0,true⟩,⟨y+h,0,false⟩]
    x+h+r ≤ y && x+g ≤ y && (InputCue.judge cs trace 8).results.all (·.1 == .hit)
  let brute := [a,a+1].any fun t => [b,b+1].any (feasible t)
  let firstFits := [a,a+1].any fun t => t+h < s || s < t
  match InputCue.planHeldChecked rule cs with
  | .ok [x,y] =>
    let trace := InputCue.heldTrace rule [x,y]
    brute && feasible x.atTime y.atTime && (InputCue.judge cs trace 8).results.all (·.1 == .hit)
  | .ok _ => false
  | .error i => !brute && i == (if firstFits then 2 else 1)

#guard (List.range 3456).all checkHold

-- Each key starts at zero. Grouping by key puts the whole chart out of time order.
private def grouped (n : Nat) : Bool :=
  let keys := [3,0,2,1]
  let cs := keys.flatMap fun k => (List.range n).flatMap fun i =>
    let a := i*10
    [tap k a a (a+4) (Nat.le_refl _) (by omega),rest k a (a+k) (by omega)]
  let rules := fun _ : Nat => ({hold := 2, recovery := 8} : InputCue.Timing)
  let expected := keys.flatMap fun k => (List.range n).map fun i => Timed.mk (10*i+k+1) k
  let last := n*10
  let blocked := [tap 1 last last last (Nat.le_refl _) (Nat.le_refl _),
    rest 1 last last (Nat.le_refl _)]
  InputCue.planHeld rules cs == some expected &&
    (InputCue.plan cs).toOption == some expected &&
    failed (cs ++ blocked) == some (8*n)

#guard grouped 500

-- A blocked tick shifts every subsequent start. One extra row exceeds the deadline.
private def longRun (n : Nat) : Bool :=
  let rows := List.replicate n (tap 0 0 0 (3*n) (Nat.le_refl _) (Nat.zero_le _))
  let cs := rows ++ [rest 0 6 6]
  let expected := (List.range n).map fun i => Timed.mk (3*i + if i < 2 then 0 else 1) 0
  let gap := fun _ : Nat => 3
  InputCue.planSpaced gap cs == some expected &&
    (InputCue.planSpaced gap (cs ++ [tap 0 0 0 (3*n) (Nat.le_refl _) (Nat.zero_le _)])).isNone

#guard longRun 10000

#guard InputCue.planSpaced (fun _ => 3)
  [tap 0 0 1 5,tap 0 0 1 2,tap 1 0 1 2] == none
#guard InputCue.planSpaced (fun _ => 3)
  [tap 0 4 5 6,tap 1 0 1 2,tap 0 0 4 8] == some [⟨5,0⟩,⟨1,1⟩,⟨8,0⟩]

-- The rest forces the earliest tap to n-1. The other two must follow it at
-- intervals of at least n even though the last tap is the first chart row.
private def chain (n : Nat) (h : 2 ≤ n) (tight : Bool) :=
  let last := if tight then 3*n-2 else 3*n-1
  let cs := [tap 0 (2*n) (2*n) last (Nat.le_refl _) (by unfold last; split <;> omega),
    tap 0 0 0 (n-1) (Nat.le_refl _) (Nat.zero_le _),
    tap 0 n n (2*n-1) (Nat.le_refl _) (by omega),
    rest 0 0 (n-2) (Nat.zero_le _)]
  InputCue.planSpaced (fun _ => n) cs

#guard chain (10^12) (by decide) false ==
  some [⟨3*10^12-1,0⟩,⟨10^12-1,0⟩,⟨2*10^12-1,0⟩]
#guard chain (10^12) (by decide) true == none
#guard InputCue.planSpaced (fun _ => 0)
    [tap 0 3 3 4,tap 0 0 0 2,rest 0 0 0] == some [⟨3,0⟩,⟨1,0⟩]

private def independentKeys (n : Nat) :=
  let cs := (List.range n).map fun k => tap k 0 0 3
  InputCue.planSpaced (fun k => if k == n then 2 else 1)
    (cs ++ [tap n 2 2 2,tap n 0 1 1])

#guard independentKeys 100 == none

private def interleaved (i : Nat) : Bool :=
  let a := i%4
  let b := i/4%4
  let u := i/16%4
  let v := i/64%4
  let gap := fun k : Nat => if k == 0 then a else b
  let left := [tap 0 2 2 4,rest 0 u u (Nat.le_refl _),tap 0 0 0 2]
  let right := [tap 1 3 3 5,rest 1 v v (Nat.le_refl _),tap 1 0 1 3]
  let all := [tap 0 2 2 4,tap 1 3 3 5,rest 0 u u (Nat.le_refl _),tap 1 0 1 3,
    tap 0 0 0 2,rest 1 v v (Nat.le_refl _)]
  let expected := match InputCue.planSpaced gap left,InputCue.planSpaced gap right with
    | some [x,y],some [z,w] => some [x,z,w,y]
    | _,_ => none
  let actual := InputCue.planSpaced gap all
  actual == expected && actual.all fun xs =>
    (InputCue.judge all (InputCue.tapTrace xs) 5).results.all (·.1 == .hit)

#guard (List.range 256).all interleaved

end GamelibTest.TapPlan
