import Gamelib.Interaction.Remap

namespace GamelibTest.Remap
open Gamelib

-- A device with two interchangeable controls for each action.
private def device : Binding Bool Nat Bool :=
  ⟨fun s k => if k < 4 then some (s != (k % 2 == 1)) else none⟩

private def game : Gamelib.System Bool Bool Bool :=
  ⟨false, fun _ a => some ⟨a,[a]⟩⟩

private def translate := Binding.direct.remap device game id [3,2,0,1]
#guard (translate [true,true,false,false]).toOption == some [3,2,3,2]
#guard (translate []).toOption == some []
#guard match device.remap Binding.direct game id [true,false] [1,4,2] with
  | .error (.unmapped 2 true 4) => true
  | _ => false

example {xs : List Bool} {out : Change Bool Bool} {ys : List Nat}
    (run : game.replay xs = some out) (hit : translate xs = .ok ys) :
    translate (xs ++ [out.state]) = .ok (ys ++ [2]) := by
  unfold translate at hit ⊢
  rw [Binding.direct.remap_snoc device game id [3,2,0,1] (before := out) (prior := xs)
    (i := out.state) (a := out.state) (out := ⟨out.state,[out.state]⟩) run rfl rfl,hit]
  cases out.state <;> rfl

private def noRepeat (prev : Option Nat) (k : Nat) :=
  if prev == some k then none else some 1

private def best := Binding.direct.remapCheapest device game id [3,2,0,1] noRepeat
#guard best [true,false,true,false] == some ([3,1,3,1],4)
#guard best [] == some ([],0)
#guard Binding.direct.remapCheapest device game id [3] noRepeat [true,false] == none
#guard Binding.direct.remapCheapest device game id [] noRepeat [true] == none
#guard device.remapCheapest Binding.direct game id [true,false] (fun _ _ => some 0) [4] == none
#guard Binding.direct.remapCheapest device ({game with step := fun _ _ => none} : Gamelib.System Bool Bool Bool)
  id [3] noRepeat [true] == none
#guard best [true,true,false,false] == some ([3,2,3,2],4)

-- The cheapest first key makes the second press expensive.
private def effort : Option Nat → Nat → Option Nat
  | none, k => some (if k == 3 then 0 else 2)
  | some k, _ => some (if k == 3 then 10 else 1)

#guard Binding.direct.remapCheapest device game id [3,2,0,1] effort [true,true] == some ([1,2],3)
#guard (best (List.replicate 10000 true)).map Prod.snd == some 10000

-- Each of the six transitions (two starts and four ordered pairs) can be disabled.
private def agrees (rowsMask transitions : Nat) : Bool :=
  let allowed := fun i k => rowsMask.testBit (2*i+k)
  let rows := (List.range 3).map fun i => [0,1].filter (allowed i)
  let price := fun (p : Option Nat) (k : Nat) =>
    let i := 2 * p.getD 2 + k
    if transitions.testBit i then some (i%3) else none
  let totals := (List.range 8).filterMap fun bits =>
    let pick := fun i => if bits.testBit i then 1 else 0
    let a := pick 0
    let b := pick 1
    let c := pick 2
    if allowed 0 a && allowed 1 b && allowed 2 c &&
        transitions.testBit (4+a) && transitions.testBit (2*a+b) && transitions.testBit (2*b+c)
    then some ((4+a)%3 + (2*a+b)%3 + (2*b+c)%3)
    else none
  match Assignment.cheapestPath price rows with
  | none => totals.isEmpty
  | some (xs,n) => xs.length == 3 && (List.range 3).all (fun i => allowed i xs[i]!) &&
    Assignment.pathCost price none xs == some n && totals.min? == some n

example : ((List.range 64).all fun m => (List.range 64).all (agrees m)) = true := by
  native_decide

end GamelibTest.Remap
