import Gamelib.Core.ConditionalModifier

namespace GamelibTest.ConditionalModifier
open Gamelib Gamelib.Modifier

private def stages : List (Stage Nat) :=
  [[⟨0,[.set 0]⟩,⟨1,[.set 5]⟩,⟨2,[.set 10]⟩],[⟨3,[.multiply 10]⟩,⟨4,[]⟩]]

private def bonus : Conditional Unit Nat :=
  Conditional.onValue fun x c _ => c.id != 3 || x == 5

#guard match bonus.bounds 0 stages with
  | none => false
  | some b => b.low.value == 0 && b.high.value == 50 &&
    b.high.trace.map (·.1.id) == [1,3]
#guard (bonus.least? 0 stages (· == 6)).isNone
#guard (bonus.least? 0 stages (· ≥ 6)).map (·.value) == some 10
#guard (bonus.least? 0 stages (· ≥ 51)).isNone
#guard (bonus.least? 7 [] (· == 7)).map (·.value) == some 7
#guard (bonus.bounds 0 [[],[]]).isNone
#guard bonus.validFor ⟨"stat","points",0,0,50⟩ stages
#guard !bonus.validFor ⟨"stat","points",0,0,49⟩ stages

private def spend : Policy Nat Nat :=
  { Policy.budget 2 (fun c => c.id) with accept := (· == 0) }

private def bounded := spend.condition fun x _ y => x ≥ -3 && y ≤ 4

private def compareAll (i : Nat) : Bool :=
  let stage := fun j =>
    [Choice.mk 0 [],Choice.mk 1 [.add ((j%5 : Nat) : Rat),.multiply (-1)],
      Choice.mk 2 [.multiply (3/2),.add (-1),.round .up]]
  let table := [stage i,stage (i/5),stage (i/25)]
  let base := (↑(i/125) : Rat) - 2
  let all := (outcomes base table).filter fun r =>
    let values := r.trace.map Prod.snd
    (r.trace.map (·.1.id)).sum == 2 && (base :: values.dropLast).all (· ≥ -3) &&
      values.all (· ≤ 4)
  let target := all.filter (·.value ≥ 0)
  let least := match bounded.least? base table (· ≥ 0) with
    | none => target.isEmpty
    | some x => target.contains x && target.all (x.value ≤ ·.value)
  least && match bounded.bounds base table with
    | none => all.isEmpty
    | some b => all.contains b.low && all.contains b.high &&
        all.all (fun r => b.low.value ≤ r.value && r.value ≤ b.high.value)

#guard (List.range 625).all compareAll

-- The rule inspects the new value before deciding how to update the state.
private def countHigh : Conditional Nat Nat where
  initial := 0
  next n _ _ y := some (if y ≥ 5 then n+1 else n)
  accept n v := n == 1 && v ≤ 4

#guard (countHigh.bounds 0 stages).isNone
#guard !countHigh.validFor ⟨"stat","points",0,0,50⟩ stages
#guard (countHigh.bounds 0 (stages ++ [[⟨5,[.set 1]⟩]])).isNone
#guard (countHigh.bounds 0 [[⟨1,[.add 5]⟩],[⟨2,[.add (-1)]⟩]]).map (·.high.value) == some 4

private def capped : Conditional Unit Nat := Conditional.onValue fun _ _ y => y ≤ 16
#guard match capped.bounds 0 (List.replicate 500 [⟨0,[]⟩,⟨1,[.add 1]⟩]) with
  | some b => b.low.value == 0 && b.high.value == 16 && b.high.trace.length == 500
  | none => false

-- Speed 10 cannot use the multiplier. Speed 5 can pay for the bonus.
private def fee (c : Choice Nat) : List Gamelib.Modifier :=
  if c.id == 3 then [.add (3/2)] else []

private def options := bonus.tradeoffs .maximize .minimize 0 0 fee stages
#guard options.length == 2
#guard options.any fun (cost,r) => cost == 0 && r.value == 10
#guard options.any fun (cost,r) => cost == 3/2 && r.value == 50
#guard options.all fun (cost,r) => cost == r.stat 0 fee && bonus.permits 0 r
#guard (countHigh.tradeoffs .maximize .minimize 0 0 fee stages).isEmpty

end GamelibTest.ConditionalModifier
