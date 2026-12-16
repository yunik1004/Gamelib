import Gamelib.Presentation.ProbabilityText

namespace GamelibTest.ProbabilityText
open Gamelib
open Gamelib.ProbabilityText

#guard [0,1,2,9,10,11,99,100,101,999,1000].map budget ==
  [0,1,3,3,4,5,5,6,7,7,8]
#guard budget (10^100) == 202

-- Compare with the longest reduced fraction on every ticket grid through 128.
#guard (List.range 128).all fun i =>
  let total := i+1
  let widths := (List.range (total+1)).map fun (n : Nat) => (toString (mkRat n total)).length
  widths.max? == some (budget total)

private def table : Distribution String :=
  ⟨[("rare",1),("rare",1),("common",4),("retired",0)],by decide⟩

#guard toString (table.probability (· == "rare")) == "1/3"
#guard toString (table.probability (· == "retired")) == "0"
#guard toString (table.probability (fun _ => true)) == "1"

example (test : String → Bool) : (toString (table.probability test)).length ≤ 3 :=
  distribution_length_le table test

private def label : List (TextPart Bool) :=
  [.slot true,.literal " → ",.slot false,.literal " (",.slot true,.literal ")"]

private def cap (v : Bool) := if v then 10 else 101

#guard TextPart.extent label String.length (fun v => budget (cap v)) == 21
#guard (TextPart.format label (fun v => toString (if v then (9/10 : Rat) else 100/101))).length == 21

example (space : Nat) : 21 ≤ space ↔
    ∀ p : Bool → Rat, (∀ v ∈ TextPart.slots label,
      0 ≤ p v ∧ p v ≤ 1 ∧ (p v).den ≤ cap v) →
      (TextPart.format label (fun v => toString (p v))).length ≤ space :=
  extent_iff label cap (by intro v _; cases v <;> decide) space

#guard match Localizer.render
    (Localization.prepare (⟨["en"],[0],fun _ => [true,false,true],[(("en",0),label)]⟩ :
      Localization String Nat Bool)) "en" 0
    (fun v => some (if v then "9/10" else "100/101")) String.length 20 with
  | .error (.overflow 21 20) => true
  | _ => false

#guard table.rates == [("rare",1/3),("common",2/3)]
#guard labels table == [("rare","1/3"),("common","2/3")]
#guard audit table [("common","2/3"),("rare","1/3")] == none
#guard audit table [("rare","2/6")] == some (.changed 0 "rare" "1/3" "2/6")
#guard audit table [("common","2/3")] == some (.missing "rare" "1/3")
#guard audit table [("rare","1/3"),("rare","1/3")] == some (.duplicate 1 "rare" "1/3")
#guard audit table (labels table ++ [("retired","0")]) == some (.unexpected 2 "retired" "0")
#guard audit (table.map fun _ => ()) [((),"1")] == none

private def formatRate (key : String) (p : Rat) := key ++ " " ++ toString p
#guard audit table [("rare","rare 1/3"),("common","common 2/3")] formatRate == none

-- Compare merged labels with direct event queries for every key.
#guard [0,1,2,3].all fun (a : Nat) => [0,1,2,3].all fun (b : Nat) =>
  [0,1,2,3].all fun (c : Nat) => [0,1,2,3].all fun (e : Nat) =>
    let d : Distribution Nat := ⟨[(0,a),(1,b),(0,c),(2,e),(1,1)],by simp; omega⟩
    let expected := [0,1,2].filterMap fun k =>
      let p := d.probability (· == k)
      if p > 0 then some (k,toString p) else none
    labels d == expected && (audit d expected.reverse).isNone &&
      (audit d expected.tail).isSome && (audit d (expected ++ expected)).isSome &&
      (audit d ((3,"0") :: expected)).isSome

end GamelibTest.ProbabilityText
