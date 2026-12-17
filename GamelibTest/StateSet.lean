import Gamelib.Verification.StateSet

namespace GamelibTest.StateSet
open Gamelib

-- Every state has two controls. Each can lead to any of three states or fail.
private def machine (code : Nat) : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s a =>
    let dst := (code / 4 ^ (2*s + a.toNat)) % 4
    if dst == 3 then none else some ⟨dst,[]⟩⟩

private def check (code : Nat) : Bool :=
  let game := machine code
  -- Encode rejected inputs as missing choices on a system that accepts every input.
  let total : Gamelib.System Nat Bool Unit :=
    ⟨0,fun s a => some ⟨(code / 4 ^ (2*s + a.toNat)) % 4,[]⟩⟩
  let choices := fun s => [false,true].filter fun a => (game.step s a).isSome
  let expand := fun states : List Nat =>
    (states ++ states.flatMap fun s => [false,true].filterMap fun a =>
      (game.step s a).map Change.state).eraseDups
  let same := fun xs ys : List Nat => xs.length == ys.length && xs.all ys.contains
  let one := expand [0]
  let two := expand one
  let three := expand two
  [(0,[0],one),(1,one,two),(2,two,three)].all fun (n,now,next) =>
    let depths := game.checkedDepths [false,true] n
    let valid := fun rows : List (Nat × Nat) => rows.all fun (s,d) =>
      d == (if s == 0 then 0 else if one.contains s then 1 else 2)
    let sortRows := fun rows : List (Nat × Nat) => rows.mergeSort (fun a b => a.1 ≤ b.1)
    (total.checkedDepthsBy choices n).map sortRows == depths.map sortRows &&
    (total.checkedStatesBy choices n).map (fun xs => xs.mergeSort) ==
      (game.checkedStates [false,true] n).map (fun xs => xs.mergeSort) &&
    (match depths with
    | .exact rows | .throughLimit rows => valid rows
    | .invalidCertificate => false) &&
    match game.checkedStates [false,true] n with
    | .exact xs => same now next && same xs now
    | .throughLimit xs => !(same now next) && same xs now
    | .invalidCertificate => false

example : ((List.range 4096).all check) = true := by native_decide

#guard (machine 99).checkedStates [] 0 == .exact [0]
#guard ((StateReport.invalidCertificate : StateReport Nat).map Nat.succ) == .invalidCertificate

private def chain (last : Nat) : Gamelib.System Nat Unit Unit :=
  ⟨0,fun s _ => some ⟨if s < last then s+1 else s,[]⟩⟩

private def accepts (bound : Option Nat) (rows : List (Nat × Nat)) :=
  (chain 2).checkDepths [()] bound (Std.HashMap.ofList rows)

#guard accepts none [(0,0),(1,1),(2,2)]
#guard accepts (some 1) [(0,0),(1,1)]
#guard !accepts none [(0,0),(1,1)]
#guard !accepts (some 1) [(0,0),(1,1),(2,2)]
#guard !accepts none [(0,0),(1,1),(2,2),(3,0)]
#guard !accepts none [(0,0),(1,1),(2,2),(3,3)]
#guard !accepts none [(0,0),(1,1),(2,1)]
#guard !accepts none [(0,0),(1,1),(2,3)]
#guard !accepts none [(0,1),(1,2),(2,3)]
#guard !accepts none []
#guard ((chain 4096).checkedStates [()] 4096).map List.length == .exact 4097

private def issues (bound : Option Nat) (rows : List (Nat × Nat)) :=
  (chain 2).depthIssues [()] bound (Std.HashMap.ofList rows)

#guard issues none [] == [.initial 0 none]
#guard issues none [(0,0),(1,1)] == [.successor 1 1 () 2 none]
#guard issues (some 1) [(0,0),(1,1)] == []
#guard issues (some 1) [(0,0),(1,1),(2,2)] == [.outside 2 2]
#guard issues none [(0,0),(1,1),(2,1)] == [.unsupported 2 1]
#guard (issues none [(0,0),(1,1),(2,3)]).Perm
  [.unsupported 2 3,.successor 1 1 () 2 (some 3)]

-- For each single-input machine, compare every candidate table with direct replay.
-- A base-four digit of three means that the candidate omits that state.
private def verifyTables (code : Nat) : Bool :=
  let game : Gamelib.System Nat Unit Unit := ⟨0,fun s _ =>
    let dest := code / 4 ^ s % 4
    if dest == 3 then none else some ⟨dest,[]⟩⟩
  let total : Gamelib.System Nat Unit Unit :=
    ⟨0,fun s _ => some ⟨code / 4 ^ s % 4,[]⟩⟩
  let choices := fun s => if (game.step s ()).isSome then [()] else []
  [none,some 0,some 1,some 2].all fun bound =>
    let wanted := (List.range 3).filterMap fun s => do
      let d ← (List.range (bound.getD 2 + 1)).find? fun n =>
        game.endpoint 0 (List.replicate n ()) == some s
      return (s,d)
    (List.range 64).all fun mask =>
      let rows := (List.range 3).filterMap fun s =>
        let d := mask / 4 ^ s % 4
        if d == 3 then none else some (s,d)
      let table := Std.HashMap.ofList rows
      let correct := rows == wanted
      total.checkDepthsBy choices bound table == correct &&
        (total.depthIssuesBy choices bound table).isEmpty == correct &&
        game.checkDepths [()] bound table == correct &&
        (game.depthIssues [()] bound table).isEmpty == correct

example : ((List.range 64).all verifyTables) = true := by native_decide

end GamelibTest.StateSet
