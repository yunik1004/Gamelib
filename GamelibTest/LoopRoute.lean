import Gamelib.Verification.LoopRoute

namespace GamelibTest.LoopRoute
open Gamelib

private def menu : System Nat Nat Unit where
  initial := 0
  step s a :=
    match s,a with
    | 0,0 => some ⟨1,[]⟩
    | 1,1 => some ⟨2,[]⟩
    | 2,2 => some ⟨1,[]⟩
    | 2,3 => some ⟨2,[()]⟩
    | _,_ => none

private def silent (_ _ : Nat) (c : Change Nat Unit) := c.signals.isEmpty

#guard menu.findLoop silent [0,1,2,3] 2 == .cutoff
#guard menu.findLoop silent [0,1,2,3] 3 == .found [0] [1,2]
#guard menu.findLoop silent [0,1,3] 8 == .unreachable
#guard menu.findLoop silent [] 0 == .unreachable
#guard menu.findLoop (fun _ a _ => a == 3) [0,1,2,3] 3 == .found [0,1] [3]
#guard menu.findLoop (fun _ _ _ => false) [0,1,2,3] 10 == .unreachable

example (n : Nat) : menu.endpoint 0 ([0] ++ (List.replicate n [1,2]).flatten) = some 1 :=
  System.Loops.repeatable menu silent (actions := [0,1,2]) (setup := [0]) (loop := [1,2])
    ⟨by simp,by decide,1,rfl,rfl⟩ n

private def graph (code : Nat) : System Bool Bool Unit where
  initial := false
  step s a :=
    match code / 3^(2*s.toNat + a.toNat) % 3 with
    | 0 => none
    | 1 => some ⟨false,[]⟩
    | _ => some ⟨true,[]⟩

-- Compare recorded runs with direct replay on every two-state transition
-- table, action subset and qualifying subset for paths of length at most two.
#guard Id.run do
  let paths := [[],[false],[true],[false,false],[false,true],[true,false],[true,true]]
  for code in [:81] do
    let m := graph code
    for actions in [[],[false],[true],[false,true]] do
      for mask in [:4] do
        let keep := fun (_ a : Bool) (_ : Change Bool Unit) => mask.testBit a.toNat
        for setup in paths do
          let start := m.endpoint false setup
          for run in paths do
            let finish := m.endpoint false (setup ++ run)
            let valid := finish.isSome && (setup ++ run).all (actions.contains ·) &&
              run.all (fun a => mask.testBit a.toNat)
            if m.checkRun keep actions setup run != valid then return false
            let repeats := valid && !run.isEmpty && finish == start
            if m.checkLoop keep actions setup run != repeats then return false
  return true

-- A shortest setup on two states needs at most one step. A shortest
-- nonempty return needs at most two. Enumerate those paths directly.
#guard Id.run do
  for code in [:81] do
    let m := graph code
    for mask in [:4] do
      let allow := fun (_ a : Bool) (_ : Change Bool Unit) => mask.testBit a.toNat
      let mut best := 4
      let mut longest := 0
      for xs in [[],[false],[true]] do
        let some s := m.endpoint false xs | continue
        for ys in [[false],[true],[false,false],[false,true],[true,false],[true,true]] do
          if ys.all (fun a => mask.testBit a.toNat) then
            if let some t := m.endpoint s ys then
              longest := max longest ys.length
              if t == s then best := min best (xs.length + ys.length)
      -- At depth zero only the initial state is known. Check loops
      -- even when an unrelated action leads to an undiscovered state.
      let exits := [false,true].any fun a => m.endpoint false [a] == some true
      let repeats := [false,true].any fun a =>
        mask.testBit a.toNat && m.endpoint false [a] == some false
      match m.longestRun allow [false,true] 0 with
      | .unbounded xs ys =>
        if !repeats || !xs.isEmpty || ys.length != 1 then return false
        if m.endpoint false ys != some false || !ys.all (fun a => mask.testBit a.toNat) then
          return false
      | .cutoff => if !exits || repeats then return false
      | .longest xs ys =>
        if exits || repeats || !xs.isEmpty || !ys.isEmpty then return false
      | .invalidCertificate => return false
      match m.longestRun allow [false,true] 1 with
      | .longest xs ys =>
        if best != 4 || ys.length != longest then return false
        let some s := m.endpoint false xs | return false
        if !ys.all (fun a => mask.testBit a.toNat) || (m.endpoint s ys).isNone then return false
      | .unbounded xs ys =>
        if best == 4 || ys.isEmpty then return false
        let some s := m.endpoint false xs | return false
        if !ys.all (fun a => mask.testBit a.toNat) || m.endpoint s ys != some s then return false
      | _ => return false
      match m.findLoop allow [false,true] 8 with
      | .found xs ys =>
        if xs.length + ys.length != best || ys.isEmpty then return false
        let some s := m.endpoint false xs | return false
        if !ys.all (fun a => mask.testBit a.toNat) || m.endpoint s ys != some s then return false
      | .unreachable => if best != 4 then return false
      | _ => return false
  return true

private def chain : System Nat Nat Unit where
  initial := 0
  step s a :=
    if a == 0 && s < 40 then some ⟨s+1,[]⟩
    else if 1 ≤ a && a ≤ 40 then some ⟨a,[()]⟩
    else none

#guard chain.longestRun silent (List.range 41) 0 == .cutoff
#guard chain.longestRun silent (0 :: List.range 41) 1 == .longest [] (List.replicate 40 0)
#guard menu.longestRun silent [0,1,3] 2 == .longest [] [0,1]
#guard menu.longestRun silent [] 0 == .longest [] []
#guard menu.longestRun (fun _ a _ => a == 3) [0,1,2,3] 2 == .unbounded [0,1] [3]

-- The first action always leaves the discovered region at its boundary.
-- The second returns to the previous state only after the first input.
private def counter : System Nat Nat Unit where
  initial := 0
  step s a :=
    if a == 0 then some ⟨s+1,[]⟩
    else if s == 1 then some ⟨0,[]⟩ else none

#guard counter.longestRun silent [0,1] 0 == .cutoff
#guard counter.longestRun silent [0] 5 == .cutoff
#guard counter.longestRun (fun _ a _ => a == 0) [0,1] 4 == .cutoff
#guard match counter.longestRun silent [0,1] 1 with
  | .unbounded [] [0,1] | .unbounded [0] [1,0] => true
  | _ => false

-- Directly evaluate every replay through depth four. A counter picks
-- the shortest violating suffix even when another input resets it.
private def shortestOver (m : System Bool Bool Unit) (mask cap : Nat) : Option Nat := Id.run do
  for n in [:5] do
    for bits in [:2^n] do
      let mut s := false
      let mut count := 0
      for i in [:n] do
        let a := bits.testBit i
        let some out := m.step s a | break
        s := out.state
        count := if mask.testBit a.toNat then count + 1 else 0
        if count > cap then return some (i+1)
  return none

#guard Id.run do
  for code in [:81] do
    let m := graph code
    for mask in [:4] do
      let keep := fun (_ a : Bool) (_ : Change Bool Unit) => mask.testBit a.toNat
      for cap in [:3] do
        let expected := shortestOver m mask cap
        match m.findRunOver keep [false,true] cap 4 with
        | .found path =>
          if expected != some path.length || path.length ≤ cap then return false
          if (m.endpoint false path).isNone then return false
          if !(path.reverse.take (cap+1)).all (fun a => mask.testBit a.toNat) then return false
        | .unreachable | .cutoff => if expected.isSome then return false
        | .invalidCertificate => return false
  return true

#guard counter.findRunOver silent [0] 3 3 == .cutoff
#guard counter.findRunOver silent [0] 3 4 == .found [0,0,0,0]
#guard menu.findRunOver silent [0,1,3] 2 10 == .unreachable
#guard menu.findRunOver silent [0,1,2,3] 0 1 == .found [0]
#guard menu.findRunOver (fun _ a _ => a == 1) [0,1,2] 1 10 == .unreachable
#guard menu.findRunOver (fun _ a _ => a == 3) [0,1,3] 1 4 == .found [0,1,3,3]

end GamelibTest.LoopRoute
