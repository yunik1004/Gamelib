import Gamelib.Verification.Economy

namespace GamelibTest.Economy
open Gamelib

#guard Budget.closing? (-1) [] == none
#guard Budget.closing? (-1) [3] == none
#guard Budget.closing? 0 [] == some 0
#guard Budget.closing? 7 [] == some 7
#guard Budget.closing? 5 [-2,-3] == some 0
#guard Budget.closing? 4 [-2,-3] == none
#guard Budget.closing? 5 [-2,-3,6] == some 6
#guard Budget.closing? 4 [-2,-3,6] == none
#guard Budget.closing? 4 [-2,6,-3] == some 5

private def shop : Gamelib.System Nat Nat Int :=
  ⟨0,fun s a => match s,a with
    | 0,0 => some ⟨1,[-2]⟩
    | 1,1 => some ⟨2,[-4]⟩
    | 2,2 => some ⟨1,[5]⟩
    | _,_ => none⟩

#guard shop.auditCash [0,1,2] 6 3 == .gain [0] [1,2]
#guard shop.auditCash [0,1,2] 5 3 == .bounded 5 []
#guard shop.auditCash [0,1] 6 3 == .bounded 6 []
#guard shop.auditCash [0,1,2] 6 2 == .stateLimit
#guard shop.auditCash [] 0 0 == .stateLimit
#guard shop.auditCash [] 0 1 == .bounded 0 []
#guard shop.auditCash [0] (-1) 3 == .negativeCash
#guard !shop.gainLoop 6 [0] [1]
#guard !shop.gainLoop 5 [0] [1,2]
#guard !shop.gainLoop 6 [0] []
#guard !shop.cashBound [0,1,2] 6 6 (Std.HashMap.ofList [(0,6),(1,4),(2,0)])
#guard !shop.cashBound [0,1,2] 6 6 (Std.HashMap.ofList [(0,6)])
#guard !shop.cashBound [] 6 6 (Std.HashMap.ofList [(0,5)])
#guard shop.cashBound [0,1,2] 5 5 (Std.HashMap.ofList [(0,5),(1,3)])

private def upfront : Gamelib.System Unit Bool Int :=
  ⟨(),fun _ buy => some ⟨(),if buy then [-10,11] else [50,-50]⟩⟩
#guard upfront.auditCash [false,true] 9 1 == .bounded 9 []
#guard upfront.auditCash [false,true] 10 1 == .gain [] [true]

-- Long settlements reach zero exactly. Moving the fee before the deposit
-- makes the same net gain unaffordable.
private def ledger : Gamelib.System Unit Bool Int :=
  ⟨(),fun _ early => some ⟨(),List.replicate 100000 0 ++
    (if early then [-2,3] else [3,-2])⟩⟩

#guard ledger.auditCash [true] 1 1 == .bounded 1 []
#guard ledger.auditCash [true] 2 1 == .gain [] [true]
#guard ledger.auditCash [false] 0 1 == .gain [] [false]
#guard !ledger.gainLoop (-1) [] [false]

-- A better path reaches the same state and unlocks a previously unaffordable loop.
private def bonus : Gamelib.System Nat Nat Int :=
  ⟨0,fun s a => match s,a with
    | 0,0 => some ⟨1,[1]⟩
    | 0,1 => some ⟨2,[3]⟩
    | 2,1 => some ⟨1,[4]⟩
    | 1,2 => some ⟨1,[-7,8]⟩
    | _,_ => none⟩
#guard bonus.auditCash [0,1] 0 3 == .bounded 7 [1,1]
#guard bonus.auditCash [0,1,2] 0 3 == .gain [1,1] [2]

-- Each edge of a two-state system is absent, neutral, costly, profitable or
-- profitable after a deposit. Enumerate every funded path up to length two.
private def graph (code : Nat) : Gamelib.System Nat Nat Int :=
  ⟨0,fun s a => match (code / 5^(2*s+a)) % 5 with
    | 0 => none
    | 1 => some ⟨a,[0]⟩
    | 2 => some ⟨a,[-1]⟩
    | 3 => some ⟨a,[1]⟩
    | _ => some ⟨a,[-2,3]⟩⟩

private def comparePaths (code : Nat) (cash : Int) : Bool :=
  let m := graph code
  let short := [[],[0],[1]]
  let longer := [[0,0],[0,1],[1,0],[1,1]]
  let best := fun (paths : List (List Nat)) (state : Nat) =>
    paths.foldl (fun total path => match m.replay path with
      | none => total
      | some out =>
        if out.state == state && Budget.required out.signals ≤ cash then
          max total (cash + out.signals.sum)
        else total) (-1 : Int)
  let improves := [0,1].any fun s => best longer s > best short s
  match m.auditCash [0,1] cash 2 with
  | .bounded ceiling path =>
    !improves && ceiling == max (best short 0) (best short 1) &&
      (m.replay path).any (fun out => cash + out.signals.sum == ceiling)
  | .gain setup cycle => improves && m.gainLoop cash setup cycle
  | _ => false

#guard (List.range 625).all fun code => [0,1,2].all (comparePaths code)

example (setup loop : List Nat) (h : shop.auditCash [0,1,2] 6 3 = .gain setup loop)
    (ceiling : Int) : ∃ xs out, (∀ a ∈ xs, a ∈ [0,1,2]) ∧ shop.replay xs = some out ∧
      Budget.solvent 6 out.signals ∧ ceiling < 6 + out.signals.sum :=
  shop.auditCash_unbounded h ceiling

end GamelibTest.Economy
