import Gamelib.Interaction.Palette
import Gamelib.Interaction.Palette.Reachability

namespace GamelibTest.Palette
open Gamelib

private def black : RGB := ⟨0,0,0⟩
private def white : RGB := ⟨255,255,255⟩
private def gray : RGB := ⟨119,119,119⟩

#guard Gamelib.Palette.totalPrice (fun k _ => k + 1) (List.replicate 100000 (2,gray)) == 300000

#guard
  let roles := List.range 6000
  let palette : Gamelib.Palette Nat :=
    { pairs := roles.map fun i => (i,i,1), original := fun _ => black, choices := fun _ => [] }
  palette.changeCost (fun _ => 2) (roles.map fun i => (i,white)) == 12000

private def shared : Gamelib.Palette Nat where
  pairs := [(0,1,9/2),(2,0,9/2),(0,1,3)]
  original := fun i => if i == 0 then gray else white
  choices := fun i => if i == 0 then [gray,black] else [white,black]

#guard shared.issues shared.original == [(0,1,9/2,.fail),(2,0,9/2,.fail)]
#guard shared.roles == [0,1,2]
#guard match shared.repair with
  | some xs => shared.changed xs == [0] && shared.resolve xs 0 == black &&
      shared.resolve xs 99 == white && (shared.issues (shared.resolve xs)).isEmpty
  | none => false
#guard ({shared with pairs := []}).repair == some []
#guard ({shared with choices := fun _ => []}).repair == none
#guard ({shared with pairs := [(0,0,2)]}).repair == none
#guard ({shared with pairs := [(0,0,1)]}).repair == some [(0,gray)]
#guard ({shared with pairs := [(0,1,0)]}).issues shared.original == [(0,1,0,.invalid)]
#guard ({shared with pairs := [(0,1,0)]}).repair == none
-- Two local edits cost less than changing shared text. Repeated comparisons
-- do not charge a role twice.
private def editCost (i : Nat) := if i == 0 then 5 else 1

#guard match shared.repairWith editCost with
  | some xs => shared.changed xs == [1,2] && shared.changeCost editCost xs == 2 &&
      shared.resolve xs 0 == gray && (shared.issues (shared.resolve xs)).isEmpty
  | none => false
#guard match shared.repairWith (fun _ => 0) with
  | some xs => shared.changeCost (fun _ => 0) xs == 0 && (shared.issues (shared.resolve xs)).isEmpty
  | none => false
#guard ({shared with choices := fun _ => []}).repairWith editCost == none
#guard ({shared with pairs := []}).repairWith editCost == some []

private def alternatives : Gamelib.Palette Nat := {
  shared with choices := fun i => if i == 0 then [black,black,⟨48,48,48⟩] else [white] }
#guard (alternatives.choose (fun _ c => if c == black then 4 else 1)).any fun (xs,n) =>
  alternatives.resolve xs 0 == ⟨48,48,48⟩ && n == 3

private def coarse := {shared with
  pairs := [(0,1,9/2)], iterations := 2,
  choices := fun i => [if i == 0 then ⟨118,118,118⟩ else white]}
#guard coarse.repair == none
#guard coarse.repairWith editCost == none
#guard ({coarse with iterations := 24}).repair.isSome

private def priced (v : UInt8) (n : Nat) : Gamelib.Palette Nat where
  pairs := [(0,1,9/2),(0,1,3)]
  original := fun i => if i == 0 then ⟨v,v,v⟩ else white
  choices := fun i => if i == 0 then [⟨v,v,v⟩,black] else [white]
  iterations := n

-- Pair indices include passing rows. Equal requirements remain separate.
private def repeated := {shared with pairs := [(0,1,3),(0,1,9/2),(0,1,9/2),(0,1,0)]}
#guard repeated.firstIssue? shared.original == some ⟨1,0,1,9/2,.fail⟩
#guard repeated.indexedIssues shared.original ==
  [⟨1,0,1,9/2,.fail⟩,⟨2,0,1,9/2,.fail⟩,⟨3,0,1,0,.invalid⟩]
private def fixedInk (i : Nat) := if i == 0 then black else white
#guard repeated.firstIssue? fixedInk == some ⟨3,0,1,0,.invalid⟩
#guard shared.firstIssue? fixedInk == none
#guard ({shared with pairs := []}).firstIssue? shared.original == none
#guard (priced 118 2).firstIssue? (priced 118 2).original == some ⟨0,0,1,9/2,.uncertain⟩
#guard (priced 118 24).firstIssue? (priced 118 24).original == none

private def fee (i : Nat) (c : RGB) : Nat :=
  if i == 1 then 0 else if c == black then 4 else 1

#guard (priced 118 2).checkBudget fee 0 == .impossible
#guard (priced 118 2).checkBudget fee 1 == .uncertain [(0,⟨118,118,118⟩),(1,white)] 1
#guard (priced 118 2).checkBudget fee 4 == .within [(0,black),(1,white)] 4
#guard (priced 118 24).checkBudget fee 1 == .within [(0,⟨118,118,118⟩),(1,white)] 1
#guard (priced 119 24).checkBudget fee 1 == .impossible
#guard coarse.checkBudget fee 1 == .uncertain [(0,⟨118,118,118⟩),(1,white)] 1
#guard ({shared with pairs := []}).checkBudget fee 0 == .within [] 0
#guard ({shared with choices := fun _ => []}).checkBudget fee 4 == .impossible
#guard ({shared with pairs := [(0,1,0)]}).checkBudget fee 4 == .impossible

-- Enumerate each text color directly and rank definite passes first.
private def compareBudget (v : UInt8) (n cap : Nat) : Bool :=
  let colors : List RGB := [⟨v,v,v⟩,black]
  let affordable := colors.filter fun c => fee 0 c ≤ cap
  let verdicts := fun c => [SRGB.contrast c white (9/2) n, SRGB.contrast c white 3 n]
  let sure := affordable.filter fun c => (verdicts c).all (· == .pass)
  let possible := affordable.filter fun c => (verdicts c).all (fun x => x == .pass || x == .uncertain)
  let best := fun (cs : List RGB) xs cost => cs.any fun c =>
    xs == [(0,c),(1,white)] && cost == fee 0 c && cs.all fun d => cost ≤ fee 0 d
  match (priced v n).checkBudget fee cap with
  | .within xs cost => best sure xs cost
  | .uncertain xs cost => sure.isEmpty && best possible xs cost
  | .impossible => possible.isEmpty

example : ((List.range 256).all fun v =>
    [2,24].all fun n => [0,1,4].all (compareBudget v.toUInt8 n)) = true := by native_decide

-- Black and white suffice for any two sides of this triangle but not all three.
private def triangle : Gamelib.Palette Nat := {
  shared with
    pairs := [(3,4,3),(0,1,7),(1,2,7),(0,1,7),(2,0,7)]
    choices := fun _ => [black,white] }

#guard triangle.diagnose == .conflict [(1,2,7),(0,1,7),(2,0,7)]
#guard ({triangle with pairs := [(0,0,2)]}).diagnose == .conflict [(0,0,2)]
#guard ({triangle with choices := fun _ => []}).diagnose == .empty 3
#guard ({triangle with pairs := [(0,1,0)], choices := fun _ => []}).diagnose == .invalid (0,1,0)
#guard ({triangle with pairs := []}).diagnose == .ready []
#guard match coarse.diagnose with
  | .uncertain xs => coarse.issues (coarse.resolve xs) == [(0,1,9/2,.uncertain)]
  | _ => false
#guard match shared.diagnose with
  | .ready xs => shared.changed xs == [0]
  | _ => false

-- An unrelated uncertain comparison must not hide a proven conflict.
private def combined : Gamelib.Palette Nat := {
  coarse with
    pairs := coarse.pairs ++ [(2,3,4)]
    choices := fun i => if i < 2 then coarse.choices i else [white] }
#guard combined.diagnose == .conflict [(2,3,4)]

-- Three roles, all eight graphs, eight original themes and three nonempty
-- domains per role. Opposite black and white colors meet every edge threshold.
private def paint (bits i : Nat) := if bits.testBit i then white else black
private def domain (code i : Nat) :=
  match code / 3^i % 3 with
  | 0 => [black]
  | 1 => [white]
  | _ => [black,white]

private def compareSmall (code : Nat) : Bool :=
  let edges := [(0,1),(1,2),(2,0)].zipIdx.filterMap fun (e,i) =>
    if code.testBit i then some e else none
  let original := paint (code / 8)
  let allowed := domain (code / 64)
  let plan : Gamelib.Palette Nat := {
    pairs := edges.map (fun (i,j) => (i,j,7)) ++ [0,1,2].map (fun i => (i,i,1))
    original := original
    choices := allowed }
  let valid := fun (f : Nat → RGB) =>
    [0,1,2].all (fun i => (allowed i).contains (f i)) && edges.all fun (i,j) => f i != f j
  let edits := fun (f : Nat → RGB) => ([0,1,2].filter fun i => f i != original i).length
  let possible := (List.range 8).filter fun bits => valid (paint bits)
  let feasible := fun (rs : List (Nat × Nat × Rat)) =>
    (List.range 8).any fun bits =>
      let f := paint bits
      [0,1,2].all (fun i => (allowed i).contains (f i)) &&
        rs.all fun (i,j,r) => r == 1 || f i != f j
  let weight := fun i => if i == 0 then 5 else i-1
  let cost := fun (f : Nat → RGB) =>
    (([0,1,2].filter fun i => f i != original i).map weight).sum
  let optimal := match plan.repairWith weight with
    | none => possible.isEmpty
    | some xs =>
      let f := plan.resolve xs
      valid f && plan.changeCost weight xs == cost f &&
        possible.all fun bits => cost f ≤ cost (paint bits)
  let price := fun (i : Nat) (c : RGB) => if c == white then 3-i else i
  let total := fun (f : Nat → RGB) => ([0,1,2].map fun i => price i (f i)).sum
  let priced := match plan.choose price with
    | none => possible.isEmpty
    | some (xs,n) =>
      let f := plan.resolve xs
      valid f && total f == n && possible.all fun bits => n ≤ total (paint bits)
  optimal && priced && match plan.diagnose with
  | .conflict core => possible.isEmpty && !feasible core &&
      (List.range core.length).all fun i => feasible (core.eraseIdx i)
  | .ready xs =>
    let f := plan.resolve xs
    valid f && edits f == (plan.changed xs).length &&
      possible.all fun bits => edits f ≤ edits (paint bits)
  | _ => false

#guard (List.range 1728).all compareSmall

-- A second press changes the palette. Both choices reach the same bad state.
private def screens : Gamelib.System Nat Bool Unit where
  initial := 0
  step s key :=
    if s == 0 && !key then some ⟨1,[]⟩
    else if s == 1 then some ⟨2,[]⟩ else none

private def panels (s : Nat) : Gamelib.Palette Nat :=
  {shared with pairs := [(0,1,3)] ++ if s == 2 then [(0,1,9/2),(0,1,0)] else []}

private def displayed (s : Nat) := if s == 2 then shared.original else fixedInk
private def route := Gamelib.Palette.findIssue panels displayed screens

#guard route [true,false] 1 == .cutoff
#guard route [true,false] 2 == .found [false,true] 2 ⟨1,0,1,9/2,.fail⟩
#guard route [false,true] 2 == .found [false,false] 2 ⟨1,0,1,9/2,.fail⟩
#guard route [true] 3 == .unreachable
#guard Gamelib.Palette.findIssueBy panels displayed screens
  (fun s => if s == 0 then [false] else [true]) 2 == .found [false,true] 2 ⟨1,0,1,9/2,.fail⟩
#guard Gamelib.Palette.findIssue panels (fun _ => fixedInk) screens [true,false] 2 ==
  .found [false,true] 2 ⟨2,0,1,0,.invalid⟩
#guard Gamelib.Palette.findIssue (fun _ => priced 118 2) (fun _ => (priced 118 2).original)
  screens [] 0 == .found [] 0 ⟨0,0,1,9/2,.uncertain⟩

private def corrected (_ : Nat) := shared
private def repaired (_ : Nat) := fixedInk
#guard Gamelib.Palette.findIssue corrected repaired screens [true,false] 3 == .unreachable

example (clear : Gamelib.Palette.findIssue corrected repaired screens [true,false] 3 = .unreachable)
    {s : Nat} (reachable : screens.Reachable s) :
    SRGB.contrast (fixedInk 0) (fixedInk 1) (9/2) shared.iterations = .pass :=
  Gamelib.Palette.passes_of_unreachable corrected repaired screens clear
    (by intro _ _ a _ _; cases a <;> simp) s reachable 0 1 (9/2) (by simp [corrected,shared])

end GamelibTest.Palette
