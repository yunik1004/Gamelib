import Gamelib.Interaction.Palette

namespace GamelibTest.Palette
open Gamelib

private def black : RGB := ⟨0,0,0⟩
private def white : RGB := ⟨255,255,255⟩
private def gray : RGB := ⟨119,119,119⟩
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

end GamelibTest.Palette
