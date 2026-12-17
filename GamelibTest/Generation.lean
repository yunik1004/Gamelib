import Gamelib.Verification.Generation

namespace GamelibTest.Generation
open Gamelib
private def layout (n : Nat) : Model Nat := ⟨[0,1,2],fun s =>
  if s == 0 then (if n == 0 then [1,2] else [1]) else []⟩
private def rules : List (Check Nat) :=
  [⟨"no trap",fun n => (layout n).playable 0 (· == 1)⟩]
private def samples := Distribution.percent [(0,20),(1,20),(2,20),(3,40),(4,0)]
#guard samples.audit rules (· % 2) == ⟨[(0,["no trap"])],4/5,2,3/8⟩
#guard samples.passing rules |>.any fun d => d.probability (· == 3) == 1/2
#guard (Distribution.certain 0).audit rules id == ⟨[(0,["no trap"])],0,0,0⟩

private def screened := samples.screen rules
#guard screened.accepted.map (·.entries) == some [(1,20),(2,20),(3,40)]
#guard (samples.passing rules).map (·.entries) == some [(1,20),(2,20),(3,40),(4,0)]
#guard screened.audit (· % 2) == samples.audit rules (· % 2)
#guard screened.audit id == ⟨[(0,["no trap"])],4/5,3,5/8⟩
#guard screened.audit (fun _ => ()) == ⟨[(0,["no trap"])],4/5,1,0⟩

private def duplicates : Distribution Nat :=
  ⟨[(0,0),(1,2),(2,1),(1,3),(3,0)],by decide⟩
private def evenOnly : List (Check Nat) :=
  [⟨"even",fun n => n % 2 == 0⟩,⟨"large",fun n => n > 1⟩,⟨"even",fun n => n % 2 == 0⟩]
#guard duplicates.audit evenOnly id ==
  ⟨[(1,["even","large","even"]),(1,["even","large","even"])],1/6,1,0⟩
#guard duplicates.audit [] id == ⟨[],1,2,5/18⟩

-- Enumerate ordered ticket pairs independently of the grouped weight formula.
private def compare (code : Nat) : Bool :=
  let rows := (List.range 4).map fun i => (i,(code / 4^i) % 4)
  if h : 0 < (rows.map Prod.snd).sum then
    let d : Distribution Nat := ⟨rows,h⟩
    let checks : List (Check Nat) := [⟨"positive",fun n => 0 < n⟩]
    let checked := d.screen checks
    let tickets := rows.flatMap fun (a,n) => List.replicate n a
    let valid := tickets.filter (· > 0)
    [1,2,3].all fun modulus =>
      let tags := valid.map (· % modulus)
      let pairs := tags.flatMap fun a => tags.map fun b => a != b
      let report := checked.audit (· % modulus)
      report.kinds == tags.eraseDups.length &&
        report.acceptance == (valid.length : Rat) / tickets.length &&
        report.diversity == (if pairs.isEmpty then 0 else
          ((pairs.count true : Nat) : Rat) / pairs.length)
  else true

#guard (List.range 256).all compare

-- Only the last row can be drawn. Zero-weight failures must stay out of the report.
private def sparse (n : Nat) : Distribution Nat :=
  ⟨List.replicate n (1,0) ++ [(2,1)],by simp⟩

#guard (sparse 100000).audit evenOnly id == ⟨[],1,1,0⟩
#guard (sparse 100000).audit [⟨"odd",fun x => x % 2 == 1⟩] id == ⟨[(2,["odd"])],0,0,0⟩

-- One heavy row has the same mass as all the preceding rows together.
private def manyPassing (n : Nat) : Bool :=
  let rows := List.replicate n (2,1) ++ [(4,n)]
  (Distribution.ofEntries? rows).any fun d =>
    let checked := d.screen evenOnly
    checked.accepted.map (·.entries) == some rows &&
      checked.audit id == ⟨[],1,2,1/2⟩

#guard manyPassing 100000

end GamelibTest.Generation
