import Gamelib.Presentation.Wrapping

namespace GamelibTest.Wrapping
open Gamelib.LineWrap

private def fits (width : Nat) (words : List String) :=
  decide ((String.intercalate " " words).length ≤ width)

#guard wrap (fits 5) ["ab","cd","ef"] == some [["ab","cd"],["ef"]]
#guard wrap (fits 4) ["ab","cd","ef"] == some [["ab"],["cd"],["ef"]]
#guard (fit (fits 5) ["ab","cd","ef"] 2).toOption == some [["ab","cd"],["ef"]]
#guard match fit (fits 5) ["ab","cd","ef"] 1 with
  | .error (.overflow 2 1) => true
  | _ => false
#guard match fit (fits 5) ["ab","abcdef"] 2 with
  | .error .noLayout => true
  | _ => false
#guard (fit (fits 0) [] 0).toOption == some []
#guard wrap (fits 1) ["🎲","🎲"] == some [["🎲"],["🎲"]]

-- Taking the longest first line would leave a forbidden line start.
private def punctuation (xs : List String) :=
  xs.length ≤ 2 && xs.head? != some "!"
#guard wrap punctuation ["a","b","!"] == some [["a"],["b","!"]]
#guard wrap punctuation ["!"] == none

-- Enumerate every partition separately from the suffix search.
private def partitions : List Nat → List (List (List Nat))
  | [] => [[]]
  | x :: xs => (partitions xs).flatMap fun rest =>
    match rest with
    | [] => [[[x]]]
    | head :: tail => [[x] :: rest, (x :: head) :: tail]

-- Each of the 15 contiguous intervals on five tokens gets an independent acceptance bit.
private def allowed (mask : Nat) (line : List Nat) :=
  let last := line.getLast?.getD 0
  mask.testBit (last * (last+1) / 2 + line.head?.getD 0)

private def tokens := List.range 5
private def candidates := partitions tokens
private def agrees (mask : Nat) :=
  let possible := candidates.filter fun xs => xs.all (allowed mask)
  match wrap (allowed mask) tokens with
  | none => possible.isEmpty
  | some lines => possible.contains lines && possible.all (lines.length ≤ ·.length)

#guard candidates.length == 16
example : (List.range 32768).all agrees = true := by native_decide

private def caption (words : List String) (limit := 2) : Box String where
  tokens := words
  limit := limit
  measure := fun xs => (String.intercalate " " xs).length

#guard (caption [] 0).minimumWidth.toOption == some 0
#guard (caption [""] 1).minimumWidth.toOption == some 0
#guard (caption ["ab","cd","ef"]).minimumWidth.toOption == some 5
#guard (caption ["ab","cd","ef"] 1).minimumWidth.toOption == some 8
#guard (caption ["ab","cd","ef"] 3).minimumWidth.toOption == some 2
#guard ((caption ["ab","cd","ef"]).layout 5).toOption == some [["ab","cd"],["ef"]]
#guard ((caption ["ab","cd","ef"]).layout 4).toOption == none
#guard match (caption ["ab"] 0).minimumWidth with
  | .error (.overflow 1 0) => true
  | _ => false

-- A width function may charge a single token more than the same token in a longer line.
private def shaped : Box Nat where
  tokens := [1,2,3]
  limit := 2
  measure := fun line => if line == [1,2] || line == [3] then 3 else 10^20

#guard shaped.minimumWidth.toOption == some 3
#guard {shaped with limit := 1}.minimumWidth.toOption == some (10^20)

private def sample : Nat → Box String
  | 0 => caption ["Go"]
  | 1 => caption ["Load","game"]
  | 2 => caption ["Save","file"]
  | 3 => {caption ["!"] with allowed := punctuation}
  | _ => caption ["go"] 0

#guard sharedWidth sample [] == .empty
#guard sharedWidth sample [0,1,2] == .sized 1 4
#guard sharedWidth sample [2,1,0] == .sized 2 4
#guard sharedWidth sample [1,3,4] == .blocked 3 .noLayout
#guard sharedWidth sample [4,3,0] == .blocked 4 (.overflow 1 0)

-- Compare against the widths of all 16 partitions for each limit and rule set.
private def widthAgrees (seed limit : Nat) : Bool :=
  let mask := (seed * 7919) % 32768
  let box : Box Nat := {
    tokens, limit, allowed := allowed mask
    measure := fun line => (line.sum * 7 + line.length * 3 + seed) % 23 }
  let widths := candidates.filterMap fun lines =>
    if lines.length ≤ limit && lines.all box.allowed then (lines.map box.measure).max? else none
  box.minimumWidth.toOption == widths.min?

example : ((List.range 1024).all fun seed =>
    (List.range 6).all (widthAgrees seed)) = true := by native_decide

end GamelibTest.Wrapping
