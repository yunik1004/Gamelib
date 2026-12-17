import Gamelib.Simulation.StandingIndex

namespace GamelibTest.StandingIndex
open Gamelib Standing

private def rules (k : Nat) : Standing Nat where
  low := -1
  initial := 0
  high := if k == 0 then 1 else 2
  bounds := by split <;> decide
  weight := fun c => if c % 2 == 0 then 1 else -1

private def load := Index.load? rules
#guard (load []).isSome
#guard (load [(1,⟨2,[1,2]⟩)]).isSome
#guard (load [(0,⟨2,[]⟩)]).isNone
#guard (load [(1,⟨-2,[]⟩)]).isNone
#guard (load [(1,⟨1,[3,4,3]⟩)]).isNone
#guard (load [(0,⟨0,[]⟩),(1,⟨0,[]⟩),(0,⟨0,[]⟩)]).isNone

example (rows : List (Nat × Entry Nat)) :
    (Index.loadChecked rules rows).toOption = load rows :=
  Index.loadChecked_toOption rules rows

-- Compare each key and cause with its prefix, without a hash table.
private def expectedIssue (rows : List (Nat × Entry Nat)) : Option (Index.LoadIssue Nat Nat) :=
  rows.zipIdx.findSome? fun ((k,e),i) =>
    let r := rules k
    if (rows.take i).any (fun p => p.1 == k) then some (.duplicateKey i k)
    else if e.level < r.low ∨ r.high < e.level then some (.invalidLevel i k e.level r.low r.high)
    else e.seen.zipIdx.findSome? fun (c,j) =>
      if (e.seen.take j).contains c then some (.duplicateCause i k j c) else none

-- Within a row, the key takes priority over the level, then the first repeated cause.
#guard match Index.loadChecked rules [(0,⟨1,[3]⟩),(0,⟨2,[3,3]⟩)] with
  | .error (.duplicateKey 1 0) => true
  | _ => false
#guard match Index.loadChecked rules [(1,⟨3,[4,4]⟩)] with
  | .error (.invalidLevel 0 1 3 (-1) 2) => true
  | _ => false
#guard match Index.loadChecked rules [(0,⟨0,[4]⟩),(1,⟨1,[9,4,4,9]⟩),(0,⟨2,[]⟩)] with
  | .error (.duplicateCause 1 1 2 4) => true
  | _ => false

-- Every list of up to four rows, including repeated keys with equal or different entries.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let options : List (Nat × Entry Nat) :=
    [(0,⟨0,[]⟩),(0,⟨1,[3,4]⟩),(1,⟨2,[4,3]⟩),(2,⟨-1,[3]⟩),(3,⟨0,[4]⟩),
     (0,⟨2,[]⟩),(1,⟨-2,[]⟩),(2,⟨1,[3,4,3]⟩)]
  (List.range 5).all fun n =>
    (List.range (options.length ^ n)).all fun code =>
      let rows := (List.range n).filterMap fun i =>
        options[code / options.length ^ i % options.length]?
      let result := Index.load? rules rows
      let checked := Index.loadChecked rules rows
      (Index.loadIndexed? rules rows).map Index.save == result.map Index.save &&
        result.isSome == decide (Index.Accepts rules rows) &&
        (result.all fun s => s.save.length == n && rows.all fun (k,e) => s.table[k]? == some e) &&
        match checked, expectedIssue rows with
        | .ok s, none => result.map Index.save == some s.save
        | .error issue, some expected => issue == expected
        | _, _ => false

-- Histories use separate sets, even when every key and cause has the same hash.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  [8,9,32].all fun n =>
    let ids := List.range n
    let rows : List (Nat × Entry Nat) := [(1,⟨1,ids⟩),(2,⟨0,ids.reverse⟩)]
    let restored := Index.loadIndexed? rules rows
    (restored.any fun s => (s.read 1).seen == ids && (s.read 2).seen == ids.reverse) &&
      (Index.loadIndexed? rules [(1,⟨0,0 :: ids.tail ++ [0]⟩)]).isNone &&
      (Index.loadIndexed? rules [(2,⟨0,ids ++ [n-1]⟩)]).isNone &&
      (Index.loadIndexed? rules (rows ++ [(1,⟨2,[]⟩)])).isNone

private def fast := Index.system rules
private def slow := Standing.system rules

private def ascending (a b : Nat) := decide (a ≤ b)

#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let empty := Index.empty rules
  let first := empty.rebuild [[(2,4),(0,0),(1,3)],[(2,1)]]
  let other := empty.rebuild [[(1,3),(2,4),(0,0)],[(2,1)]]
  let rows : List (Nat × Entry Nat) := [(0,⟨1,[0]⟩),(1,⟨-1,[3]⟩),(2,⟨0,[1,4]⟩)]
  empty.saveSorted ascending == [] &&
    first.saveSorted ascending == rows && other.saveSorted ascending == rows &&
    first.saveSorted (fun a b => ascending b a) == rows.reverse &&
    (first.advance [(0,2)]).saveSorted ascending == (0,⟨1,[2,0]⟩) :: rows.tail

-- A comparator that ties every key guarantees only a permutation of the saved rows.
example (s : Index rules) : (s.saveSorted (fun _ _ => true)).Perm s.save :=
  s.saveSorted_perm (fun _ _ => true)

example (s : Index rules) (le : Nat → Nat → Bool) :
    (load (s.saveSorted le)).map Index.read = some s.read :=
  s.load_saveSorted le

example (s : Index rules) (le : Nat → Nat → Bool) (scenes : List (List (Nat × Nat))) :
    ((load (s.saveSorted le)).bind fun t => fast.runFrom t scenes).map
        (fun c => (⟨c.state.read,c.signals⟩ : Change (Nat → Entry Nat) (Nat × Report Nat))) =
    slow.runFrom s.read scenes :=
  s.resume_sorted_eq le scenes

example (s : Index rules) :
    (load s.save.reverse).map (fun t => t.saveSorted ascending) = some (s.saveSorted ascending) :=
  s.saveSorted_load_perm (List.reverse_perm _) ascending
    (by simp [ascending]; omega) (by simp [ascending]; omega) (by simp [ascending]; omega)

-- An explicit initial row and an absent row give the same reading but different saves.
#guard (load [(0,(rules 0).start)]).any fun restored =>
  let empty := Index.empty rules
  restored.read 0 == empty.read 0 && restored.saveSorted ascending != empty.saveSorted ascending

-- Silent cancellation and saturation must consume causes across a save boundary.
#guard match fast.replay [[(0,0),(1,2),(1,3)],[(0,2)]] with
  | none => false
  | some c =>
    c.signals.length == 1 && c.state.save.length == 2 &&
    match (load c.state.save.reverse).bind fun t =>
        fast.runFrom t [[(0,1)],[(0,2),(1,2)]] with
    | none => false
    | some d =>
      d.state.read 0 == ⟨0,[1,2,0]⟩ && d.state.read 1 == ⟨0,[2,3]⟩ &&
      d.state.read 2 == (rules 2).start && d.signals == [(0,⟨1,[1],-1,0⟩)]

private def check (n : Nat) : Bool :=
  let catalog : List (List (Nat × Nat)) :=
    [[],[(0,0)],[(1,1)],[(0,0),(1,2)],[(0,0),(0,1)],[(1,0),(1,0),(0,3)]]
  let scenes := (List.range 4).map fun i => catalog[n / 6^i % 6]?.getD []
  match slow.replay scenes with
  | none => false
  | some ref =>
    (List.range 5).all fun i =>
      match fast.replay (scenes.take i) with
      | none => false
      | some before =>
        match (load before.state.save).bind fun t => fast.runFrom t (scenes.drop i) with
        | none => false
        | some after =>
          before.signals ++ after.signals == ref.signals &&
          [0,1,2].all fun k => after.state.read k == ref.state k

#guard (List.range 1296).all check

#guard match fast.replay (List.replicate 20000 [(1,0)]) with
  | none => false
  | some c => c.state.read 1 == ⟨1,[0]⟩ && c.signals.length == 1 && c.state.save.length == 1

end GamelibTest.StandingIndex
