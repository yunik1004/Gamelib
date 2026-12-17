import Gamelib.Presentation.Assembly.Attachments
import Gamelib.Presentation.Assembly.AuditPlan
import Gamelib.Presentation.Assembly.Paths

namespace GamelibTest.PresentationPaths
open Gamelib

private def node (id : Nat) (children : List (Mount Nat Nat)) : Part Nat Nat Nat :=
  ⟨⟨id, "base", id⟩, children⟩

private def dag : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩,⟨2,3⟩], node 2 [⟨1,3⟩], node 3 []]
#guard dag.issues.isEmpty
#guard dag.needs 1 [1,1] (· == 3)
#guard (dag.resolve 1 [3]).isNone

#guard ((dag.lineage 1 [1,1]).map (·.map Asset.id)) == some [1,2,3]
#guard ((dag.lineage 1 [2]).map (·.map Asset.id)) == some [1,3]
#guard ((dag.lineage 1 []).map (·.map Asset.id)) == some [1]
#guard (dag.lineage 1 [1,9]).isNone
#guard (dag.lineage 9 []).isNone
#guard (dag.inspectChain 1 [1,1]).toOption.map (·.map Asset.id) == some [1,2,3]
#guard (dag.index.inspectChain 1 []).toOption.map (·.map Asset.id) == some [1]
#guard dag.inspectChain 9 [] matches .error (.missingPart 9)
#guard dag.index.inspectChain 1 [1,9,8] matches .error (.missingSlot 2 9)
#guard (Assembly.inspectChain [node 1 [⟨2,4⟩]] 1 [2,7]) matches .error (.missingPart 4)
#guard dag.opacityAt (fun _ => 1/2) 1 [1,1] == some (1/8)
#guard dag.opacityAt (fun _ => 1/2) 1 [2] == some (1/4)
#guard dag.opacityAt (fun _ => 0) 1 [1,9] == none
#guard dag.opacityAt (fun part => if part.id == 1 then 0 else 2) 1 [2] == none

-- The shared leaf inherits a different opacity through each parent.
private def checkOpacity (root mid leaf : Rat) :=
  let level := fun p : Asset Nat Nat => if p.id == 1 then root else if p.id == 2 then mid else leaf
  let valid := fun x : Rat => 0 ≤ x && x ≤ 1
  dag.opacityAt level 1 [] == (if valid root then some root else none) &&
  dag.opacityAt level 1 [2] == (if valid root && valid leaf then some (root*leaf) else none) &&
  dag.opacityAt level 1 [1,1] ==
    (if valid root && valid mid && valid leaf then some (root*mid*leaf) else none)

#guard let values : List Rat := [-1/3,0,1/4,1/2,2/3,1,4/3]
  values.all fun x => values.all fun y => values.all (checkOpacity x y)

private def dim (x y z : Rat) (p : Asset Nat Nat) :=
  if p.id == 1 then x else if p.id == 2 then y else z

private def inspect (x y z limit : Rat) :=
  dag.checkOpacity (dim x y z) 1 [1,1] limit

#guard inspect 1 1 1 1 matches .ok 1
#guard inspect 1 1 0 0 matches .ok 0
#guard inspect 0 1 1 1 matches .error (.below 0 1 1 0)
#guard inspect 1 0 0 1 matches .error (.below 1 2 1 0)
#guard inspect 0 1 2 1 matches .error (.invalidFactor 3 2)
#guard inspect 2 3 4 1 matches .error (.invalidFactor 1 2)
#guard dag.checkOpacity (dim 2 0 1) 1 [1,4] 1 matches .error (.missingSlot 2 4)
#guard dag.checkOpacity (dim 1 1 1) 9 [] 0 matches .error (.missingPart 9)
#guard dag.checkOpacity (dim 1 1 1) 9 [] 2 matches .error (.invalidMinimum 2)
#guard (Assembly.checkOpacity [node 1 [⟨2,9⟩]] (dim 1 1 1) 1 [2] 1)
  matches .error (.missingPart 9)

-- Compare each crossing with all three prefix products.
private def crossing (x y z limit : Rat) :=
  let levels := [x,x*y,x*y*z]
  match inspect x y z limit, levels.findIdx? (· < limit) with
  | .ok value, none => value == x*y*z
  | .error (.below depth id prior after), some i =>
    depth == i && id == i+1 && [1,x,x*y][i]? == some prior && levels[i]? == some after
  | _, _ => false

#guard let values : List Rat := [0,1/4,1/3,1/2,2/3,3/4,1]
  values.all fun x => values.all fun y => values.all fun z => values.all (crossing x y z)

private def loop : Assembly Nat Nat Nat :=
  [node 1 [⟨1,2⟩], node 2 [⟨1,3⟩], node 3 [⟨1,2⟩]]
#guard loop.issues == [.cycle [2,3,2]]
private def invalid : Assembly Nat Nat Nat :=
  [node 1 [⟨0,2⟩,⟨0,3⟩], node 2 [], node 2 []]
#guard invalid.issues == [.duplicate 2, .occupied 1 0, .missing 1 0 3]

#guard dag.attachmentPathsFor [] == []
#guard dag.attachmentPathsFor [2,9,1,3,2] ==
  [(2,[⟨2,[1]⟩]), (9,[]), (1,[⟨1,[1]⟩,⟨1,[1,1]⟩,⟨1,[2]⟩]), (3,[]), (2,[⟨2,[1]⟩])]
#guard invalid.attachmentPathsFor [1,2,1] == [(1,[]),(2,[]),(1,[])]
#guard loop.attachmentPathsFor [1,3] == [(1,[]),(3,[])]

private def collectId (n : Nat) (asset : Asset Nat Nat) := 10*n + asset.id
#guard (dag.foldPath collectId 0 1 [1,1]).toOption == some (123,node 3 [])
#guard (dag.foldPath collectId 0 1 []).toOption == some (1,node 1 [⟨1,2⟩,⟨2,3⟩])
#guard dag.foldPath collectId 0 1 [1,9,8] matches .error (.missingSlot 2 9)
#guard dag.foldPath collectId 0 9 [1] matches .error (.missingPart 9)
#guard (Assembly.foldPath [node 1 [⟨2,4⟩]] collectId 0 1 [2,7])
  matches .error (.missingPart 4)
#guard invalid.foldPath collectId 0 1 [0] matches .ok (12,_)

-- A bounded path can revisit a part. The separate catalog audit rejects cycles.
#guard (loop.foldPath (fun n _ => n+1) 0 1 (List.replicate 100000 1)).toOption.map Prod.fst ==
  some 100001

private def compareWalk (parts : Assembly Nat Nat Nat) (root : Nat) (path : List Nat) :=
  let visits := (List.range (path.length+1)).mapM fun i => parts.resolve root (path.take i)
  let walk := (parts.foldPath collectId 0 root path).toOption
  parts.lineage root path == visits &&
    walk.map Prod.fst == visits.map (fun chain => chain.foldl collectId 0) &&
    walk.map (fun pair => pair.2.asset) == parts.resolve root path

#guard [dag,loop,invalid].all fun parts => (List.range 5).all fun root =>
  (List.range 5).all fun len => (List.range (3^len)).all fun code =>
    compareWalk parts root ((List.range len).map fun i => code / 3^i % 3)

private def shadow : Assembly Nat Nat Nat :=
  [node 1 [⟨2,3⟩,⟨2,4⟩],node 1 [⟨1,4⟩],node 3 [],node 4 []]
#guard shadow.index.child 1 1 == none
#guard shadow.index.child 1 2 == some 3
#guard shadow.index.foldPath collectId 0 1 [1] matches .error (.missingSlot 1 1)
#guard shadow.index.checkOpacity (dim 1 1 0) 1 [2] 1 matches .error (.below 1 3 1 0)

-- Later copies have their own slots. They must neither replace the first
-- child nor supply a missing slot on the first part.
#guard Id.run do
  let parts : Assembly Nat Nat Nat := (List.range 1024).map fun i =>
    node (i % 4) [⟨0,i⟩,⟨0,i+1⟩,⟨i+1,i⟩]
  let index := parts.index
  for i in [:4] do
    if index.child i 0 != some i || index.child i (i+1) != some i then return false
    if (index.child i (i+5)).isSome then return false
  return (index.findPart 4).isNone

private def sameResult {E V : Type} [DecidableEq E] [DecidableEq V] :
    Except E V → Except E V → Bool
  | .error e, .error f => e == f
  | .ok x, .ok y => x == y
  | _, _ => false

#guard [dag,loop,invalid,shadow].all fun parts =>
  let index := parts.index
  let level := dim 1 (1/2) (1/3)
  (List.range 5).all fun root =>
    (List.range 5).all fun len => (List.range (3^len)).all fun code =>
      let path := (List.range len).map fun i => code / 3^i % 3
      index.findPart root == parts.findPart root &&
        index.resolve root path == parts.resolve root path &&
        index.lineage root path == parts.lineage root path &&
        sameResult (index.inspectChain root path) (parts.inspectChain root path) &&
        (index.inspectChain root path).toOption == parts.lineage root path &&
        index.opacityAt level root path == parts.opacityAt level root path &&
        sameResult (index.foldPath collectId 0 root path) (parts.foldPath collectId 0 root path) &&
        sameResult (index.checkOpacity level root path (1/4))
          (parts.checkOpacity level root path (1/4))

private def wide (n : Nat) : Assembly Nat Nat Nat :=
  (List.range n).map (fun i => node i []) ++
    [node n ((List.range n).map fun i => ⟨i,i⟩)]

-- Four edges, each with three possible nodes and one missing target.
-- Vary root order, duplicate slots, repeated IDs and shadowed children.
private def issueSample (n : Nat) : Assembly Nat Nat Nat :=
  let child := fun k => n / 4^k % 4
  let root := node 0 [⟨0,child 0⟩,⟨if n.testBit 8 then 0 else 1,child 1⟩]
  let mid := node 1 [⟨0,child 2⟩]
  let last := node (if n.testBit 9 then 1 else 2) [⟨0,child 3⟩]
  let parts := [root,mid,last] ++ if n.testBit 10 then [node 0 [],node 1 []] else []
  if n.testBit 11 then parts.reverse else parts

#guard (List.range 4096).all fun n =>
  let parts := issueSample n
  parts.issuesIndexed == parts.issues

-- A long prefix must not appear in the reported cycle.
private def chainTo (n : Nat) (tail : List (Mount Nat Nat)) : Assembly Nat Nat Nat :=
  (List.range n).map (fun i => node i [⟨0,i+1⟩]) ++ [node n tail]

#guard (chainTo 10000 []).issuesIndexed.isEmpty
#guard (chainTo 10000 [⟨0,9998⟩]).issuesIndexed == [.cycle [9998,9999,10000,9998]]

-- Finish the deep branch before visiting the root's second slot.
#guard let root := node 10001 [⟨0,0⟩,⟨1,10001⟩]
  let parts : Assembly Nat Nat Nat := root :: chainTo 10000 []
  parts.issuesIndexed == [.cycle [10001,10001]]

-- The second branch reuses a completed descendant before closing a cycle at the root.
#guard let branch : Assembly Nat Nat Nat :=
    [node 0 [⟨0,1⟩,⟨1,2⟩],node 1 [⟨0,3⟩],node 2 [⟨0,3⟩,⟨1,0⟩],node 3 []]
  branch.issuesIndexed == [.cycle [0,2,0]]

#guard (wide 10000).prepareAudit.errors.isEmpty

#guard let index := (wide 10000).index
  (List.range 10000).all fun i =>
    let preview := index.mapContent fun key v => if key == i then v+1 else v
    (index.resolve 10000 [i]).map Asset.id == some i &&
      (preview.resolve 10000 [i]).map Asset.content == some (i+1)

end GamelibTest.PresentationPaths
