import Gamelib.Core.EraseIndices
import Gamelib.Logic.Bands
import Gamelib.Logic.Basic
import Gamelib.Logic.Decision
import Gamelib.Logic.Ranking
import Gamelib.Logic.Specification

namespace GamelibTest.Logic
open Gamelib

private def rows : Decision Nat Nat := [
  onValue "first" (· ≤ 1) 10,
  onValue "second" (· == 1) 20,
  onValue "first" (· == 2) 30]

private def audit := rows.audit [0,1,2,3]
#guard rows.explain 1 == some ("first", 10)
#guard rows.allOutputs 1 == [10,20]
#guard rows.run 3 == none
#guard audit.gaps == [3]
#guard audit.overlaps == [(1,["first","second"])]
#guard audit.duplicates == ["first"]
#guard audit.unused == ["second"]
#guard !audit.unique
#guard !(rows.audit [0,2]).unique
#guard (Decision.audit (rows.take 1) [0,1]).unique

private def graph : Graph Nat Nat Unit := ⟨[0,1], (· == ·), fun n _ m => n + 1 == m⟩
private def rule := requires (Rule.has 0) () (.has 1)
example : Valid graph rule := (valid_iff_no_violations graph rule).mpr (by decide)
#guard violations {graph with nodes := [0]} rule == [0]
#guard violations graph (.both (.has 0) (.has 1)) == [0,1]

private def positive : Requirement Nat := ⟨"positive", fun n => n > 0⟩
private def spec : Specification Nat := ⟨"bound", [positive], []⟩
example : spec.Valid 1 := by simp [spec, Specification.Valid, positive]
example : ¬spec.Valid 0 := by simp [spec, Specification.Valid, positive]
private def empty : Rulebook Nat Unit := ⟨fun _ _ => False, [], []⟩
example : ¬empty.Valid 0 := by simp [Rulebook.Valid, empty]

private def order := preferBy (T := Nat × Nat) [ascending Prod.fst, ascending Prod.snd]
#guard order (1,2) (1,3) && order (1,2) (1,2)
#guard !order (2,0) (1,3)

example (xs : List Nat) :
    bestBy? (fun a b => decide (a ≤ b)) xs = (xs.mergeSort (fun a b => decide (a ≤ b))).head? := by
  apply bestBy?_eq_head?_mergeSort
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Nat.le_total a b

#guard bestBy? order [] == none
#guard bestBy? (preferBy []) ["first","second"] == some "first"

-- The position distinguishes tied labels without adding a third ranking key.
private def byLabel : Nat × Nat → Nat × Nat → Bool :=
  preferBy [ascending (fun x => x.1 / 2), ascending (fun x => x.1 % 2)]

#guard bestBy? byLabel [(3,0),(1,1),(1,2),(2,3)] == some (1,1)
#guard (List.range 6).all fun n => (List.range (4^n)).all fun code =>
  let xs := (List.range n).map fun i => (code / 4^i % 4,i)
  let expected := (List.range 4).findSome? fun label => xs.find? (·.1 == label)
  bestBy? byLabel xs == expected && (xs.mergeSort byLabel).head? == expected

end GamelibTest.Logic

namespace GamelibTest.Bands
open Gamelib

private def levels := [(0,"start"),(2,"old"),(2,"new"),(10^40,"last")]
private def tiers := Band.fromThresholds Prod.fst levels
#guard tiers.map (fun b => (b.first,b.stop)) ==
  [(0,some 2),(2,some (10^40)),(10^40,none)]
#guard Band.partitioned tiers
#guard Band.resolve tiers (by decide) 1 == some (0,"start")
#guard Band.resolve tiers (by decide) 2 == some (2,"new")
#guard Band.resolve tiers (by decide) (10^80) == some (10^40,"last")
#guard (Band.audit tiers).unique

#guard
  let bands := Band.fromThresholds (· / 2) (List.range 100000)
  bands.length == 50000 &&
    bands.zipIdx.all fun (b,i) =>
      b.first == i && b.output == some (2*i+1) &&
      b.stop == (if i == 49999 then none else some (i+1))

#guard Band.resolve (Band.fromThresholds id ([] : List Nat)) (by decide) 0 == none
#guard (List.range 5).all fun a => (List.range 5).all fun b => (List.range 5).all fun c =>
  let choices := [(a,1),(a+b,2),(a+b+c,3)]
  let table := Band.fromThresholds Prod.fst choices
  Band.partitioned table && (List.range 15).all fun n =>
    (Band.table table).allOutputs n == [(choices.filter (·.1 ≤ n)).getLast?]

private def summary (old new : List (Band Nat)) :=
  (Band.diff old new).map fun r => (r.first,r.stop,r.output)

private def before := [Band.mk "starter" 0 (some 3) 4,Band.mk "usual" 3 none 6]
private def after := [Band.mk "split" 0 (some 1) 2,Band.mk "second" 1 (some 3) 2,
  Band.mk "usual" 3 (some 8) 6,Band.mk "late" 10 none 9]
#guard summary before after ==
  [(0,some 3,some 4,some 2),(8,some 10,some 6,none),(10,none,some 6,some 9)]
#guard summary [] [⟨"late",10^60,none,3⟩] == [(10^60,none,none,some 3)]
#guard summary before [⟨"renamed",0,some 3,4⟩,⟨"next",3,none,6⟩] == []
#guard summary before (before ++ [⟨"shadowed",1,none,9⟩]) == []
#guard summary [] [⟨"empty",4,some 4,1⟩,⟨"inverted",9,some 3,2⟩] == []
#guard summary before (⟨"override",2,some 4,7⟩ :: before) ==
  [(2,some 3,some 4,some 7),(3,some 4,some 6,some 7)]

private def revision (mask : Nat) : List (Band Nat) :=
  [Band.mk "priority" 1 (some 4) 7, Band.mk "start" 0 (some 2) 1,
    Band.mk "end" 3 none 2, Band.mk "fallback" 0 none 0].zipIdx.filterMap fun (r,i) =>
      if mask.testBit i then some r else none

#guard (List.range 16).all fun i => (List.range 16).all fun j =>
  let a := revision i
  let b := revision j
  let changes := Band.diff a b
  let delta := fun n => ((Band.table a).run n,(Band.table b).run n)
  let check := fun n =>
    let (x,y) := delta n
    (Band.table changes).allOutputs n == (if x == y then [] else [(x,y)])
  ([0,1,2,3,4,5,10^40].all check) &&
    changes.all fun r => r.accepts r.first &&
      (r.first == 0 || delta (r.first-1) != r.output) &&
      r.stop.all fun n => delta n != r.output

private def bracket (stop : Nat) : List (Band Bool) :=
  [⟨"low",0,some stop,false⟩,⟨"high",1000000,none,true⟩]

#guard Band.partitioned (bracket 1000000)
#guard Band.resolve (bracket 1000000) (by decide) 1000000
#guard !Band.resolve (bracket 1000000) (by decide) 999999
#guard (Band.audit (bracket 999999)).gaps == [999999]
#guard (Band.audit (bracket 1000001)).overlaps == [(1000000,["low","high"])]
#guard !Band.partitioned ([] : List (Band Unit))
#guard !Band.partitioned [⟨"finite",0,some 4,true⟩]
#guard Band.partitioned [⟨"empty",9,some 9,0⟩,⟨"all",0,none,1⟩]
#guard (Band.audit [⟨"empty",9,some 9,0⟩,⟨"all",0,none,1⟩]).unused == ["empty"]

private def base : Band Bool := ⟨"base",2,none,true⟩
private def constraints : List (Band Nat) := [⟨"a",3,none,0⟩,⟨"b",1,some 4,1⟩]
#guard (base.common constraints).any fun b =>
  b.label == "base" && b.output && b.first == 3 && b.stop == some 4
#guard (base.common (bracket 1000000)).isNone
#guard (Band.conflict constraints).isNone
#guard (Band.conflict ([] : List (Band Nat))).isNone
#guard (Band.conflict (bracket 1000000)).any fun (a,b) => a.label == "high" && b.label == "low"
#guard (Band.conflict [⟨"empty",7,some 7,()⟩]).isSome

private def bounded : Band Unit := ⟨"bounded",2,some 7,()⟩
#guard bounded.closest? 0 == some 2
#guard bounded.closest? 5 == some 5
#guard bounded.closest? 7 == some 6
#guard (Band.closest? {bounded with first := 7} 8).isNone
#guard (Band.closest? {bounded with first := 0, stop := some 0} 0).isNone
#guard base.closest? 1000000000 == some 1000000000

#guard match Band.fit [(0,bounded),(1,{bounded with first := 3,stop := none})] (fun _ => 9) with
  | .ok f => f 0 == 6 && f 1 == 9 && f 2 == 9
  | _ => false
#guard match Band.fit [(0,bounded),(0,{bounded with first := 7,stop := none})] id with
  | .error (k,x,y) => k == 0 && x.first == 7 && y.stop == some 7
  | _ => false

-- Interleave keys with the same hash and check the order of conflicting rows.
private structure Setting where
  id : Nat
  deriving DecidableEq

private instance : Hashable Setting where
  hash _ := 0

private def sampleLimits (code : Nat) :=
  (List.range 4).map fun i =>
    let digit := code / (8^i) % 8
    let key : Setting := ⟨digit % 2⟩
    let row : Band Nat := match digit / 2 with
      | 0 => ⟨"low",0,some 3,i⟩
      | 1 => ⟨"high",3,none,i⟩
      | 2 => ⟨"wide",1,some 6,i⟩
      | _ => ⟨"empty",2,some 2,i⟩
    (key,row)

private def compareFits (code : Nat) :=
  let limits := sampleLimits code
  let target := fun k : Setting => 8*k.id
  match Band.fit limits target, Band.fitIndexed limits target,
      Band.feasibleRanges limits, Band.feasibleRangesIndexed limits with
  | .ok a, .ok b, .ok rs, .ok indexed =>
    let summary := fun (xs : List (Setting × Band Unit)) =>
      xs.map fun (entry : Setting × Band Unit) => (entry.1,entry.2.first,entry.2.stop)
    summary rs == summary indexed &&
      rs.map Prod.fst == (limits.map Prod.fst).eraseDups &&
      ([0,1,2].all fun i =>
        let k : Setting := ⟨i⟩
        let expected := ((rs.lookup k).bind (fun r => r.closest? (target k))).getD (target k)
        a k == expected && b k == expected) &&
      rs.all fun (k,r) =>
        r.accepts r.first && r.closest? (target k) == some (a k) &&
        (List.range 8).all fun n =>
          r.accepts n == (Band.atKey limits k).all (fun row => row.accepts n)
  | .error (k,x,y), .error e, .error f, .error g =>
    [e,f,g].all fun (j,u,v) => k == j && x.output == u.output && y.output == v.output
  | _,_,_,_ => false

#guard (List.range 4096).all compareFits

-- Every nonempty intersection in this sample contains a value from 0 through 3.
private def compareFirstConflict (code : Nat) :=
  let limits := sampleLimits code
  let expected := limits.zipIdx.findSome? fun ((k,_),i) => do
    let rows := (limits.take (i+1)).filterMap fun (j,r) => if j == k then some r else none
    if (List.range 4).any (fun n => rows.all (fun r => r.accepts n)) then none
    else
      let a ← rows.find? fun r => rows.all (fun s => s.first ≤ r.first)
      let b ← rows.find? fun r => !r.accepts a.first
      return (i,k,a.output,b.output)
  (Band.firstConflict? limits).map (fun (i,k,a,b) => (i,k,a.output,b.output)) == expected

#guard (List.range 4096).all compareFirstConflict
#guard (Band.firstConflict? ([] : List (Nat × Band Unit))).isNone
#guard (Band.firstConflict? [(0,Band.mk "empty" 4 (some 4) 8)]).any fun (i,k,a,b) =>
  (i,k,a.output,b.output) == (0,0,8,8)

-- Key 1 fails first. Ignore the later, stricter lower bound and break ties by row.
#guard
  let limits : List (Setting × Band Nat) :=
    [(⟨0⟩,⟨"cap",0,some 2,0⟩),(⟨1⟩,⟨"floor",3,none,1⟩),(⟨1⟩,⟨"floor",3,none,2⟩),
     (⟨1⟩,⟨"cap",0,some 3,3⟩),(⟨0⟩,⟨"floor",2,none,4⟩),(⟨1⟩,⟨"floor",4,none,5⟩)]
  (Band.firstConflict? limits).any fun (i,k,a,b) =>
    (i,k.id,a.output,b.output) == (3,1,1,3)

-- The first rejecting row can have a looser upper bound than a later row.
#guard
  let limits := [(0,Band.mk "first" 0 (some 7) 0),(0,Band.mk "tight" 0 (some 3) 1)] ++
    List.replicate 99997 (0,Band.mk "open" 2 none 2) ++ [(0,Band.mk "last" 7 none 3)]
  (Band.firstConflict? limits).any fun (i,k,a,b) =>
    (i,k,a.label,a.first,a.stop,a.output) == (99999,0,"last",7,none,3) &&
    (b.label,b.first,b.stop,b.output) == ("first",0,some 7,0)

-- Try all 16 settings for the two colliding keys before and after each deletion.
private def compareRemovals (code : Nat) :=
  let limits := sampleLimits code
  let fits := fun rows : List (Setting × Band Nat) =>
    (List.range 4).any fun a => (List.range 4).any fun b => rows.all fun (k,r) =>
      let n := if k.id == 0 then a else b
      r.first ≤ n && r.stop.all (n < ·)
  let expected := if fits limits then []
    else (List.range limits.length).filter fun i => fits (limits.eraseIdx i)
  Band.singleRemovals limits == expected

#guard (List.range 4096).all compareRemovals

private def floorRow := (0,Band.mk "floor" 3 none ())
private def capRow := (0,Band.mk "cap" 0 (some 3) ())
private def spare := (1,Band.mk "other" 1 none ())

#guard Band.singleRemovals ([] : List (Nat × Band Unit)) == []
#guard Band.singleRemovals [floorRow,spare] == []
#guard Band.singleRemovals [floorRow,spare,capRow] == [0,2]
#guard Band.singleRemovals [capRow,spare,floorRow] == [0,2]
#guard Band.singleRemovals [floorRow,capRow,capRow] == [0]
#guard Band.singleRemovals [capRow,capRow,floorRow] == [2]
#guard Band.singleRemovals [floorRow,(0,Band.mk "empty" 3 (some 3) ()),spare] == [1]
#guard Band.singleRemovals [floorRow,capRow,(1,floorRow.2),(1,capRow.2)] == []

-- A stricter final floor rules out the repair that dropped the first floor.
#guard Band.singleRemovals ([floorRow,capRow] ++ List.replicate 50000 spare ++
  [(0,Band.mk "later" 4 none ())]) == [1]

-- Enumerate values in ascending order. Keep the first maximum even when all scores are zero.
private def bruteValue (rows : List (Band Nat)) :=
  let count := fun n => rows.countP fun r => r.first ≤ n && r.stop.all (n < ·)
  (List.range 7).foldl (fun best n => if count best < count n then n else best) 0

private def checkRetained {K O : Type} [DecidableEq K] [Hashable K] [BEq O]
    (limits : List (K × Band O)) (removed : List Nat) (values : K → Nat) :=
  let kept := Band.maximumFeasible limits
  let fields := fun p : K × Band O => (p.1,p.2.label,p.2.first,p.2.stop,p.2.output)
  kept.map fields == (eraseIndices limits removed).map fields &&
    kept.all fun (k,r) => r.accepts (values k)

private def compareOptimal (code : Nat) :=
  let limits := sampleLimits code
  let expected := fun k => bruteValue (limits.filterMap fun (j,r) => if j == k then some r else none)
  let values := (Band.bestSettings limits).run
  let reject := fun (a b : Nat) => limits.zipIdx.filterMap fun ((k,r),i) =>
    let n := if k.id == 0 then a else b
    if n < r.first || r.stop.any (· ≤ n) then some i else none
  let removed := Band.minimumRemovals limits
  Band.bestValue (limits.map Prod.snd) == bruteValue (limits.map Prod.snd) &&
    (List.range 3).all (fun i => values ⟨i⟩ == expected ⟨i⟩) &&
    removed == reject (expected ⟨0⟩) (expected ⟨1⟩) &&
    checkRetained limits removed values &&
    (List.range 4).all fun a => (List.range 4).all fun b =>
      removed.length ≤ (reject a b).length

#guard (List.range 4096).all compareOptimal
#guard Band.bestValue ([] : List (Band Unit)) == 0
#guard Band.bestValue [Band.mk "empty" 9 (some 9) (),Band.mk "reversed" 7 (some 1) ()] == 0
#guard (Band.bestSettings ([] : List (Nat × Band Unit))).run 7 == 0
#guard Band.minimumRemovals ([] : List (Nat × Band Unit)) == []
#guard Band.minimumRemovals [floorRow,capRow] == [0]
#guard Band.minimumRemovals [floorRow,capRow,floorRow] == [1]
#guard
  let n := 10^80
  Band.bestValue [Band.mk "later" (n+1) none (),Band.mk "early" n (some (n+1)) ()] == n

-- Disjoint one-tick ranges tie. The smallest value occurs in the final row.
#guard
  let rows := (List.range 100000).reverse.map fun i =>
    (0,Band.mk "only" (i+1) (some (i+2)) ())
  (Band.bestSettings rows).run 0 == 1 && Band.minimumRemovals rows == List.range 99999

private def manyOptimal (count : Nat) :=
  let keys := List.range count
  let rows := keys.flatMap fun k =>
    [(k,Band.mk "high" (k+2) none ()),(k,Band.mk "low" (k+1) (some (k+2)) ())]
  let values := Band.bestSettings rows
  let removed := Band.minimumRemovals rows
  Band.bestValue (rows.map Prod.snd) == count &&
    (keys.all fun k => values.run k == k+1) && removed == keys.map (2 * ·) &&
    checkRetained rows removed values.run

#guard manyOptimal 10000

#guard (Band.bestSettings [floorRow]).runMany [] == []
#guard (Band.bestSettings [floorRow,spare]).runMany [1,7,0,1] == [1,0,3,1]

example {K O : Type} [DecidableEq K] [Hashable K] (rows : List (K × Band O)) (keys : List K) :
    (Band.bestSettings rows).runMany keys = keys.map (fun k => Band.bestValue (Band.atKey rows k)) := by
  rw [Memoized.runMany_eq]
  exact List.map_congr_left fun k _ => Band.bestSettings_eq rows k

-- Keep this table local and closed to catch rebuilding the index for each lookup.
#guard
  let keys := List.range 10000
  let rows := keys.flatMap fun k =>
    [(k,Band.mk "high" (k+2) none ()),(k,Band.mk "low" (k+1) (some (k+2)) ())]
  (Band.bestSettings rows).runMany (keys ++ [9999,10000,0,10000]) ==
    keys.map (· + 1) ++ [10000,0,1,0]

-- The two colliding keys each need only values 0 through 3 for these ranges.
private def assignments := (List.range 16).map fun i (k : Setting) =>
  if k.id == 0 then i/4 else i%4

private def acceptsAt (f : Setting → Nat) (p : Setting × Band Nat) :=
  p.2.first ≤ f p.1 && p.2.stop.all (f p.1 < ·)

private def leastWinner (score : (Setting → Nat) → Nat) (legal : List (Setting → Nat))
    (chosen : Setting → Nat) :=
  let best := score chosen
  legal.all fun f =>
    let candidate := score f
    candidate < best || (candidate == best && chosen ⟨0⟩ ≤ f ⟨0⟩ && chosen ⟨1⟩ ≤ f ⟨1⟩)

private def compareRequired (code : Nat) :=
  let rows := sampleLimits code
  let required := rows.take 2
  let optional := rows.drop 2
  let legal := assignments.filter fun f => required.all (acceptsAt f)
  let score := fun f => optional.countP (acceptsAt f)
  let keys : List Setting := [⟨0⟩,⟨1⟩,⟨2⟩]
  match Band.fitRequired required optional, Band.fitIndexed required (fun _ => 0) with
  | .ok settings, .ok _ =>
    required.all (acceptsAt settings.run) && leastWinner score legal settings.run &&
      (Band.fitRequired required.reverse optional.reverse).toOption.map (Memoized.runMany · keys) ==
        some (settings.runMany keys)
  | .error (k,a,b), .error (j,c,d) =>
    let fields := fun r : Band Nat => (r.label,r.first,r.stop,r.output)
    legal.isEmpty && k == j && fields a == fields c && fields b == fields d
  | _,_ => false

#guard (List.range 4096).all compareRequired
#guard (Band.fitRequired ([] : List (Nat × Band String)) ([] : List (Nat × Band Unit))).toOption.any
  fun settings => settings.run 9 == 0

-- The most popular value lies below the required floor. Repeated votes still count inside it.
#guard
  let n := 10^80
  let required := [(1,Band.mk "keep" n (some (n+4)) "locked"),(2,Band.mk "other" 6 (some 7) "solo")]
  let optional := List.replicate 3 (1,Band.mk "low" 0 (some n) ()) ++
    List.replicate 2 (1,Band.mk "target" (n+2) (some (n+3)) ()) ++
    [(1,Band.mk "floor" 0 (some (n+1)) ()),(0,Band.mk "only" 42 (some 43) ())]
  (Band.fitRequired required optional).toOption.any fun settings =>
    settings.runMany [1,2,0,9] == [n+2,6,42,0]

#guard
  let keys := List.range 10000
  let required := keys.map fun k => (k,Band.mk "range" (k+2) (some (k+5)) ())
  let optional := keys.map fun k => (k,Band.mk "target" (k+4) none k)
  (Band.fitRequired required optional).toOption.any fun settings =>
    settings.runMany keys == keys.map (· + 4)

#guard
  let optional := (List.range 100000).map fun i => (0,Band.mk "lower" i none i)
  (Band.fitRequired [(0,Band.mk "cap" 0 (some 40001) ())] optional).toOption.any
    fun settings => settings.run 0 == 40000

private def compareWeighted (required optional : List (Setting × Band Nat)) :=
  let score := fun f => optional.foldl (fun n p => if acceptsAt f p then n + p.2.output else n) 0
  let legal := assignments.filter fun f => required.all (acceptsAt f)
  let free := Band.bestWeightedSettings id optional
  let unit := Band.bestWeightedSettings (fun _ => 1) optional
  let keys : List Setting := [⟨0⟩,⟨1⟩,⟨2⟩]
  let unitFit := Band.fitWeighted (fun _ => 1) required optional
  let ordinary := Band.fitRequired required optional
  let allRows := optional.map Prod.snd
  let single := Band.bestWeightedValue id allRows
  let singleScore := fun n => score (fun _ => n)
  let constrained := match Band.fitWeighted id required optional with
    | .error _ => legal.isEmpty
    | .ok settings =>
      required.all (acceptsAt settings.run) && leastWinner score legal settings.run &&
        (Band.fitWeighted id required.reverse optional.reverse).toOption.map (·.runMany keys) ==
          some (settings.runMany keys) &&
        Band.satisfiedWeight id optional settings.run == score settings.run
  constrained && leastWinner score assignments free.run &&
    (List.range 4).all (fun n => singleScore n < singleScore single ||
      (singleScore n == singleScore single && single ≤ n)) &&
    unit.runMany keys == (Band.bestSettings optional).runMany keys &&
    unitFit.toOption.map (·.runMany keys) == ordinary.toOption.map (·.runMany keys) &&
    Band.bestWeightedValue (fun _ => 1) allRows == Band.bestValue allRows

#guard (List.range 4096).all fun code =>
  let rows := sampleLimits code
  -- The second split gives one optional row zero weight.
  compareWeighted (rows.take 1) (rows.drop 1) && compareWeighted (rows.drop 2) (rows.take 2)
#guard Band.bestWeightedValue id ([] : List (Band Nat)) == 0
#guard Band.bestWeightedValue id [Band.mk "ignore" 21 none 0] == 0

-- Key 0 has two tied ranges, key 1 has only a required floor and key 2 has no positive vote.
#guard
  let required := [floorRow,spare,(2,Band.mk "floor" 5 none ())]
  let optional := [(0,Band.mk "late" 9 none 7),(0,Band.mk "early" 4 (some 6) 7),
    (2,Band.mk "zero" 10 none 0)]
  [required,required.reverse].all fun req => [optional,optional.reverse].all fun opt =>
    (Band.fitWeighted id req opt).toOption.map (·.runMany [0,1,2]) == some [4,1,5] &&
    (Band.fitRequired req opt).toOption.map (·.runMany [0,1,2]) == some [4,1,10]

#guard match Band.fitWeighted id [floorRow,capRow] [(0,Band.mk "prize" 4 none (10^80))] with
  | .error (0,a,b) => a.label == "floor" && b.label == "cap"
  | _ => false

-- Key 2 fails first, but key 9 appears first and has two equally strict floors.
#guard
  let required := [(9,Band.mk "cap" 0 (some 4) 1),(2,Band.mk "high" 3 none 2),
    (2,Band.mk "low" 0 (some 3) 3),(9,Band.mk "floor" 4 none 4),(9,Band.mk "floor" 4 none 5)]
  let optional := (List.range 100000).map fun i => (i,Band.mk "bonus" i none i)
  let fields := fun r : Band Nat => (r.label,r.first,r.stop,r.output)
  match Band.firstConflict? required, Band.feasibleRangesIndexed required,
      Band.fitWeighted id required optional with
  | some (2,2,_,_), .error (9,a,b), .error (9,c,d) =>
    (a.output,b.output) == (4,1) && fields a == fields c && fields b == fields d
  | _,_,_ => false

example {K R O : Type} [DecidableEq K] [Hashable K] (weight : O → Nat)
    (required : List (K × Band R)) (optional : List (K × Band O)) (bad : K × Band R × Band R)
    (h : Band.feasibleRangesIndexed required = .error bad) :
    Band.fitWeighted weight required optional = .error bad :=
  (Band.fitWeighted_error_iff weight required optional bad).mpr h

-- Neither a high reward outside the legal range nor a zero-weight row changes the optimum.
#guard
  let n := 10^80
  let rows := [(0,Band.mk "blocked" 0 (some 3) (2*n)),(0,Band.mk "low" 3 (some 4) n),
    (0,Band.mk "high" 4 none (n+1)),(1,Band.mk "zero" 7 none 0)]
  (Band.fitWeighted id [floorRow] rows).toOption.any fun v =>
    v.runMany [0,1,2] == [4,0,0] && Band.satisfiedWeight id rows v.run == n+1

#guard
  let keys := List.range 10000
  let required := keys.map fun k => (k,Band.mk "minimum" k none ())
  let optional := keys.flatMap fun k =>
    [(k,Band.mk "low" k (some (k+1)) 1),(k,Band.mk "high" (k+1) (some (k+2)) 2)]
  (Band.fitWeighted id required optional).toOption.any fun settings =>
    settings.runMany keys == keys.map (· + 1) &&
      Band.satisfiedWeight id optional settings.run == 20000

-- Reuse each pair of required rows across all 64 pairs of preferences on colliding keys.
private def comparePrepared (code : Nat) :=
  let required := (sampleLimits code).take 2
  let scenarios := [] :: (List.range 64).map fun i => (sampleLimits i).take 2
  let keys : List Setting := [⟨0⟩,⟨1⟩,⟨2⟩]
  match Band.prepareWeighted (fun i : Nat => i+1) required with
  | .error (k,a,b) =>
    let fields := fun r : Band Nat => (r.label,r.first,r.stop,r.output)
    match Band.fitWeighted (fun i : Nat => i+1) required [] with
    | .error (j,c,d) => k == j && fields a == fields c && fields b == fields d
    | .ok _ => false
  | .ok prepared =>
    let results := prepared.runMany scenarios
    results.length == scenarios.length && (results.zip scenarios).all fun (settings,optional) =>
      required.all (acceptsAt settings.run) &&
        (Band.fitWeighted (fun i : Nat => i+1) required optional).toOption.map
          (Memoized.runMany · keys) == some (settings.runMany keys)

#guard (List.range 64).all comparePrepared

example {K R O : Type} [DecidableEq K] [Hashable K] (weight : O → Nat)
    (required : List (K × Band R)) {prepared : Memoized (List (K × Band O)) (Memoized K Nat)}
    (h : Band.prepareWeighted weight required = .ok prepared) (optional : List (K × Band O)) :
    Band.fitWeighted weight required optional = .ok (prepared.run optional) :=
  Band.prepareWeighted_ok weight required h optional

#guard
  let keys := List.range 10000
  let required := keys.map fun k => (k,Band.mk "range" (k+1) (some (k+3)) ())
  let scenarios := keys.map fun k => [(k,Band.mk "prefer" (k+2+k%2) none 1)]
  let expected := keys.map (fun k => if k%2 == 0 then k+2 else k+1)
  (Band.prepareWeighted (id : Nat → Nat) required).toOption.any fun prepared =>
    match prepared.runMany (scenarios.flatten :: scenarios) with
    | [] => false
    | allKeys :: singleKeys =>
      allKeys.runMany keys == expected &&
        singleKeys.zipWith (fun settings k => settings.run k) keys == expected

private def manySettings (count : Nat) :=
  let keys := List.range count
  let limits := keys.flatMap fun k =>
    [(k,Band.mk "minimum" k none ()),(k,Band.mk "maximum" 0 (some (k+1)) ())]
  match Band.fitIndexed limits (fun _ => count), Band.feasibleRangesIndexed limits with
  | .ok values, .ok ranges =>
    ranges.map Prod.fst == keys && values (count+1) == count &&
      ranges.all fun (k,r) => values k == k && r.first == k && r.stop == some (k+1)
  | _,_ => false

#guard manySettings 0
#guard manySettings 10000

end GamelibTest.Bands
