import Gamelib.Presentation.Attribution.Completion
import Gamelib.Presentation.Attribution.Diagnosis

namespace GamelibTest.CueCauses
open Gamelib

def alert (id tick : Nat) : CueRule Nat Unit String :=
  ⟨⟨tick,id⟩,(),["bell"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩

def alerts : CuePlan Nat Unit String :=
  ⟨⟨[("bell",[()])]⟩,[alert 7 10,alert 8 11]⟩

def bell (tick : Nat) (cause : Option Nat := none) : Timed Nat (Cue (Option Nat) Unit String) :=
  ⟨tick,cause,(),"bell"⟩

#guard decide (alerts.Admissible 11 ⟨11,7,(),"bell"⟩)
#guard !decide (alerts.Admissible 10 ⟨11,7,(),"bell"⟩)
#guard alerts.causeChoices 11 (bell 11) == [(7,0),(8,1)]
#guard !decide (alerts.Explains 12 [bell 11,bell 12] [(7,0),(8,1)])
#guard !decide (alerts.Explains 13 [bell 11,bell 12] [(7,0)])
#guard !decide (alerts.Explains 13 [bell 11,bell 12] [(7,1),(8,0)])
#guard !decide (alerts.Explains 13 [bell 11,bell 12] [(7,0),(7,0)])
#guard !decide (alerts.Explains 13 [bell 11,bell 12] [(7,0),(8,2)])

#guard match alerts.classifyCauses 13 [bell 11,bell 12] with
  | .multiple a b => a.map Prod.fst != b.map Prod.fst
  | _ => false

#guard alerts.classifyCauses 13 [bell 11 (some 8),bell 12] == .unique [(8,1),(7,0)]
#guard alerts.classifyCauses 13 [bell 10,bell 10] == .impossible

-- Two rule owners can exchange positions without changing either cause.
#guard match {alerts with rules := [alert 7 10,alert 7 10]}.classifyCauses 12 [bell 10,bell 10] with
  | .unique xs => xs.map Prod.fst == [7,7]
  | _ => false

private def veto := {alert 7 10 with count := ⟨0,0,by decide⟩}
#guard {alerts with rules := [alert 7 10,veto]}.classifyCauses 12 [bell 10] == .impossible
#guard {alerts with rules := [alert 8 11,veto]}.classifyCauses 13 [bell 11] == .unique [(8,0)]
#guard alerts.classifyCauses 12 [bell 10,bell 11] == .impossible
#guard alerts.classifyCauses 13 [bell 10,⟨11,none,(),"missing"⟩] == .impossible
#guard {alerts with catalog := ⟨[]⟩}.classifyCauses 13 [bell 10,bell 11] == .impossible
#guard ({alerts with rules := []} : CuePlan Nat Unit String).classifyCauses 13 [] == .unique []

private def samples := (List.range 6).flatMap fun t =>
  [none,some 7,some 8,some 9].map fun id => bell (9+t) id

-- Each rule needs exactly one output, so only two permutations can work.
#guard samples.all fun a => samples.all fun b =>
  let fits := fun (c : Timed Nat (Cue (Option Nat) Unit String)) (id tick : Nat) =>
    (c.event.cause.isNone || c.event.cause == some id) &&
    tick ≤ c.atTime && c.atTime ≤ tick+2
  let valid := (if fits a 7 10 && fits b 8 11 then [[(7,0),(8,1)]] else []) ++
    (if fits a 8 11 && fits b 7 10 then [[(8,1),(7,0)]] else [])
  [[(7,0),(8,1)],[(8,1),(7,0)]].all (fun xs =>
    decide (alerts.Explains 13 [a,b] xs) == valid.contains xs) &&
  (match alerts.explain? 13 [a,b] with
    | none => valid.isEmpty
    | some xs => valid.contains xs) &&
  match alerts.classifyCauses 13 [a,b] with
  | .impossible => valid.isEmpty
  | .unique xs => valid == [xs]
  | .multiple xs ys => xs != ys && valid.contains xs && valid.contains ys

def three := {alerts with rules := [alert 7 10,alert 8 10,alert 9 12]}
def observed := [bell 11,bell 11,bell 12]

#guard three.causeSupport 14 observed == some [[7,8],[7,8],[9]]
#guard three.fillCauses 14 observed == some [bell 11,bell 11,bell 12 (some 9)]
#guard three.fillCauses 14 [bell 11 (some 8),bell 11,bell 12] ==
  some [bell 11 (some 8),bell 11 (some 7),bell 12 (some 9)]

#guard three.fillCauses 14 [bell 11,bell 11,bell 11] == none
#guard three.causeSupport 13 observed == none
#guard ({three with rules := []} : CuePlan Nat Unit String).fillCauses 14 [] == some []
#guard {alerts with rules := [alert 7 10,alert 7 10]}.causeSupport 12 [bell 11,bell 11] ==
  some [[7],[7]]

-- Compute the feasible permutations independently of the assignment search.
private def orders : List (List Nat) :=
  [[7,8,9],[7,9,8],[8,7,9],[8,9,7],[9,7,8],[9,8,7]]

private def times := List.range' 9 7

#guard times.all fun a => times.all fun b => times.all fun c =>
  let ticks := [a,b,c]
  let valid := orders.filter fun order =>
    (ticks.zip order).all fun (t,id) =>
      let start := if id == 9 then 12 else 10
      start ≤ t && t ≤ start+2
  let candidates := (List.range 3).map fun i =>
    [7,8,9].filter fun id => valid.any fun order => order[i]? == some id
  let trace := ticks.map fun t => bell t
  let filled := ticks.zipWith (fun t ids => bell t (if ids.length == 1 then ids.head? else none))
    candidates
  three.causeSupport 14 trace == (if valid.isEmpty then none else some candidates) &&
    three.fillCauses 14 trace == (if valid.isEmpty then none else some filled)

-- Two rules share cause 7. The other cause has a minimum and a spare slot.
private def varied := {alerts with rules := [
  {alert 7 10 with count := ⟨0,1,by decide⟩},
  {alert 7 10 with count := ⟨0,1,by decide⟩},
  {alert 8 10 with count := ⟨1,2,by decide⟩}]}

private def labels : List (Option Nat) := [none,some 7,some 8,some 9]

#guard labels.all fun a => labels.all fun b => labels.all fun c =>
  let known := [a,b,c]
  let possible := [[7,7,8],[7,8,7],[8,7,7],[8,7,8],[8,8,7],[7,8,8]]
  let valid := possible.filter fun ids =>
    (known.zip ids).all fun (hint,k) => hint.isNone || hint == some k
  let support := (List.range 3).map fun i =>
    [7,8].filter fun k => valid.any fun ids => ids[i]? == some k
  let trace := known.map (fun hint => bell 11 hint)
  varied.causeSupport 12 trace == (if valid.isEmpty then none else some support) &&
  match varied.classifyCauses 12 trace with
  | .impossible => valid.isEmpty
  | .unique xs => valid == [xs.map Prod.fst]
  | .multiple xs ys => xs.map Prod.fst != ys.map Prod.fst &&
    valid.contains (xs.map Prod.fst) && valid.contains (ys.map Prod.fst)

-- Every permutation of these simultaneous outputs satisfies the quotas.
#guard let ids := List.range 24
  let p := {alerts with rules := ids.map (fun i => alert i 10)}
  p.causeSupport 12 (List.replicate 24 (bell 10)) == some (List.replicate 24 ids)

#guard let ids := List.range 64
  let p := {alerts with rules := ids.map (fun i => alert i 10)}
  let trace := List.replicate 64 (bell 10)
  p.classifyCauses 12 trace.tail == .impossible &&
    p.explain? 12 (bell 10 :: trace) == none &&
    match p.classifyCauses 12 trace with
    | .multiple xs ys => xs.map Prod.fst != ys.map Prod.fst &&
      (xs.map Prod.fst).mergeSort == ids && (ys.map Prod.fst).mergeSort == ids
    | _ => false

#guard ({alerts with rules := []} : CuePlan Nat Unit String).explain? 13 [] == some []
#guard alerts.explain? 12 [bell 10,bell 11] == none

def waves := {alerts with rules :=
  [alert 7 10,alert 8 10,{alert 9 20 with count := ⟨0,2,by decide⟩}]}

#guard match waves.diagnoseCauses 22 [bell 10,bell 20,bell 21] with
  | .error (.shortage rules outputs minimum) =>
    rules.mergeSort == [0,1] && outputs == [0] && minimum == 2
  | _ => false

#guard match waves.diagnoseCauses 22 [bell 10,bell 11,bell 12,bell 21] with
  | .error (.overload rules outputs maximum) =>
    rules.mergeSort == [0,1] && outputs == [0,1,2] && maximum == 2
  | _ => false

#guard match alerts.diagnoseCauses 12 [bell 10 (some 8),⟨11,none,(),"missing"⟩,bell 13] with
  | .error (.issues errors) =>
    errors == [.unfinished 1 13,.unexpected 0,.binding 1 .missing,.future 2]
  | _ => false

#guard match {alerts with rules := [alert 7 10,veto]}.diagnoseCauses 12 [bell 10] with
  | .error (.issues errors) => errors == [.unexpected 0]
  | _ => false

#guard match alerts.diagnoseCauses 13 [bell 10,bell 13] with
  | .ok xs => xs == [(7,0),(8,1)]
  | _ => false

-- Check both sides of each reported count inequality against the raw ticks.
#guard times.all fun a => times.all fun b => times.all fun c =>
  let ticks := [a,b,c]
  let trace := ticks.map fun t => bell t
  let bad := ticks.zipIdx.filterMap fun (t,i) =>
    if t < 10 then some (CueIssue.unexpected i)
    else if 14 < t then some (.future i) else none
  let positions := fun (rules : List Nat) (all : Bool) =>
    ticks.zipIdx.filterMap fun (t,i) =>
      let can := [0,1,2].filter fun j =>
        if j == 2 then 12 ≤ t && t ≤ 14 else 10 ≤ t && t ≤ 12
      if (if all then can.all rules.contains else can.any rules.contains) then some i else none
  match three.diagnoseCauses 14 trace with
  | .ok xs => bad.isEmpty && orders.contains (xs.map Prod.fst)
  | .error (.issues errors) => !bad.isEmpty && errors == bad
  | .error (.shortage rs os n) =>
    bad.isEmpty && os == positions rs false && n == rs.length && os.length < n
  | .error (.overload rs os n) =>
    bad.isEmpty && os == positions rs true && n == rs.length && n < os.length
  | .error .unassignable => false

private def offset (n : Int) : CuePlan.Offset := ⟨0,1,⟨n,n,by omega⟩⟩

#guard decide (alerts.ExplainsWith 13 [bell 12,bell 11] [offset (-1)] [(7,0),(8,1)])
#guard !decide (alerts.ExplainsWith 13 [bell 12,bell 11] [offset 0] [(7,0),(8,1)])
#guard !decide (alerts.ExplainsWith 13 [bell 11,bell 11]
  [{offset 0 with target := 2}] [(7,0),(8,1)])

#guard alerts.explainWith? 13 [bell 12,bell 11] [offset (-1)] == some [(7,0),(8,1)]
#guard alerts.explainWith? 13 [bell 12,bell 11] [offset 0] == none
#guard alerts.causeSupportWith 13 [bell 11,bell 11] [offset 0] == some [[7,8],[7,8]]
#guard alerts.fillCausesWith 13 [bell 11,bell 11] [{offset 0 with source := 1}] == none
#guard alerts.classifyCausesWith 13 [bell 11,bell 11] [{offset 0 with target := 2}] == .impossible
#guard alerts.explainWith? 13 [bell 11 (some 8),bell 12] [offset 1] == none

-- Both ownership permutations, including reverse trace order and negative lags.
#guard times.all fun a => times.all fun b => (List.range 9).all fun d =>
  let n := (d : Int) - 4
  let valid := (if 10 ≤ a && a ≤ 12 && 11 ≤ b && b ≤ 13 && (b : Int) - a == n
    then [[7,8]] else []) ++ (if 10 ≤ b && b ≤ 12 && 11 ≤ a && a ≤ 13 && (a : Int) - b == n
    then [[8,7]] else [])
  let trace := [bell a,bell b]
  let support := (List.range 2).map fun i =>
    [7,8].filter fun k => valid.any fun xs => xs[i]? == some k
  (decide (alerts.ExplainsWith 13 trace [offset n] [(7,0),(8,1)]) == valid.contains [7,8]) &&
  (decide (alerts.ExplainsWith 13 trace [offset n] [(8,1),(7,0)]) == valid.contains [8,7]) &&
  alerts.causeSupportWith 13 trace [offset n] == (if valid.isEmpty then none else some support) &&
    match alerts.classifyCausesWith 13 trace [offset n] with
    | .impossible => valid.isEmpty
    | .unique xs => valid == [xs.map Prod.fst]
    | .multiple xs ys => xs.map Prod.fst != ys.map Prod.fst &&
      valid.contains (xs.map Prod.fst) && valid.contains (ys.map Prod.fst)

def uncertain := [bell 11,bell 12]
def limits : List CuePlan.Offset :=
  [⟨0,1,⟨1,1,by decide⟩⟩,⟨0,1,⟨-2,2,by decide⟩⟩,⟨0,1,⟨-1,-1,by decide⟩⟩]

#guard match alerts.diagnoseCausesWith 13 uncertain limits with
  | .error (.conflict core) =>
    core == [0,2] &&
    alerts.causeWitness? 13 uncertain limits core 0 == some [(8,1),(7,0)] &&
    alerts.causeWitness? 13 uncertain limits core 2 == some [(7,0),(8,1)]
  | _ => false

#guard match alerts.diagnoseCausesWith 13 uncertain [offset 1,{offset 1 with source := 1}] with
  | .error (.invalidOffset 1) => true
  | _ => false

#guard match alerts.diagnoseCausesWith 13 [bell 11] limits with
  | .error (.recording (.shortage _ [0] 2)) => true
  | _ => false

#guard match alerts.diagnoseCausesWith 13 [bell 11 (some 7),bell 12] limits with
  | .error (.conflict core) =>
    core == [2] && alerts.causeWitness? 13 uncertain limits core 0 == none
  | _ => false

#guard alerts.causeWitness? 13 uncertain limits [1,4] 1 == none

-- Compare the isolated offsets against both possible signed lags.
#guard (List.range 5).all fun a => (List.range 5).all fun b => (List.range 5).all fun c =>
  let ds := [a,b,c].map fun (i : Nat) => (i : Int) - 2
  let constraints := ds.map offset
  let fits := fun ids : List Nat =>
    [(-1 : Int),1].any fun lag => ids.all fun i => ds[i]? == some lag
  match alerts.diagnoseCausesWith 13 uncertain constraints with
  | .ok xs => fits [0,1,2] && (xs == [(7,0),(8,1)] || xs == [(8,1),(7,0)])
  | .error (.conflict core) =>
    !fits core && core.all fun i =>
      fits (core.erase i) &&
      (alerts.causeWitness? 13 uncertain constraints core i).any fun xs =>
        let lag := if xs == [(7,0),(8,1)] then (1 : Int) else -1
        (core.erase i).all fun j => ds[j]? == some lag
  | _ => false

private def recorded : Timeline Nat (Cue Nat Unit String) :=
  (List.range 6).flatMap fun t => [7,8,9].map fun id => ⟨9+t,id,(),"bell"⟩

private def agree (p : CuePlan Nat Unit String) (trace : Timeline Nat (Cue Nat Unit String))
    (os : List CuePlan.Offset) : Bool :=
  (p.explainWith? 13 (trace.map CuePlan.knownCause) os).isSome ==
    match p.synchronize 13 trace os with
    | .assigned _ => true
    | _ => false

#guard recorded.all fun a => recorded.all fun b =>
  [alerts,{alerts with rules := [alert 7 10,alert 7 10]},
    {alerts with rules := alerts.rules ++ [veto]}].all fun p =>
      [[],[offset 1],[offset (-1)],[{offset 0 with target := 3}]].all (agree p [a,b])

#guard agree alerts [⟨10,7,(),"missing"⟩,⟨11,8,(),"bell"⟩] []
#guard agree {alerts with rules := []} [] []

end GamelibTest.CueCauses
