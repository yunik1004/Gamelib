import Gamelib.Presentation.CueCompletion

namespace GamelibTest.CueCompletion
open Gamelib

private abbrev Rule := CueRule Unit Unit Nat
private abbrev Trace := Timeline Nat (Cue Unit Unit Nat)

private def rule (ids : List Nat) (first duration : Nat) (low := 1) (extra := 0) : Rule :=
  ⟨⟨first,()⟩,(),ids,⟨0,duration,Nat.zero_le _⟩,⟨low,low+extra,by omega⟩⟩

private def cue (tick id : Nat) : Timed Nat (Cue Unit Unit Nat) := ⟨tick,(),(),id⟩

private def plan (rs : List Rule) : CuePlan Unit Unit Nat :=
  ⟨⟨[(1,[()]),(2,[()])]⟩,rs⟩

private def a := rule [1] 0 2
private def b := rule [2] 0 2
private def cap := rule [1,2] 0 2 0 1
#guard (plan [a,cap]).synthesize?.isSome
#guard (plan [b,cap]).synthesize?.isSome
#guard (plan [a,b]).synthesize?.isSome
#guard (plan [a,b,cap]).synthesize? == none
#guard (plan []).synthesize? == some []
#guard (plan [rule [] 0 0]).synthesize? == none
#guard (plan [rule [] 0 0 0]).synthesize? == some []
#guard (plan [rule [3] 0 0 0]).synthesize? == none
#guard (plan [rule [1,1] 0 0 2]).synthesize? == some [cue 0 1,cue 0 1]
#guard (plan [rule [1] 2 0,rule [2] 0 0]).synthesize? == some [cue 0 2,cue 2 1]

-- The first variant fails, and the second must avoid a prohibition.
private def far := 10^50
private def wide := plan [rule [1,2] 0 far,rule [1] 0 far 0,rule [2] 0 (far-1) 0]
#guard wide.synthesize? == some [cue far 2]
#guard wide.completion? far far [] == some [cue far 2]
#guard wide.completion? (far+1) far [] == none
#guard wide.completion? (far+1) far [cue far 2] == some []
#guard wide.completion? 0 (far-1) [] == none

-- Each rule fits the budget on its own. Their outputs cannot overlap.
private def separate := plan [rule [1] 0 0 far,rule [2] 0 0 far]
#guard separate.completionLowerBound 0 [] == 2 * far
#guard !separate.canCompleteWithin 0 0 far []
#guard separate.completionWithin? 0 0 far [] == none
#guard separate.latestCompletionWithin 0 0 far [] == .impossible

-- A single response can satisfy two overlapping count windows.
private def overlap := plan [a,rule [1] 1 2,cap]
#guard overlap.completionBoundaries 2 == [2,0,3,1,4,0,3]
#guard overlap.unmetCount [] == 2
#guard overlap.completionWithin? 2 3 0 [] == none
#guard overlap.completionWithin? 2 3 1 [] == some [cue 2 1]
#guard overlap.completionWithin? 2 3 far [cue 0 1] == some [cue 3 1]
#guard overlap.completionWithin? 2 3 far [cue 0 2] == none
#guard overlap.completionWithin? 4 3 0 [cue 1 1] == some []
#guard (plan [rule [1] 0 0 far]).completionWithin? 0 0 1 [] == none
#guard overlap.synthesize? == some [cue 1 1]
#guard overlap.completion? 2 3 [] == some [cue 2 1]
#guard overlap.completion? 2 3 [cue 1 1] == some []
#guard overlap.completion? 2 3 [cue 0 1] == some [cue 3 1]
#guard overlap.completion? 2 3 [cue 0 2] == none
#guard overlap.completion? 2 3 [cue 4 1] == none

-- Distinct causes and channels cannot share one output at the same tick.
private def feedback (id : Nat) (channel : Bool) : CueRule Nat Bool Nat :=
  ⟨⟨1,id⟩,channel,[1],⟨1,2,by decide⟩,⟨1,1,by decide⟩⟩
private def mix : CuePlan Nat Bool Nat :=
  ⟨⟨[(1,[false,true])]⟩,[feedback 1 true,feedback 1 false,feedback 2 true]⟩
#guard (mix.synthesize?.map List.length) == some 3
#guard (mix.completion? 3 3 [⟨2,1,true,1⟩]).map List.length == some 2
#guard mix.completion? 4 4 [⟨2,1,true,1⟩] == none
#guard ({ mix with catalog := ⟨[(1,[true])]⟩ }).synthesize? == none
#guard ({ mix with catalog := ⟨[(1,[true,false]),(1,[true])]⟩ }).synthesize? == none
#guard (plan [rule [] 0 0 far]).synthesize? == none

private def pool := [a,b,cap,rule [1] 1 1,rule [2] 0 1 0,rule [1,2] 2 0,rule [1] 2 0 0]

-- All maxima are at most one. A valid recording contains no duplicate cue.
private def traces : List Trace :=
  ([0,1,2].flatMap fun t => [cue t 1,cue t 2]).foldr
    (fun x xs => xs ++ xs.map (x :: ·)) [[]]

#guard traces.length == 64
#guard pool.all fun x => pool.all fun y => pool.all fun z =>
  let p := plan [x,y,z]
  match p.synthesize? with
  | none => !(traces.any (p.accepts 2))
  | some xs => p.accepts 2 xs && traces.all fun ys => !(p.accepts 2 ys) || xs.length ≤ ys.length

#guard overlap.latestCompletion 0 3 [] == .latest 2 [cue 2 1]
#guard overlap.latestCompletion 1 3 [cue 0 1] == .latest 3 [cue 3 1]
#guard overlap.latestCompletion 4 3 [cue 1 1] == .complete
#guard overlap.latestCompletion 4 3 [] == .impossible
#guard overlap.latestCompletion 0 3 [cue 0 2] == .impossible
#guard wide.latestCompletion 0 far [] == .latest far [cue far 2]
#guard (plan [rule [1] 0 far,rule [1] 8 (far-8) 0]).latestCompletion 0 far [] ==
  .latest 7 [cue 7 1]

-- The prohibition opens five ticks after its trigger, even with a much later horizon.
set_option exponentiation.threshold 500 in
private def delayedBan := plan [rule [1] 0 (10^500),
  { rule [1] 3 0 0 with delay := ⟨5,10^500-3,by decide⟩ }]
#guard delayedBan.latestCompletion 7 (10^500) [] == .latest 7 [cue 7 1]
#guard delayedBan.latestCompletion 8 (10^500) [] == .impossible
#guard delayedBan.latestCompletion 0 (10^500-1) [] == .impossible

-- Waiting can cost an additional output when the shared variant expires.
private def tradeoff : CuePlan Unit Unit Nat :=
  ⟨⟨[(1,[()]),(2,[()]),(3,[()])]⟩,[rule [1,2] 0 3,rule [1,3] 0 3,rule [1] 1 2 0]⟩
#guard tradeoff.synthesize? == some [cue 0 1]
#guard match tradeoff.latestCompletion 0 3 [] with
  | .latest 3 xs => xs.length == 2 && tradeoff.accepts 3 xs
  | _ => false

#guard pool.all fun x => pool.all fun y => pool.all fun z =>
  let p := plan [x,y,z]
  let valid := traces.filter (p.accepts 2)
  match p.latestCompletion 0 2 [] with
  | .complete => p.accepts 2 []
  | .impossible => valid.isEmpty
  | .latest t xs => p.accepts 2 xs && (xs.head?.map (·.atTime)) == some t &&
      valid.all fun ys => ys.any (·.atTime < t) ||
        (ys.any (·.atTime == t) && xs.length ≤ ys.length)

#guard tradeoff.latestCompletionWithin 0 3 0 [] == .impossible
#guard tradeoff.latestCompletionWithin 0 3 1 [] == .latest 0 [cue 0 1]
#guard tradeoff.latestCompletionWithin 1 3 1 [] == .impossible
#guard tradeoff.latestCompletionWithin 1 3 2 [] == tradeoff.latestCompletion 1 3 []
#guard tradeoff.completionCurve 0 3 [] ==
  [(0,.impossible),(1,.latest 0 [cue 0 1]),(2,tradeoff.latestCompletion 0 3 [])]
#guard tradeoff.completionCurve 0 3 [cue 0 1] == [(0,.complete)]
#guard overlap.completionCurve 0 3 [] == [(0,.impossible),(1,.latest 2 [cue 2 1])]
#guard overlap.completionCurve 1 3 [cue 0 1] == [(0,.impossible),(1,.latest 3 [cue 3 1])]
#guard (plan [a,b,cap]).completionCurve 0 2 [] == [(0,.impossible)]
#guard (plan [rule [3] 0 0 far]).completionCurve 0 0 [] == [(0,.impossible)]
#guard wide.latestCompletionWithin 0 far far [] == .latest far [cue far 2]

-- Compare every budget change against direct enumeration of accepted recordings.
private def checkCurve (p : CuePlan Unit Unit Nat) : Bool :=
  let valid := traces.filter (p.accepts 2)
  let curve := p.completionCurve 0 2 []
  (List.range 4).all fun n =>
    let choices := valid.filter (·.length ≤ n)
    let answer := p.latestCompletionWithin 0 2 n []
    (p.canCompleteWithin 0 2 n [] == !choices.isEmpty) &&
    (n < p.unmetCount [] ||
      (p.canCompleteWithin 0 2 n [] == p.canComplete 0 2 [] &&
       p.completionWithin? 0 2 n [] == p.completion? 0 2 [] &&
       answer == p.latestCompletion 0 2 [])) &&
    (match p.completionWithin? 0 2 n [] with
     | none => choices.isEmpty
     | some xs => p.accepts 2 xs && xs.length ≤ n && choices.all (xs.length ≤ ·.length)) &&
    (curve.contains (n,answer) == (n == 0 || answer != p.latestCompletionWithin 0 2 (n-1) [])) &&
    match answer with
    | .complete => p.accepts 2 []
    | .impossible => choices.isEmpty
    | .latest t xs => p.accepts 2 xs && xs.length ≤ n && (xs.head?.map (·.atTime)) == some t &&
        choices.all fun ys => ys.any (·.atTime < t) ||
          (ys.any (·.atTime == t) && xs.length ≤ ys.length)

#guard pool.all fun x => pool.all fun y => pool.all fun z => checkCurve (plan [x,y,z])

-- Compare the overlap test with all timestamps, assets and channels in this sample.
private def shareRules :=
  [feedback 1 true,feedback 1 false,feedback 2 true,
   { feedback 1 true with trigger := ⟨3,1⟩, delay := ⟨0,0,by decide⟩ },
   { feedback 1 true with variants := [2] }, { feedback 1 true with variants := [] }]
#guard shareRules.all fun r => shareRules.all fun s => (List.range 5).all fun start =>
  r.sharesAfter s start == ((List.range 4).any fun t => start ≤ t &&
    [1,2].any fun id => [true,false].any fun ch => [1,2].any fun v =>
      r.accepts ⟨t,id,ch,v⟩ && s.accepts ⟨t,id,ch,v⟩)

#guard mix.completionLowerBound 0 [] == 3
#guard mix.completionLowerBound 3 [⟨2,1,true,1⟩] == 2
#guard (plan [a,rule [1] 2 1]).completionLowerBound 2 [] == 1
#guard (plan [a,rule [1] 2 1]).completionLowerBound 3 [] == 2
#guard (plan [a,rule [1] 3 1,b]).completionLowerBound 0 [] == 3
#guard (plan [rule [1] 0 2 3,rule [2] 0 2 2]).completionLowerBound 0 [cue 0 1] == 4

-- The lower bound can be strict when the last rule overlaps two disjoint requirements.
private def broad := plan [a,b,rule [1,2] 0 2 1 1]
#guard broad.completionLowerBound 0 [] == 1
#guard broad.synthesize?.map List.length == some 2

private def independent : CuePlan Nat Unit Nat :=
  ⟨⟨[(1,[()]),(2,[()])]⟩,(List.range 32).map fun i =>
    ⟨⟨0,i⟩,(),[1,2],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩⟩
#guard independent.completionLowerBound 0 [] == 32
#guard independent.synthesize?.map List.length == some 32

-- Either asset counts identically for each rule. A contradictory final cap
-- must not force the solver through all 2^32 earlier choices.
private def blocked := { independent with rules := independent.rules ++
  [(⟨⟨0,31⟩,(),[1,2],⟨0,5,by decide⟩,⟨0,0,by decide⟩⟩ : CueRule Nat Unit Nat)] }
#guard !blocked.canComplete 0 5 []
#guard blocked.synthesize? == none

end GamelibTest.CueCompletion
