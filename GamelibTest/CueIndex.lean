import Gamelib.Presentation.CueIndex

namespace GamelibTest.CueIndex
open Gamelib

def click (id : Nat) : CueRule Nat String String :=
  ⟨⟨10,id⟩,"audio",["click"],⟨0,2,by decide⟩,⟨1,1,by decide⟩⟩

def plan : CuePlan Nat String String :=
  ⟨⟨[("click",["audio"])]⟩,[click 8,click 3]⟩

def sounds : Timeline Nat (Cue Nat String String) :=
  [⟨10,3,"audio","click"⟩,⟨10,3,"audio","click"⟩]

#guard plan.indexedIssues 10 sounds (live := true) == [.count 1 2]
#guard plan.indexedIssues 12 sounds == [.count 0 0,.count 1 2]

private def mixed : CuePlan Nat String String :=
  {plan with rules := plan.rules ++
    [{click 3 with variants := []}, {click 8 with channel := "ui"}, click 3]}

private def pool : Timeline Nat (Cue Nat String String) :=
  sounds ++ [⟨9,8,"audio","click"⟩,⟨12,8,"audio","click"⟩,⟨13,8,"audio","click"⟩,
    ⟨10,4,"audio","click"⟩,⟨11,3,"ui","click"⟩,⟨11,3,"audio","unknown"⟩]

#guard (List.range 9).all fun i =>
  (List.range 9).all fun j =>
    (List.range 6).all fun t =>
      let trace := pool.take i ++ pool.drop j
      mixed.indexedIssues (9+t) trace == mixed.issues (9+t) trace &&
      mixed.indexedIssues (9+t) trace true == mixed.liveIssues (9+t) trace

-- The first rule is missing. The first event refers to an unknown ID.
#guard let ids := List.range 20000
  let large := {plan with rules := ids.map click}
  let trace := ids.reverse.map fun i => Timed.mk 12 (Cue.mk (i+1) "audio" "click")
  large.indexedIssues 12 trace == [.count 0 0,.unexpected 0]

private def duplicate : Catalog String String :=
  ⟨[("click",["ui"]),("bell",["audio","fx"]),("click",["audio"])]⟩

#guard let idx := duplicate.prepare
  idx.issue "click" "audio" == some .ambiguous &&
  idx.issue "click" "fx" == some .ambiguous &&
  idx.issue "bell" "fx" == none &&
  idx.issue "bell" "ui" == some .wrongChannel &&
  idx.issue "unknown" "ui" == some .missing

#guard let broken := {mixed with catalog := duplicate}
  let idx := broken.prepare
  (List.range 9).all fun i =>
    (List.range 6).all fun t =>
      let trace := pool.take i
      idx.issues (9+t) trace == broken.issues (9+t) trace &&
      idx.issues (9+t) trace true == broken.liveIssues (9+t) trace

private def many (ids : List Nat) : CuePlan Nat Unit Nat where
  catalog := ⟨ids.map fun i => (i,[()])⟩
  rules := ids.map fun i => ⟨⟨10,i⟩,(),[i],⟨0,0,by decide⟩,⟨1,1,by decide⟩⟩

#guard let ids := List.range 20000
  let idx := (many ids).prepare
  let trace := ids.reverse.map fun i => Timed.mk 10 (Cue.mk i () i)
  (idx.issues 10 trace).isEmpty && idx.issues 10 trace.tail true == [.count 19999 0]

end GamelibTest.CueIndex
