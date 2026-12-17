import Gamelib.Core.TicketSource.Wide

namespace GamelibTest.TicketSourceWide
open Gamelib

#guard [1,8,9,64,65,512,513].map (TicketSource.widthFor 8) == [1,1,2,2,3,3,4]
#guard TicketSource.widthFor 2 (2^256+1) == 257
#guard TicketSource.widthFor 10 (10^80) == 80

private def stream : TicketSource Nat 4 where
  next n := (([3,3,1,2,0] : List (Fin 4))[n]?.getD 0,n+1)

private def large : Distribution String := ⟨[("key",1),("coin",5)],by decide⟩
private def small : Distribution String := ⟨[("map",1),("coin",1)],by decide⟩

#guard (stream.pack 0).next 42 == (0,42)
#guard (stream.pack 2).next 2 == (6,4)
#guard (stream.pack 3).next 0 == (61,3)
#guard stream.run 2 0 [large] == ⟨[],0,.tooLarge 6⟩
#guard stream.runWide 2 0 [large,small] ==
  ⟨[⟨"key",0,4⟩,⟨"map",0,1⟩],5,.complete⟩
#guard stream.runWide 1 0 [large] == ⟨[],2,.exhausted 2⟩
#guard stream.runWide 0 0 [large] == ⟨[],0,.exhausted 0⟩
#guard stream.sampleWide 6 2 1 == ⟨some 0,4,2⟩
#guard (stream.runWide 2 0 [large,small]).consumed == 5
#guard stream.runWide 1 2 [small,small] == stream.run 1 2 [small,small]

private def constant : TicketSource Nat 1 := ⟨fun n => (0,n+1)⟩
#guard constant.runWide 2 0 [small] == ⟨[],0,.tooLarge 2⟩
#guard constant.sampleWide 1 0 1 == ⟨some 0,1,1⟩

-- Feed the base-four digits of each integer from high to low.
private def digits (word : Nat) : TicketSource Nat 4 where
  next n := (⟨word / 4^(n-1) % 4,by omega⟩,n-1)

private def check (bound : Nat) : Bool :=
  let width := if bound ≤ 4 then 1 else if bound ≤ 16 then 2 else 3
  let capacity := 4^width
  let cutoff := capacity - capacity % bound
  (List.range capacity).all fun word =>
    let sample := (digits word).sampleWide bound width 1
    sample.state == 0 && sample.used == width &&
      sample.ticket.map Fin.val == (if word < cutoff then some (word % bound) else none)

#guard (List.range 64).all fun n => check (n+1)

-- Two rejections on the first draw, then one rejection on the next.
private def slow : TicketSource Nat 4 where
  next n := (([3,3,3,3,1,2,3,0] : List (Fin 4))[n]?.getD 0,n+1)

private def mid : Distribution String := ⟨[("coin",3)],by decide⟩
private def tables := [large,mid]
private def saved := slow.runWide 1 0 tables
private def again := slow.resumeWide 1 tables saved
private def done := slow.resumeWide 1 tables again

#guard saved == ⟨[],2,.exhausted 2⟩
#guard again == ⟨[],4,.exhausted 4⟩
#guard done == ⟨[⟨"key",0,6⟩,⟨"coin",0,2⟩],8,.complete⟩
#guard done == slow.runWide 3 0 tables
#guard slow.resumeWide 0 tables saved == saved
#guard slow.resumeWide 3 tables done == done
#guard constant.resumeWide 1 tables (constant.runWide 0 0 tables) == ⟨[],0,.tooLarge 6⟩

-- Catch a retry that grants only the increment to a later draw.
private def later : TicketSource Nat 4 where
  next n := (([0,3,0,3,0] : List (Fin 4))[n]?.getD 0,n+1)
private def three := [mid,mid,mid]
#guard later.resumeWide 1 three (later.runWide 1 0 three) ==
  ⟨[⟨"coin",0,1⟩,⟨"coin",0,2⟩,⟨"coin",0,2⟩],5,.complete⟩

private def words : TicketSource Nat 4 where
  next n := (⟨n%4,by omega⟩,n/4)

#guard (List.range 256).all fun seed => (List.range 3).all fun fuel =>
  let ds := [mid,large,mid]
  let savedTrace := words.runWide fuel seed ds
  (List.range 3).all fun extra =>
    words.resumeWide extra ds savedTrace == words.runWide (fuel+extra) seed ds

#guard (slow.checkedResumeWide 1 2 0 tables saved).toOption == some done
#guard (slow.checkedResumeWide 1 1 0 tables saved).toOption == some again
#guard (slow.checkedResumeWide 1 1 0 tables {saved with state := 9}).toOption == none
#guard saved.issue {saved with state := 9} == some (.state 2 9)
#guard saved.issue {saved with status := .complete} == some (.status (.exhausted 2) .complete)
#guard saved.issue again == some (.status (.exhausted 2) (.exhausted 4))

private def firstOnly := {done with rows := done.rows.take 1}
#guard done.issue firstOnly == some (.row 1 (some ⟨"coin",0,2⟩) none)
#guard firstOnly.issue done == some (.row 1 none (some ⟨"coin",0,2⟩))
#guard done.issue {done with rows := [⟨"key",1,6⟩],state := 0} ==
  some (.row 0 (some ⟨"key",0,6⟩) (some ⟨"key",1,6⟩))

-- Cross-check supplied traces against exact equality with the reference run.
#guard (List.range 16).all fun seed => (List.range 3).all fun fuel =>
  let expected := words.runWide fuel seed tables
  let longer := words.runWide (fuel+2) seed tables
  (List.range 16).all fun other =>
    let candidate := words.runWide fuel other tables
    (words.checkedResumeWide fuel 2 seed tables candidate).toOption ==
      (if expected == candidate then some longer else none)

private def sevens : TicketSource Nat 8 := ⟨fun n => (7,n+1)⟩

-- Two sevens make ticket 63 in base eight. The table of weight nine rejects that block.
private def longRun (n : Nat) : Bool :=
  let tables : List (Distribution Nat) := (List.range n).map fun i => ⟨[(i,64)],by simp⟩
  let rows := (List.range n).map fun i => TicketSource.Row.mk i 63 2
  let complete := sevens.runWide 1 0 tables
  let failed := sevens.runWide 1 0 (tables ++ [⟨[(n,9)],by simp⟩,⟨[(n+1,1)],by simp⟩])
  complete == ⟨rows,2*n,.complete⟩ && failed == ⟨rows,2*n+2,.exhausted 2⟩ &&
    complete.consumed == 2*n && failed.consumed == 2*n+2

#guard longRun 100000

-- Resuming after an exhausted draw recovers the budget from the original table.
private def retrySparse (n : Nat) : Bool :=
  let table : Distribution String := ⟨List.replicate n ("skip",0) ++ [("key",6)], by simp⟩
  let tables := [table, small]
  let saved := stream.runWide 1 0 tables
  let expected : TicketSource.Trace Nat String := ⟨[⟨"key",0,4⟩,⟨"map",0,1⟩],5,.complete⟩
  saved == ⟨[],2,.exhausted 2⟩ && stream.resumeWide 1 tables saved == expected &&
    (stream.checkedResumeWide 1 1 0 tables saved).toOption == some expected

#guard retrySparse 100000

end GamelibTest.TicketSourceWide
