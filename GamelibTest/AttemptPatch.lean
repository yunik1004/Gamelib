import Gamelib.Verification.AttemptPatch

namespace GamelibTest.AttemptPatch
open Gamelib

private def base : AttemptPolicy Nat where
  goal := (· == 4)
  choose s _ _ := match s with
    | 0 => some ⟨1,⟨[(1,2),(9,0),(2,1)],by decide⟩⟩
    | 1 => some ⟨0,.certain 3⟩
    | 2 => some ⟨2,⟨[(3,1),(4,1)],by decide⟩⟩
    | 3 => some ⟨1,.certain 4⟩
    | _ => none

private def patch : AttemptPolicy Nat :=
  {base with choose := fun s b n =>
    if s == 2 then some ⟨3,.certain 4⟩
    else if s == 3 || s == 9 then none
    else base.choose s b n}

-- The later branch in table order exposes a change one draw earlier.
#guard base.firstChange patch 4 3 0 ==
  some ⟨[2],⟨2,1,1⟩,.cost 2 3⟩
#guard base.firstChange patch 3 3 0 ==
  some ⟨[2],⟨2,1,1⟩,.stop none (some (.insufficient 3))⟩
#guard base.firstChange patch 1 3 0 ==
  some ⟨[2],⟨2,1,1⟩,.stop (some (.insufficient 2)) (some (.insufficient 3))⟩
#guard base.firstChange patch 4 1 0 == none
#guard base.firstChange patch 0 3 0 == none
#guard base.followTickets 4 3 0 [1,0,0] == some ⟨4,2,3⟩
#guard base.followTickets 4 3 0 [1,0,0,0] == none

-- Ticket 1 resets the counter. Reversing the log would leave it at zero.
private def counter : AttemptPolicy Nat where
  goal _ := false
  choose s _ _ := some ⟨2,⟨[(s+1,1),(0,1)],by simp⟩⟩

private def checkLongLog (n : Nat) : Bool :=
  let draws := List.replicate n 0
  let budget := 2 * (n+1)
  let follow := counter.followTickets budget (n+1) 7
  follow (1 :: draws) == some ⟨n,budget,n+1⟩ &&
    follow (2 :: draws) == none && follow (draws ++ [2]) == none

#guard checkLongLog 99999

private def reordered : AttemptPolicy Nat :=
  {base with choose := fun s b n =>
    if s == 2 then some ⟨2,⟨[(4,1),(3,1)],by decide⟩⟩ else base.choose s b n}

#guard base.firstChange reordered 3 2 0 ==
  some ⟨[2],⟨2,1,1⟩,.ticket 0 (some 3) (some 4)⟩

private def huge (n : Nat) : AttemptPolicy Nat where
  goal := fun _ => false
  choose _ _ _ := some ⟨0,⟨[(0,n),(1,1)],by simp⟩⟩

#guard (huge (10^80)).firstChange (huge (10^80+1)) 0 5 0 ==
  some ⟨[],⟨0,0,0⟩,.ticket (10^80) (some 1) (some 0)⟩
#guard (huge 1).firstChange (huge 1) 0 200 0 == none

private def splitRows : AttemptPolicy Nat :=
  {base with choose := fun s b n =>
    if s == 0 then some ⟨1,⟨[(1,1),(1,1),(2,1)],by decide⟩⟩
    else if s == 9 then some ⟨0,.certain 4⟩
    else base.choose s b n}
#guard base.firstChange splitRows 10 5 0 == none

#guard base.exposureChance patch 4 1 0 == 0
#guard base.exposureChance patch 4 2 0 == 1/3
#guard base.exposureChance patch 4 3 0 == 1
#guard (base.exposure patch 4 3 0).rates ==
  [(some (⟨3,1,2⟩,.stop none (some .exhausted)),2/3),
   (some (⟨2,1,1⟩,.cost 2 3),1/3)]
#guard base.exposureChance reordered 3 2 0 == 1/3
#guard (base.exposure splitRows 10 5 0).rates == [(none,1)]
#guard (huge (10^80)).exposureChance (huge (10^80+1)) 0 5 0 == 1

-- Average over individual tickets at each node, including repeated outcomes.
private def byTicket (x y : AttemptPolicy Nat) (budget limit : Nat)
    (r : AttemptPlan.Record Nat) : Nat → Rat
  | 0 => if (x.changeAt y budget limit r).isSome then 1 else 0
  | n+1 =>
    if (x.changeAt y budget limit r).isSome then 1 else
    match x.offer budget limit r with
    | .error _ => 0
    | .ok step =>
      let count := (step.table.entries.map Prod.snd).sum
      let scores := (List.range count).map fun t =>
        match step.table.draw? t with
        | none => 0
        | some s => byTicket x y budget limit ⟨s,r.spent+step.cost,r.attempts+1⟩ n
      scores.sum / count

-- All offers in these policies have at most three tickets. Enumerate all
-- paths through the limit and compare the earliest changed offer depth.
private def paths : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (paths n).flatMap fun p => [0,1,2].map fun t => p ++ [t]

private def check (x y : AttemptPolicy Nat) (budget limit : Nat) :=
  let earliest := (List.range (limit+1)).find? fun n =>
    (paths n).any fun p =>
      (x.followTickets budget limit 0 p).any fun r => (x.changeAt y budget limit r).isSome
  x.exposureChance y budget limit 0 == byTicket x y budget limit {state := 0} limit &&
  match x.firstChange y budget limit 0 with
  | none => earliest.isNone
  | some w => earliest == some w.tickets.length &&
    x.followTickets budget limit 0 w.tickets == some w.atRecord &&
    y.followTickets budget limit 0 w.tickets == some w.atRecord &&
    x.changeAt y budget limit w.atRecord == some w.change

private def versions := [base,patch,reordered,splitRows,{base with goal := (· == 3)}]
#guard versions.all fun x => versions.all fun y =>
  (List.range 6).all fun b => (List.range 5).all (check x y b)

-- Each opening draw needs two bits. The first two bits of seed 7 are
-- rejected, so the pending draw resumes from seed 1.
private def bits : TicketSource Nat 2 where
  next n := (⟨n%2,by omega⟩,n/2)

private def saved := base.replay bits 1 10 5 7 0
#guard saved.trace.status == .exhausted 2
#guard saved.trace.state == 1
#guard splitRows.resume bits 1 10 5 saved == base.replay bits 2 10 5 7 0
#guard (splitRows.checkedResume bits 1 1 10 5 7 0 saved).toOption ==
  some (base.replay bits 2 10 5 7 0)
#guard match splitRows.checkedResume bits 1 1 10 5 7 0
    {saved with trace := {saved.trace with state := 0}} with
  | .error (.trace (.state 1 0)) => true
  | _ => false

private def checkSeed (seed fuel : Nat) : Bool :=
  let prior := base.replay bits fuel 10 5 seed 0
  let more := base.replay bits (fuel+1) 10 5 seed 0
  splitRows.replay bits fuel 10 5 seed 0 == prior &&
    splitRows.resume bits 1 10 5 prior == more &&
    (splitRows.checkedResume bits fuel 1 10 5 seed 0 prior).toOption == some more

#guard (List.range 256).all fun seed => (List.range 4).all (checkSeed seed)

-- A one-value generator cannot supply three tickets, even across words.
private def tiny : TicketSource Nat 1 := ⟨fun n => (0,n+1)⟩
#guard (base.replay tiny 5 10 5 1 0).trace.status == .tooLarge 3
#guard base.replay tiny 5 10 5 1 0 == splitRows.replay tiny 5 10 5 1 0

-- Reordering changes the second draw for a seed that reaches the retry.
#guard base.replay bits 2 3 2 1 0 != reordered.replay bits 2 3 2 1 0
#guard base.replay bits 2 3 2 0 0 == reordered.replay bits 2 3 2 0 0

end GamelibTest.AttemptPatch
