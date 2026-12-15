import Gamelib.Simulation.Outbox

open Gamelib
namespace OutboxTests

abbrev Key := Bool × Nat
abbrev Queue := Outbox Key Nat
abbrev Reply := ReceiptBook.Event Key Nat

def submit : Key := (true,7)
def fetch : Key := (false,7)
def first : Queue := ({} : Queue).enqueue (submit,100)
def busy : Queue := {first with running := true}
def queued := busy.enqueue (fetch,0)
def waiting : Queue := {jobs := [(fetch,0)],ticket := 1}

#guard ({} : Queue).start = none
#guard first.start = some (busy,0,submit,100)
#guard queued.start = none
#guard queued.enqueue (submit,200) = queued
#guard queued.enqueue (fetch,20) = queued
#guard queued.finish 0 fetch = none
#guard queued.finish 1 submit = none
#guard queued.finish 0 submit = some waiting
#guard waiting.finish 1 fetch = none
#guard waiting.start = some ({waiting with running := true},1,fetch,0)

def saved := some (submit,100)
def other := some ((true,8),200)
def book : ReceiptBook Key Nat := {}
def check (_ : Key) (score : Nat) := if score > 0 then some score else none
def posted := book.submit check (submit,100)
def retry := posted.1.submit check (submit,200)
def again : Queue := {busy with ticket := 1}
def doneQueue : Queue := {ticket := 2}

#guard posted.2 = .accepted submit 100
#guard retry.2 = .replayed submit 100
#guard queued.resolve saved 0 (.rejected submit : Reply) = (waiting,saved)
#guard queued.resolve other 0 posted.2 = (waiting,other)
#guard queued.resolve saved 0 (.accepted fetch 10) = (queued,saved)
#guard busy.finish 0 submit = some ({ticket := 1} : Queue)
#guard again.resolve saved 0 posted.2 = (again,saved)
#guard again.resolve saved 1 retry.2 = (doneQueue,none)
#guard doneQueue.resolve other 1 retry.2 = (doneQueue,other)

#guard queued.recover.jobs = queued.jobs
#guard queued.recover.ticket = 1
#guard queued.recover.recover = queued.recover
#guard queued.recover.start = some ({queued with ticket := 1},1,submit,100)
#guard ({queued with ticket := 1}).resolve saved 0 posted.2 = ({queued with ticket := 1},saved)

-- The reference worker removes a job at dispatch and increments its counter immediately.
structure Worker where
  waiting : List (Key × Nat) := []
  active : Option (Nat × Key × Nat) := none
  issued : List (Nat × Key × Nat) := []

def Worker.pending (w : Worker) :=
  w.active.toList.map Prod.snd ++ w.waiting

abbrev Input := Outbox.Action Key Nat

def Worker.apply (w : Worker) : Input → Worker
  | .enqueue job =>
    if w.pending.any (fun x => x.1 == job.1) then w
    else {w with waiting := w.waiting ++ [job]}
  | .start =>
    match w.active, w.waiting with
    | none, job :: rest =>
      let x := (w.issued.length,job)
      ⟨rest,some x,w.issued ++ [x]⟩
    | _, _ => w
  | .finish t k =>
    match w.active with
    | some (n,key,_) => if t == n && k == key then {w with active := none} else w
    | none => w
  | .recover => {w with active := none, waiting := w.pending}

def agrees (xs : List Input) : Bool :=
  let w := xs.foldl Worker.apply {}
  match ({} : Queue).system.replay xs with
  | none => false
  | some out =>
    out.signals == w.issued && out.state.jobs == w.pending &&
    out.state.running == w.active.isSome && out.state.nextTicket == w.issued.length

def inputs : List Input :=
  [.enqueue (submit,100),.enqueue (submit,200),.enqueue (fetch,0),.start,
   .finish 0 submit,.finish 0 fetch,.finish 1 submit,.recover]

def checkAll (xs : List Input) : Nat → Bool
  | 0 => agrees xs
  | n + 1 => inputs.all fun a => checkAll (a :: xs) n

#guard checkAll [] 6
#guard agrees [.enqueue (submit,100),.start,.enqueue (fetch,0),.recover,.recover,
  .start,.finish 0 submit,.finish 1 submit,.start,.finish 1 fetch,.finish 2 fetch]

end OutboxTests
