import Gamelib.Simulation.Workflow

namespace GamelibTest.Workflow
open Gamelib

def advance : Effect Nat Nat := fun s => some ⟨s+1,[s,s+1]⟩

def observe (ops : List (Effect Nat Nat)) :=
  (Effect.batch ops 0).map fun c => (c.state,c.signals)

#guard observe [] == some (0,[])
#guard observe [advance,Effect.emit 7,advance] == some (2,[0,1,7,1,2])
#guard observe [advance,Effect.require (· == 0),Effect.emit 7] == none
#guard observe [advance,Effect.require (· == 1)] == some (1,[0,1])

def longBatch (allow : Bool) :=
  let ops := List.replicate 100000 advance ++ [Effect.require (fun _ => allow)]
  (Effect.batch ops 0).map fun c => (c.state,c.signals.length,c.signals.head?,c.signals.getLast?)

#guard longBatch true == some (100000,200000,some 0,some 100000)
#guard longBatch false == none

private def localStep := Effect.focus (Prod.fst (β := Bool))
  (fun p n => (n,p.2)) (fun n => n+10) advance

#guard (localStep (3,true)).map (fun c => (c.state,c.signals)) ==
  some ((4,true),[13,14])

example (ops : List (Effect Nat Nat)) :
    Effect.focus (Prod.fst (β := Bool)) (fun p n => (n,p.2)) id (Effect.batch ops) =
      Effect.batch (ops.map (Effect.focus Prod.fst (fun p n => (n,p.2)) id)) :=
  Effect.focus_batch (Prod.fst (β := Bool)) (fun p n => (n,p.2)) id
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) ops

#guard (Effect.batch [localStep,.require (fun p => p.2)] (3,false)).isNone
#guard (Effect.focus (Prod.fst (β := Bool)) (fun p n => (n,p.2)) id
  (Effect.batch [advance,.require (· == 3)]) (3,true)).isNone

-- A setter that increments a counter violates the overwrite law.
private def counted : Effect Nat Nat → Effect (Nat × Nat) Nat :=
  Effect.focus (Prod.fst (β := Nat)) (fun p n => (n,p.2+1)) id
#guard ((counted (Effect.batch [advance,advance])) (0,0)).map (·.state) == some (2,1)
#guard (Effect.batch [counted advance,counted advance] (0,0)).map (·.state) == some (2,2)

end GamelibTest.Workflow
