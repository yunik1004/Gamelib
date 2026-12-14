import Aquarium.Story
import Aquarium.Interface
namespace Aquarium.Runtime

inductive Species where | eel | jelly | crab | shark
  deriving DecidableEq

def speed : Species → Rat
  | .eel => 26/10 | .jelly => 24/10 | .crab => 22/10 | .shark => 32/10

def move (remaining : Rat) (v : Rat) := min (max 0 remaining) (v / 60)
def harinSpeed (run : Bool) : Rat := if run then 7/2 else 2

def awake (kind : Species) (prior sameRoomRunning reset : Bool) :=
  !reset && (prior || (sameRoomRunning && (kind == .eel || kind == .crab)))

def jellyLight (lit : List (String × Nat)) :=
  (lit.mergeSort fun (i,t) (j,u) => t > u || (t == u && i ≤ j)).head?.map Prod.fst

structure Body where
  hp : Fin 6 := 5
  immune : Nat := 0
  hurt : Nat := 0
  cooldown : List (String × Nat) := []
  deriving DecidableEq, Repr

structure Frame where
  contacts : List String := []
  puddle : Bool := false
  chaseExit : Bool := false
  safeEntry : Bool := false

/-- Input contacts are Harin overlaps after removing glass-separated pairs. -/
def tick (b : Body) (f : Frame) : Body :=
  let cd := b.cooldown.filterMap fun (id,n) => if n > 1 then some (id,n-1) else none
  let contact := ((f.contacts.filter fun id => (cd.lookup id).isNone).mergeSort).head?
  let after := {b with immune := b.immune-1, hurt := b.hurt-1, cooldown := cd}
  if f.safeEntry then {}
  else if f.chaseExit || b.hp == 0 || after.immune > 0 || (!f.puddle && contact.isNone) then after
  else if b.hp == 1 then {after with hp := 0, immune := 0, hurt := 0}
  else { hp := ⟨b.hp.val-1, by omega⟩, immune := 72, hurt := 24,
         cooldown := (contact.map (·,72)).toList ++ cd }

theorem exit_priority (b : Body) (f : Frame) (h : f.chaseExit = true)
    (away : f.safeEntry = false) : (tick b f).hp = b.hp := by simp [tick,h,away]

theorem hp_bound (b : Body) (f : Frame) : (tick b f).hp.val ≤ 5 :=
  Nat.le_of_lt_succ (tick b f).hp.isLt

def pendingBlock (c : Choice) (b : Bond) (completed : Bool) : Option String :=
  if !completed then none else
  match c with
  | .jelly => if b.jelly == some true then some "block_jelly_side" else none
  | .deep => if b.deep == some true then some "block_crab_side" else none
  | .quarantine => if b.quarantine == some true then some "block_shark_service" else none

structure Snapshot where
  story : State := {}
  body : Body := {}
  board : Puzzle.Board := Puzzle.initial
  clues : List String := []
  trail : List (Nat × Nat) := []
  deriving DecidableEq

def discover (s : Snapshot) (ids : List String) :=
  {s with clues := (s.clues ++ (ids.filter Data.clues.contains).mergeSort).eraseDups}

def asLog (s : Snapshot) := {s with body := {}, trail := s.trail.take 1}

structure Slots where
  log : Option Snapshot := none
  runtime : Option Snapshot := none
  corrupt : Bool := false
  shadow : Bool := false
  deriving DecidableEq

def commit (slots : Slots) (s : Snapshot) (interrupted : Bool) :=
  if interrupted then slots else {slots with log := some (asLog s), corrupt := false}

def restore (slots : Slots) (retry : Bool) :=
  let log := if slots.corrupt then none else slots.log
  if retry then slots.runtime.or log else log

def markEnding (slots : Slots) (e : Ending) :=
  {slots with shadow := slots.shadow || (e == Ending.alone)}

theorem interrupted_write (slots : Slots) (s : Snapshot) :
    commit slots s true = slots := rfl
theorem runtime_priority (slots : Slots) (s : Snapshot) :
    restore {slots with runtime := some s} true = some s := rfl
theorem shadow_stays (slots : Slots) (e : Ending) :
    (markEnding (markEnding slots .alone) e).shadow = true := by simp [markEnding]

#guard move 1 (harinSpeed true) == 7/120 && move (1/1000) (speed .eel) == 1/1000
#guard jellyLight [("r",4),("l",4),("b",1)] == some "l"
#guard awake .eel false true false && !awake .crab true true true
#guard (tick {} {contacts := ["b","a"], puddle := true}) ==
  {hp := 4, immune := 72, hurt := 24, cooldown := [("a",72)]}
#guard (tick {immune := 2} {puddle := true}).hp == 5
#guard (tick {immune := 1} {puddle := true}).hp == 4
#guard (tick {hp := 1} {contacts := ["a"], chaseExit := true}).hp == 1
#guard (tick {hp := 1} {contacts := ["a"]}).hp == 0
#guard (tick {hp := 1} {puddle := true, safeEntry := true}).hp == 5
#guard pendingBlock .deep {deep := some true} false == none
#guard pendingBlock .deep {deep := some true} true == some "block_crab_side"
#guard restore {log := some {}, corrupt := true} false == none
#guard restore {runtime := some {}} false == none
#guard (restore (commit {} {body := {hp := 2}} false) true).map (·.body.hp) == some 5
#guard (discover {} ["clue_jelly_light","clue_feed_tape","clue_jelly_light"]).clues ==
  ["clue_feed_tape","clue_jelly_light"]
end Aquarium.Runtime
