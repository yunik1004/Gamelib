import Footprints.Rules
open Gamelib
namespace Footprints

structure Night where
  progress : Progress
  placement : Placement
  weather : Weather
  deriving Repr

def Night.result (n : Night) := judge n.weather n.progress.stage n.placement
def Night.total (n : Night) := n.progress.total + award n.result
def Night.reveals (n : Night) := n.result == .trust || n.result == .wrongItem

inductive Phase where
  | start
  | prep (progress : Progress) (placed : Option Placement)
  | wait (date : Nat) (night : Night)
  | observe (night : Night)
  | trace (night : Night)
  | finalPrep (cushionInside : Bool)
  | finalWait (date : Nat)
  | sleeping | credits
  deriving Repr

def Phase.total : Phase → Nat
  | .start => 0
  | .prep p _ => p.total
  | .wait _ n => n.progress.total
  | .observe n | .trace n => n.total
  | .finalPrep _ | .finalWait _ | .sleeping | .credits => 12

structure State where
  phase : Phase := .start
  maxSeen : Nat := 0
  lastResult : Option Nat := none
  deck : Deck := firstDeck
  journal : List Night := []
  deriving Repr

inductive Action where
  | footprint | place (p : Placement) | remove | cushionInside
  | close (day : Nat) | launch (day : Nat)
  | exitCat | confirmTrace | clickCat | continueViewing
  deriving Repr

inductive Event where
  | locked | settled (n : Night) | traceShown (n : Night)
  | recorded (r : Result) | windowOpened | sleep | credits
  deriving Repr

abbrev Update := Change State Event

def eligible (last : Option Nat) (lock day : Nat) : Bool :=
  day > lock && last.all (· < day)

def launch (s : State) (day : Nat) : Update :=
  let now := max s.maxSeen day
  let resumed := { s with maxSeen := now }
  match s.phase with
  | .wait lock n =>
    if eligible s.lastResult lock now then
      ⟨{ resumed with phase := .observe n, lastResult := some now }, [.settled n]⟩
    else ⟨resumed,[]⟩
  | .finalWait lock =>
    if eligible s.lastResult lock now then
      ⟨{ resumed with phase := .sleeping, lastResult := some now }, [.sleep]⟩
    else ⟨resumed,[]⟩
  | _ => ⟨resumed,[]⟩

def close (s : State) (day : Nat) : Update :=
  let now := max s.maxSeen day
  let saved := { s with maxSeen := now }
  match s.phase with
  | .prep p (some x) =>
    ⟨{ saved with phase := .wait now ⟨p,x,s.deck.active⟩ }, [.locked]⟩
  | .finalPrep true => ⟨{ saved with phase := .finalWait now }, [.locked]⟩
  | _ => ⟨saved,[]⟩

def confirm (s : State) (n : Night) : Update :=
  let saved := { s with journal := n :: s.journal }
  match advance n.progress n.result with
  | some p => ⟨{ saved with phase := .prep p none, deck := s.deck.draw }, [.recorded n.result]⟩
  | none => ⟨{ saved with phase := .finalPrep false }, [.recorded n.result,.windowOpened]⟩

abbrev Op := Effect State Event
abbrev Path := Route State Action Event

def moveTo (phase : Phase) : Op := .update fun s => { s with phase }

def onPhase (label : String) (choose : Phase → Action → Option Op) : Path :=
  ⟨label,fun s => choose s.phase⟩

def flow : Workflow State Action Event := [
  onPhase "DATE-LOCK" fun
    | _, .launch d => some (.applyChange (launch · d))
    | _, .close d => some (.applyChange (close · d))
    | _, _ => none,
  onPhase "RT-FLOW-01" fun
    | .start, .footprint => some (moveTo (.prep ⟨.wary,0⟩ none))
    | _, _ => none,
  onPhase "PLACEMENT-01" fun
    | .prep p _, .place x => some (.batch [
        .require (fun s => !s.journal.isEmpty || x == ⟨.box,.far⟩),
        moveTo (.prep p (some x))])
    | .prep p _, .remove => some (moveTo (.prep p none))
    | .finalPrep _, .cushionInside => some (moveTo (.finalPrep true))
    | .finalPrep _, .remove => some (moveTo (.finalPrep false))
    | _, _ => none,
  onPhase "RT-FLOW-07" fun
    | .observe n, .exitCat => some (.batch [moveTo (.trace n), .emit (.traceShown n)])
    | _, _ => none,
  onPhase "TRACE-01" fun
    | .trace n, .confirmTrace => some (.applyChange (confirm · n))
    | _, _ => none,
  onPhase "ENDING-01" fun
    | .sleeping, .clickCat => some (.batch [moveTo .credits, .emit .credits])
    | .credits, .continueViewing => some (moveTo .sleeping)
    | _, _ => none]

def step := flow.step
def game := flow.system ({} : State)

def State.known (s : State) (w : Weather) : Option Item :=
  if s.journal.any (fun n => n.weather == w && n.reveals) then some (correct w) else none

end Footprints
