import Samples.Design
open Gamelib (Change Check)
namespace Samples

namespace Rhythm
inductive Note where
  | press | rest
  deriving BEq, Repr
inductive Grade where
  | hit | early | late | miss
  deriving BEq, Repr

structure Chart where
  bpm : Nat
  positive : bpm > 0 := by decide
  notes : List (Nat × Note)
  halfWindowPermille : Nat := 250
  pass : Nat

def Chart.valid (c : Chart) : Bool :=
  !c.notes.isEmpty && c.pass ≤ c.notes.length &&
    c.notes.Pairwise (fun a b => a.1 < b.1)

structure Sample where
  firstDownMs : Option Nat
  released : Bool := true

/-- Judge one cue using integer products to avoid millisecond rounding. -/
def judge (c : Chart) (beat : Nat) (note : Note) (input : Sample) : Grade :=
  let center := beat * 60000
  let radius := c.halfWindowPermille * 60
  if !input.released then .miss else
  match note, input.firstDownMs with
  | .rest, none => .hit
  | .rest, some t => if t * c.bpm ≤ center + radius then .miss else .hit
  | .press, none => .miss
  | .press, some t =>
    if t * c.bpm + radius < center then .early
    else if t * c.bpm > center + radius then .late else .hit

structure Score where
  played : Nat := 0
  hits : Nat := 0
  combo : Nat := 0
  deriving Repr

def play (chart : Chart) (s : Score) (input : Sample) : Option (Change Score Grade) := do
  let (beat, note) ← chart.notes[s.played]?
  let grade := judge chart beat note input
  let hit := grade == .hit
  return ⟨⟨s.played+1, s.hits + (if hit then 1 else 0), if hit then s.combo+1 else 0⟩, [grade]⟩
end Rhythm

structure Track (Gate : Type) where
  order : List Gate
  laps : Nat

structure Race where
  next : Nat := 0
  laps : Nat := 0
  deriving BEq, Repr

def Track.cross {G : Type} [BEq G] (t : Track G) (s : Race) (gate : G) : Option Race := do
  guard (s.laps < t.laps && t.order[s.next]? == some gate)
  return if s.next+1 == t.order.length then ⟨0,s.laps+1⟩ else ⟨s.next+1,s.laps⟩

structure Body where
  x : Int
  y : Int
  vx : Int
  vy : Int
  deriving BEq, Repr

def Body.tick (b : Body) (gravity : Nat) : Body :=
  ⟨b.x + b.vx, b.y + b.vy, b.vx, b.vy - gravity⟩

structure Platform where
  left : Int
  right : Int
  height : Int

def Platform.land (p : Platform) (before after : Body) : Bool :=
  before.y ≥ p.height && after.y ≤ p.height && after.y < before.y &&
    p.left ≤ after.x && after.x ≤ p.right

structure Team (Player : Type) where
  active : List Player
  bench : List Player
  deriving Repr

def Team.revive {P : Type} (team : Team P) : Team P :=
  match team.bench with
  | [] => team
  | x :: xs => ⟨x :: team.active, xs⟩

theorem Team.roster_size {P : Type} (t : Team P) :
    t.revive.active.length + t.revive.bench.length = t.active.length + t.bench.length := by
  cases t with
  | mk active bench => cases bench <;> simp [revive] <;> omega

structure Possession (P : Type) where
  owner : Option P
  team : Team P

def Possession.catchBall {P : Type} [BEq P] (s : Possession P) (p : P)
    (pressed contact window : Nat) : Option (Possession P) := do
  guard (s.owner.isNone && s.team.active.contains p &&
    pressed ≤ contact && contact ≤ pressed + window)
  return ⟨some p, s.team.revive⟩

/-- A turn requires exactly n choices. -/
structure Turn (Action : Type) (n : Nat) where
  choices : Vector Action n

structure Deck (Card : Type) where
  pile : List Card
  hand : List Card
  discard : List Card := []
  deriving Repr

def Deck.draw {C : Type} (d : Deck C) : Option (Deck C) := do
  let c :: cs := d.pile | none
  return { d with pile := cs, hand := c :: d.hand }

def Deck.play {C : Type} (d : Deck C) (index : Nat) : Option (Deck C) := do
  let c ← d.hand[index]?
  return { d with hand := d.hand.eraseIdx index, discard := c :: d.discard }

end Samples

open Gamelib (Change Check)
namespace Samples

structure ControlPointGoal where
  required : Nat
  duration : Nat
  positive : required > 0 := by decide

structure ControlProgress where
  streak : Nat := 0
  completed : Bool := false
  deriving BEq

def ControlPointGoal.advance (goal : ControlPointGoal) (p : ControlProgress)
    (owned elapsed : Nat) : ControlProgress :=
  let streak := if owned ≥ goal.required then p.streak + elapsed else 0
  ⟨streak, p.completed || (owned ≥ goal.required && streak ≥ goal.duration)⟩

def ControlPointGoal.won (goal : ControlPointGoal) (p : ControlProgress)
    (owned : Nat) (finalOpen : Bool) : Bool :=
  finalOpen && p.completed && owned ≥ goal.required

/-- Use initial velocity and gravity until landing. Coordinates are scaled by two. -/
structure Jump where
  startX : Int
  startY : Int
  vx : Int
  vy : Int
  gravity : Nat

def Jump.pos2 (j : Jump) (t : Nat) : Int × Int :=
  let dt := Int.ofNat t
  (2*(j.startX + j.vx*dt), 2*(j.startY + j.vy*dt) - j.gravity*dt*dt)

end Samples
