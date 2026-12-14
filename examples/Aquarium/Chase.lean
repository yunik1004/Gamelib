import Gamelib.Motion
import Aquarium.Runtime
namespace Aquarium.Chase
open Gamelib.Motion Aquarium.Runtime

/-- 600 units per metre make every speed per 60 Hz tick and half extent integral. -/
def point (p : World.Cell) : Point := (p.1*600,p.2*600)
def stride (v : Rat) := (v*10).floor.toNat

def shape (kind : Species) (horizontal : Bool) : Box :=
  match kind with
  | .eel => if horizontal then ⟨300,105⟩ else ⟨105,300⟩
  | .jelly => ⟨240,240⟩
  | .crab => ⟨135,135⟩
  | .shark => ⟨330,180⟩

def player : Box := ⟨90,90⟩

def startBehind (path : List Point) (gap : Nat) : Walker :=
  match path with
  | a::b::_ =>
    let x := a.1 - (b.1-a.1)*gap/600
    let y := a.2 - (b.2-a.2)*gap/600
    ⟨(x,y),path,a.1 != b.1⟩
  | _ => ⟨(0,0),[],true⟩

def track (id : String) :=
  (((Data.tracks.find? (·.id == id)).map Data.Track.steps).getD []).map point

def branch : List Point :=
  let side := track "block_crab_side"
  side ++ ((track "route_crab").dropWhile (fun p => some p != side.getLast?)).drop 1

structure Run where
  id : String
  zone : String
  species : Species

def races : List Run := [
  ⟨"eel","zone_tropical",.eel⟩,⟨"jelly","zone_jelly",.jelly⟩,
  ⟨"crab","zone_deep",.crab⟩,⟨"shark","zone_grandtank",.shark⟩]

def clear (r : Run) (box : Box) (p : Point) : Bool :=
  let ok := fun (x y : Int) => x ≥ 0 && y ≥ 0 &&
    World.allowed (["chase_" ++ r.id] ++ (if r.id == "eel" then ["device_filter"] else [])) r.zone (x.toNat,y.toNat)
  let xs := [(p.1-box.halfX+300)/600,(p.1+box.halfX+299)/600]
  let ys := [(p.2-box.halfY+300)/600,(p.2+box.halfY+299)/600]
  xs.all fun x => ys.all (ok x)

structure FrameState where
  hero : Walker
  enemy : Walker
  second : Option Walker
  body : Body := {}
  elapsed : Nat := 0
  hits : Nat := 0

def init (r : Run) (help : Bool) (gapB : Nat) : FrameState :=
  let path := track ("route_" ++ r.id)
  { hero := ⟨path.headD (0,0),path.drop 1,true⟩
    enemy := startBehind path 900
    second := if r.species == .crab && !help then some (startBehind branch gapB) else none }

/-- Threat boxes detect contact. Only the player's box gates forced motion. -/
def step (r : Run) (running : Bool) (s : FrameState) : FrameState :=
  if r.species == .shark && s.elapsed < 48 then {s with elapsed := s.elapsed+1}
  else
    let h := s.hero.step (stride (harinSpeed running))
    let e := s.enemy.step (stride (speed r.species))
    let b := s.second.map (·.step (stride (speed .crab)))
    let hits := fun (w : Walker) => overlaps player h.pos (shape r.species w.horizontal) w.pos
    let ids := (if hits e then ["a"] else []) ++ (if b.any hits then ["b"] else [])
    let body := tick s.body {contacts := ids, chaseExit := h.pending.isEmpty}
    ⟨h,e,b,body,s.elapsed+1,s.hits+(body.hp < s.body.hp : Bool).toNat⟩

inductive Status where | escaped | failed | wall | badSpawn | timeout
  deriving Repr, DecidableEq

structure Result where
  status : Status
  frames : Nat
  hits : Nat
  deriving Repr, DecidableEq

def simulate (r : Run) (running help : Bool) (gapB : Nat := 1800) : Result := Id.run do
  let mut s := init r help gapB
  if !clear r (shape r.species s.enemy.horizontal) s.enemy.pos ||
     s.second.any (fun w => !clear r (shape .crab true) w.pos) then return ⟨.badSpawn,0,0⟩
  for _ in [:1800] do
    s := step r running s
    if !clear r player s.hero.pos then return ⟨.wall,s.elapsed,s.hits⟩
    if s.hero.pending.isEmpty then return ⟨.escaped,s.elapsed,s.hits⟩
    if s.body.hp == 0 then return ⟨.failed,s.elapsed,s.hits⟩
  return ⟨.timeout,s.elapsed,s.hits⟩

def crab : Run := ⟨"crab","zone_deep",.crab⟩

theorem original_spawn_conflict :
    (startBehind branch 1800).pos = point (23,6) ∧
    World.tile "zone_deep" (23,6) = some '#' ∧
    (simulate crab true false).status = .badSpawn := by native_decide

theorem test_gap : simulate crab true false 1200 = ⟨.escaped,108,1⟩ := by native_decide
#guard (simulate crab true true).hits == 0
#guard (races.map (fun r => (simulate r true true).frames)) == [144,126,108,858]
#guard (races.map (fun r => (simulate r false true).hits)) == [3,2,0,2]
#guard !overlaps player (0,0) player (180,0) && overlaps player (0,0) player (179,0)
end Aquarium.Chase
