import Gamelib

open Gamelib
namespace Benchmarks

/- Both endpoints of the same timing window are inclusive across genres. -/
inductive Millisecond
abbrev Ms := Quantity Millisecond
inductive Control where
  | tap | grab
  deriving BEq
abbrev Command := Input Nat Control Bool

def pressed (player : Nat) (key : Control) (i : Command) :=
  i.actor == player && i.control == key && i.value

def beat : Interval Ms := ⟨⟨375⟩, ⟨625⟩, by decide⟩
def catchWindow : Interval Ms := ⟨⟨100⟩, ⟨240⟩, by decide⟩

#guard during beat (pressed 1 .tap) [⟨⟨375⟩, ⟨1,.tap,true⟩⟩]
#guard !during beat (pressed 1 .tap) [⟨⟨626⟩, ⟨1,.tap,true⟩⟩]
#guard during catchWindow (pressed 3 .grab) [⟨⟨240⟩, ⟨3,.grab,true⟩⟩]
#guard !during catchWindow (pressed 3 .grab) [⟨⟨240⟩, ⟨2,.grab,true⟩⟩]

/- This project defines roles, attachment slots, materials and colors. -/
inductive Role where
  | royal | visitor
  deriving DecidableEq
inductive Slot where
  | left | right
  deriving DecidableEq
inductive Material where
  | metal | leather
  deriving DecidableEq
abbrev Surface := Visual String Material RGB
structure Sword where
  blade : Surface
  grip : Surface
abbrev Gear := Asset Nat Sword
structure Character where
  person : Entity Nat Role
  equips : Slot → Option Gear

def right : Relation Character Gear := ⟨"오른손", fun c g => c.equips .right = some g⟩
def bladeColor : Property Gear RGB := ⟨"검신 색", fun g => g.content.blade.color⟩
def handle : Property Gear (Material × RGB) :=
  ⟨"손잡이", fun g => (g.content.grip.material, g.content.grip.color)⟩

def silver : RGB := ⟨192,192,192⟩
def black : RGB := ⟨0,0,0⟩
def style := (bladeColor.satisfies (· = silver)).both (handle.satisfies (· = (.leather,black)))
def uniform := (right.requires style).when (fun c => c.person.kind = .royal)
def direction : Specification Character :=
  ⟨"왕실 기사의 오른손 장비", [uniform], ["역광에서도 소속을 구분할 수 있는가?"]⟩

def gear (a b : RGB) : Gear :=
  ⟨1, "왕실의 의장", ⟨⟨"검신",.metal,a⟩, ⟨"손잡이",.leather,b⟩⟩⟩
def knight (r l : Gear) : Character :=
  ⟨⟨1,.royal⟩, fun slot => if slot = .right then some r else some l⟩

theorem compliant : direction.Valid (knight (gear silver black) (gear black silver)) := by
  intro req h
  simp [direction] at h
  subst req
  exact fun _ => ⟨gear silver black, rfl, rfl, rfl⟩

theorem split_rejected : ¬direction.Valid (knight (gear silver silver) (gear black black)) := by
  intro h
  obtain ⟨g, eq, _, wrong⟩ := h uniform (by simp [direction]) rfl
  change some (gear silver silver) = some g at eq
  cases Option.some.inj eq
  exact (by decide : silver ≠ black) (congrArg Prod.snd wrong)

/- Skipped days produce no extra entries. Each date permits one record. -/
structure Visit where
  day : Nat
  trust : Nat
  deriving Repr
def observe : Transition Visit (Nat × Bool) Bool where
  enabled := fun s a => s.day < a.1
  effect := fun s a =>
    ⟨⟨a.1,s.trust + (if a.2 then 1 else 0)⟩,[a.2]⟩

def garden : Gamelib.System Visit (Nat × Bool) Bool := ⟨⟨0,0⟩, observe.run⟩

#guard (garden.replay [(1,true),(1,false)]).isNone
#guard (garden.replay [(1,true),(7,false)]).map (·.signals) == some [true,false]

theorem visit_bound : (invariant (fun s : Visit => s.trust ≤ s.day)).holds garden := by
  intro s reachable
  apply garden.invariant (fun v => v.trust ≤ v.day) (by decide) _ reachable
  intro prev a c bound step
  simp [garden, Transition.run, observe] at step
  obtain ⟨later, rfl⟩ := step
  simp
  split <;> omega

theorem attainable : (objective (fun s : Visit => s.trust = 1)).holds garden := by
  have run : garden.replay [(1,true)] = some ⟨⟨1,1⟩,[true]⟩ := rfl
  exact ⟨_, garden.run_reachable .start (actions := [(1,true)]) (c := ⟨⟨1,1⟩,[true]⟩) run, rfl⟩

end Benchmarks

namespace Benchmarks

def weather : Distribution String := ⟨[("맑음",3),("비",1)], by decide⟩
#guard weather.draw ⟨2, by decide⟩ == "맑음"
#guard weather.draw ⟨3, by decide⟩ == "비"
def supply : Stock Bool := fun k => if k then 2 else 5
def price : Stock Bool := fun _ => 2
example : sufficient supply price := by intro k; cases k <;> decide
example : ¬sufficient supply (fun _ => 3) := by
  intro h
  exact (by decide : ¬3 ≤ supply true) (h true)

def sounds : List (Feedback Bool (Audio String String Int)) :=
  [⟨id, fun _ => ⟨"bell", "feedback", -6⟩⟩]
#guard (respond sounds true).map (·.clip) == ["bell"]
#guard (respond sounds false).isEmpty

end Benchmarks

namespace Benchmarks
open Gamelib

-- Priority selection and parallel feedback treat overlapping conditions differently.
def thresholds : Decision Nat String := [
  onValue "perfect" (· ≤ 10) "금",
  onValue "good" (· ≤ 30) "은",
  onValue "extra" (· ≤ 5) "별"]

def report := thresholds.audit [5,20,40]
#guard report.gaps == [40]
#guard report.overlaps == [(5,["perfect","good","extra"])]
#guard report.unused == ["extra"]
#guard !report.unique
#guard ((thresholds ++ thresholds).audit [5]).duplicates == ["perfect","good","extra"]
#guard thresholds.explain 5 == some ("perfect","금")
#guard thresholds.allOutputs 5 == ["금","은","별"]

inductive Switch where
  | openDoor | shutDoor
  deriving DecidableEq, Repr

def doors : Decision (Bool × Switch) (Change Bool String) := [
  onValue "open" (fun (opened,a) => !opened && a == .openDoor) ⟨true,["opened"]⟩,
  onValue "close" (fun (opened,a) => opened && a == .shutDoor) ⟨false,["closed"]⟩]
def door := doors.system false

def openSound : Contract Bool Switch String :=
  (Contract.emits "one opening cue" (· == "opened") 1).whenAction (fun _ a => a == .openDoor)

#guard (door.monitor [openSound] [.openDoor,.shutDoor]).isOk
#guard match door.monitor [openSound] [.openDoor,.openDoor] with
  | .error f => f.index == 2 && f.outcome.isNone
  | _ => false

def broken : Gamelib.System Bool Switch String :=
  { door with step := fun s a => (door.step s a).map fun c => ⟨c.state,[]⟩ }
#guard match broken.monitor [openSound,.preserves "no change" id] [.openDoor] with
  | .error f => f.index == 1 && f.outcome.isSome && f.violations == ["one opening cue","no change"]
  | _ => false

def showAt : Timeline Nat String := [⟨100,"lamp"⟩,⟨110,"sound"⟩]
def merged := showAt.expand fun name => [⟨0,name⟩,⟨10,name ++ " end"⟩]
#guard merged.map (fun x => (x.atTime,x.event)) ==
  [(100,"lamp"),(110,"lamp end"),(110,"sound"),(120,"sound end")]

end Benchmarks

namespace Benchmarks
open Gamelib

def tiles : Zones Nat := .grid [0,1,2,3]
  { first := ⟨10,10,20,20⟩, columns := 2, gap := (2,2) } id (10,10)

#guard tiles.valid ⟨0,0,52,52⟩
#guard !(tiles.valid ⟨0,0,51,52⟩)
#guard tiles.snap (32,32) == some (42,42)
#guard tiles.hit (30,20) == none
#guard !(Zones.valid { tiles with anchor := fun _ => (0,0) } ⟨0,0,52,52⟩)
#guard !(Zones.valid { tiles with area := fun _ => ⟨0,0,52,52⟩ } ⟨0,0,52,52⟩)

def overlay : Panel Nat Bool Unit Nat where
  viewport := ⟨0,0,80,80⟩
  widgets := [
    { id := 1, frame := ⟨0,0,80,80⟩, handle := fun _ _ => some 1 },
    { id := 2, frame := ⟨10,10,20,20⟩, visible := id, enabled := fun _ => false,
      handle := fun _ _ => some 2 }]

#guard overlay.conflicts true == [(1,2)]
#guard overlay.focusOrder true == [1]
#guard (overlay.binding.resolve true ⟨(),(),(20,20)⟩).isNone
#guard overlay.binding.resolve false ⟨(),(),(20,20)⟩ == some 1

def node (n : Nat) (edges : List (Mount Nat Nat)) : Part Nat Nat Unit :=
  ⟨⟨n,"",()⟩,edges⟩
def badLinks : Assembly Nat Nat Unit :=
  [node 1 [⟨0,2⟩,⟨0,3⟩],node 2 [⟨1,1⟩],node 2 []]
#guard badLinks.issues == [.duplicate 2,.occupied 1 0,.missing 1 0 3,.cycle [1,2,1]]
def shared : Assembly Nat Nat Unit :=
  [node 1 [⟨0,2⟩,⟨1,3⟩],node 2 [⟨0,4⟩],node 3 [⟨0,4⟩],node 4 []]
#guard shared.issues.isEmpty
#guard (shared.resolve 1 [1,0]).map Asset.id == some 4

def purchase : Workflow Nat Unit String := [
  ⟨"buy",fun _ _ => some (.batch [
    .update (· + 1), .emit "bonus", .require (· ≥ 5), .update (· - 5), .emit "paid"])⟩,
  ⟨"fallback",fun _ _ => some (.emit "free")⟩]

#guard (purchase.step 3 ()).isNone
#guard (purchase.dispatch 3 ()).map Prod.fst == some "buy"
#guard (purchase.step 4 ()).map (fun c => (c.state,c.signals)) == some (0,["bonus","paid"])
#guard purchase.applicable 4 () == ["buy","fallback"]

end Benchmarks

namespace Benchmarks
open Gamelib

def room3 : Box3 := ⟨⟨-20,-10,-20⟩,⟨20,10,20⟩⟩
def block3 : Box3 := ⟨⟨-2,0,-2⟩,⟨2,4,2⟩⟩
def socket3 : Attachment3 := ⟨⟨0,2,0⟩,⟨-6,0,0⟩⟩

#guard room3.encloses (socket3.place block3)
#guard socket3.world socket3.localPivot == socket3.socket
#guard !(room3.encloses (block3.shift ⟨0,10,0⟩))
#guard block3.touches (block3.shift ⟨4,0,0⟩)
#guard !(block3.penetrates (block3.shift ⟨4,0,0⟩))
#guard block3.penetrates (block3.shift ⟨3,0,0⟩)
#guard !(block3.touches (block3.shift ⟨5,0,0⟩))
#guard Vec3.within ⟨-3,4,0⟩ ⟨0,0,0⟩ 5
#guard !(Vec3.within ⟨-3,4,1⟩ ⟨0,0,0⟩ 5)

def icon : ImageFacts := ⟨32,32,400,375,some ⟨6,6,20,20⟩,some ⟨80,90,100⟩,100⟩
#guard (ImageFacts.transparentMargin 6).test icon
#guard !(ImageFacts.transparentMargin 7).test icon
#guard (ImageFacts.color ⟨81,89,100⟩ 1 100).test icon
#guard !(ImageFacts.color ⟨81,89,100⟩ 0 100).test icon

def model : MeshFacts := ⟨16,[⟨"crate","pine",some ⟨200,150,90⟩,block3,12⟩,
  ⟨"crate","pine",some ⟨200,150,90⟩,socket3.place block3,12⟩]⟩
#guard (model.select "crate").length == 2
#guard !(MeshFacts.budget 16 23).test model
#guard (MeshFacts.fits room3).test model
#guard !(MeshFacts.fits block3).test model
#guard !(MeshFacts.materialColor "oak" ⟨200,150,90⟩ 0).test model
#guard (MeshFacts.materialColor "pine" ⟨200,150,90⟩ 0).test model
end Benchmarks
