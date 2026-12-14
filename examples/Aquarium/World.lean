import Aquarium.Data
import Gamelib.Navigation
namespace Aquarium.World
open Data Gamelib

abbrev Cell := Nat × Nat

def tile (z : String) (p : Cell) : Option Char := do
  let grid ← maps.lookup z
  let row ← grid[p.2]?
  row.toList[p.1]?

def openCell (z : String) (p : Cell) : Bool :=
  (tile z p).any fun c => !"#AR".toList.contains c

def grid (zone : String) : Network Cell :=
  ⟨fun (x,y) => [(x+1,y),(x-1,y),(x,y+1),(x,y-1)].filter (openCell zone)⟩

def misplaced := placements.filter fun p =>
  (tile p.zone (p.x,p.y)).map String.singleton != some p.detail

def blocked := anchors.filter fun p =>
  !openCell p.zone (p.x,p.y) ||
  ((grid p.zone).distance (1,1) (p.x,p.y) 288).isNone

def adjacent (a b : Cell) :=
  a.1 - b.1 + (b.1 - a.1) + (a.2 - b.2) + (b.2 - a.2) == 1

def validTrack (t : Track) : Bool :=
  anchors.any fun a =>
    a.detail == t.chase && t.steps.length == t.meters+1 &&
    t.steps.all (openCell a.zone) &&
    (t.steps.zip t.steps.tail).all (fun (x,y) => adjacent x y) &&
    (if t.id.startsWith "route_" then
      t.steps.head? == some (a.x,a.y) && t.steps.getLast?.bind (tile a.zone) == some 'X'
    else tracks.any fun r => r.id.startsWith "route_" && r.chase == t.chase &&
      t.steps.head?.any r.steps.contains && t.steps.getLast?.any r.steps.contains)

def worldValid : Bool :=
  (maps.map Prod.fst) == zones &&
  maps.all (fun (_,g) => g.length == 12 && g.all (·.length == 24)) &&
  misplaced.isEmpty && blocked.isEmpty &&
  (puzzles ++ chases).all (fun id => (anchors.map Point.detail).count id == 1) &&
  tracks.all validTrack

theorem maps_consistent : worldValid = true := by native_decide
end Aquarium.World

namespace Aquarium.World
open Data Gamelib

/-- Flags for chase doors include the current chase from its trigger onwards. -/
private def access (id : String) : Gate String :=
  match id with
  | "door_lob_tropical" => {required := ["scene_shift"], forbidden := ["device_filter"]}
  | "door_tro_jelly" => {required := ["device_filter"], forbidden := ["device_dimmer"]}
  | "door_jel_deep" => {required := ["chase_jelly"], forbidden := ["device_pump"]}
  | "door_dep_quarantine" => {required := ["chase_crab"], forbidden := ["device_shutter"]}
  | "door_qua_grand" => {required := ["device_shutter"], forbidden := ["device_controller"]}
  | "door_gra_control" => {required := ["chase_shark"]}
  | "door_gra_exit" => {required := ["device_controller"], forbidden := ["ending"]}
  | "door_jel_help" => {required := ["help_jelly"]}
  | "door_dep_help" => {required := ["help_deep"]}
  | "door_qua_jiwoo" => {required := ["help_quarantine"], forbidden := ["device_shutter"]}
  | _ => {required := ["unknown"]}

def opened (id : String) (known : List String) :=
  if id == "door_qua_camera" then
    !known.contains "help_quarantine" || known.contains "device_shutter"
  else (access id).opened known

def allowed (known : List String) (zone : String) (p : Cell) :=
  openCell zone p && doors.all fun d =>
    d.zone != zone || (d.x,d.y) != p || opened d.id known

def exitUsable (known : List String) (id : String) : Bool :=
  doors.any fun d => d.id == id && allowed known d.zone (d.x,d.y)

#guard doors.length == 11 && doors.all fun d =>
  (tile d.zone (d.x,d.y)).any "DXO".toList.contains &&
    opened d.id [] == (d.detail == "열림")
#guard !exitUsable ["scene_shift","device_filter"] "door_lob_tropical"
#guard exitUsable ["help_quarantine"] "door_qua_jiwoo" &&
  !exitUsable ["help_quarantine"] "door_qua_camera"
#guard !exitUsable ["help_quarantine","device_shutter"] "door_qua_jiwoo" &&
  exitUsable ["help_quarantine","device_shutter"] "door_qua_camera"

end Aquarium.World
