import Gamelib.Measure
import Footprints.Assets
open Gamelib

namespace Inspect

def medal (expected : RGB) : Inspection ImageFacts :=
  [ImageFacts.dimensions 96 96, ImageFacts.transparentMargin 3, ImageFacts.color expected 3 2000]

def track (floorName : String) : Inspection MeshFacts :=
  [MeshFacts.budget 6000 11000,
   MeshFacts.fits ⟨⟨0,-1000,-200000⟩,⟨600000,1000,0⟩⟩,
   MeshFacts.materialColor "floor" ⟨128,140,117⟩ 1,
   MeshFacts.component floorName "floor",
   ⟨"expected 17 trigger sections",fun m => (m.parts.filter (·.material == "trigger")).length == 17⟩]

def report (path : String) (errors : List String) : IO Bool := do
  if errors.isEmpty then IO.println s!"PASS {path}"
  else for e in errors do IO.println s!"FAIL {path}: {e}"
  return errors.isEmpty

def check (profile path : String) : IO Bool := do
  match profile with
  | "gold" | "silver" | "image" | "box" | "ball" | "blanket" | "water" =>
    let f ← ImageFacts.read path
    IO.println s!"{f.width}x{f.height}, visible={f.visible}, opaque={f.opaqueCount}, dominant={repr f.dominant}, count={f.dominantCount}"
    let rules := match profile with
      | "gold" => medal ⟨245,197,66⟩
      | "silver" => medal ⟨192,199,207⟩
      | "water" => Footprints.spriteRules .water
      | "box" => Footprints.spriteRules .box
      | "ball" => Footprints.spriteRules .ball
      | "blanket" => Footprints.spriteRules .blanket
      | _ => [⟨"no visible pixels",fun i => i.visible > 0⟩]
    report path (rules.errors f)
  | "model" | "rig" | "flag" =>
    let f ← RigFacts.read path
    IO.println s!"vertices={f.vertices}, triangles={f.triangles}, invalidWeights={f.invalidWeights}"
    IO.println s!"bones={repr f.bones}, clips={repr f.clips}"
    let rules : Inspection RigFacts := match profile with
      | "model" => [RigFacts.geometry]
      | "rig" => [RigFacts.geometry, RigFacts.skin]
      | _ => [RigFacts.geometry, RigFacts.skin, RigFacts.joint "Base" none,
          RigFacts.joint "Tip" (some "Base"), RigFacts.clip "Wave" 1000,
          RigFacts.motion "Wave" "Tip" "position" [0,500,1000]]
    report path (rules.errors f)
  | "map02" | "map03" | "map05" | "mesh" =>
    let f ← MeshFacts.read path
    IO.println s!"vertices={f.vertices}, triangles={f.triangles}, sections={f.parts.length}, bounds={repr f.bounds}"
    let rules := match profile with
      | "map02" => track "WA-02-SWITCH"
      | "map03" => track "WA-03-DECK"
      | "map05" => track "WA-05-SPIRAL"
      | _ => [⟨"no mesh sections",fun m => !m.parts.isEmpty⟩]
    report path (rules.errors f)
  | _ => throw (IO.userError s!"unknown inspection profile {profile}")

def samples (root : String) : List (String × String) :=
  let icons := root ++ "/9266ea84f025/app/output/game/assets/visual/"
  let models := root ++ "/e80313273bd0/app/work/"
  [("gold", icons ++ "medal_gold.png"),("silver", icons ++ "medal_silver.png"),
   ("map02", models ++ "map-02.obj"),("map03", models ++ "map-03.obj"),
   ("map05", models ++ "map-05.obj")]

end Inspect

def main (args : List String) : IO UInt32 := do
  let jobs ← match args with
    | ["samples"] => pure (Inspect.samples "/shared/a2z-eval-data/outputs/serve/workspaces")
    | ["samples",root] => pure (Inspect.samples root)
    | [profile,path] => pure [(profile,path)]
    | _ =>
      IO.eprintln "usage: tools/Inspect.lean samples [root] | (image|mesh|model|rig|flag|water|box|ball|blanket|gold|silver|map02|map03|map05) FILE"
      return 2
  let mut status := 0
  for (profile,path) in jobs do
    try
      unless ← Inspect.check profile path do status := max status 1
    catch e =>
      IO.eprintln s!"ERROR {e}"
      status := 2
  return status
