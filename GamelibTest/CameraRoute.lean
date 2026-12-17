import Gamelib.Space.CameraRoute

namespace GamelibTest.CameraRoute
open Gamelib Gamelib.CameraRig

private def rig : CameraRig := ⟨⟨0,0,20,10⟩,(10,6)⟩
private def focus : Target Nat := ⟨0,⟨8,4,1,1⟩,rig.screen⟩
private def panel : Rect := ⟨4,1,1,3⟩
private def shot (x y : Nat) : Shot := ⟨{value := 1},(x,y)⟩
private def start := shot 0 2
private def finish := shot 8 2
private def via := rig.detours [focus] [panel] [start.zoom]
private def route := rig.cameraRoute [focus] [panel] {} start finish

#guard via == [shot 3 0,shot 5 0,shot 3 4,shot 5 4]
#guard rig.detours [focus] [panel,panel] [start.zoom,start.zoom] == via
#guard rig.detours [focus] [rig.screen] [start.zoom] == []
#guard route via 3 == .found [shot 3 0,shot 5 0,finish]
#guard route via 2 == .cutoff
#guard route [] 10 == .unreachable
#guard rig.cameraRoute [focus] [panel] {} start start [] 0 == .found []
#guard rig.cameraRoute [focus] [panel] {} start (shot 4 2) via 0 == .unreachable
#guard rig.cameraRoute [focus] [panel] {} (shot 4 2) (shot 4 2) via 0 == .unreachable
#guard rig.cameraRoute [focus] [] {} start finish [] 1 == .found [finish]
#guard rig.cameraRoute [focus] [panel] {pan := some 4} start finish via 5 == .unreachable
#guard rig.cameraRoute [focus] [panel] {pan := some 4} start finish
  [shot 2 0,shot 6 0] 3 == .found [shot 2 0,shot 6 0,finish]

private def grid := rig.gridRoute [focus] [panel] {pan := some 4} start finish
#guard grid [start.zoom] 3 == .found [shot 2 0,shot 6 0,finish]
#guard grid [start.zoom] 2 == .cutoff
#guard grid [start.zoom] 1 == .cutoff
#guard grid [] 3 == .unreachable
#guard rig.gridRoute [focus] [] {} start finish [] 0 == .cutoff
#guard rig.gridRoute [focus] [] {} start finish [] 1 == .found [finish]
#guard rig.gridRoute [focus] [] {} start start [] 0 == .found []
#guard rig.gridRoute [focus] [panel] {} start (shot 4 2) [] 0 == .unreachable
#guard (rig.gridShots [focus] [panel] [start.zoom,start.zoom]).length == 42
#guard rig.gridShots [focus] [rig.screen] [start.zoom] == []
#guard rig.gridShots [focus] [panel] [] == []
#guard rig.frameBox [focus] == ⟨0,0,9,5⟩

-- Large excluded regions must disappear before enumerating individual points.
private def huge : CameraRig := ⟨⟨0,0,2000000000,2000000000⟩,(1000000000,1000000000)⟩
private def dot : Target Nat := ⟨0,⟨999999999,999999999,1,1⟩,huge.screen⟩
#guard huge.gridShots [dot] [⟨0,0,999999999,1000000000⟩,⟨0,0,1000000000,999999999⟩]
  [start.zoom] == [shot 0 0]
#guard huge.gridRoute [dot] [] {} start finish [start.zoom] 3 == .found [finish]

-- A full expansion here would enumerate over a quintillion origins.
#guard huge.gridRoute (Id := Nat) [] [] {pan := some 1}
  (shot 0 0) (shot 3 0) [start.zoom] 3 == .found [shot 1 0,shot 2 0,shot 3 0]
#guard huge.gridRoute (Id := Nat) [] [] {pan := some 1}
  (shot 0 0) (shot 1000000000 0) [start.zoom] 3 == .cutoff
#guard huge.gridRoute (Id := Nat) [] [] {pan := some (1/2)}
  (shot 0 0) (shot 3 0) [start.zoom] 3 == .unreachable
#guard huge.gridRoute (Id := Nat) [] [] {pan := some (-1)}
  (shot 0 0) (shot 3 0) [start.zoom] 3 == .unreachable
private def fractional (x : Nat) : Shot := ⟨{value := 3/2},(x,0)⟩
#guard huge.gridRoute (Id := Nat) [] [] {pan := some (1/3)}
  (shot 0 0) (shot 1 0) [(fractional 0).zoom] 3 ==
    .found [fractional 1,fractional 2,shot 1 0]
#guard huge.gridRoute (Id := Nat) [] [] {pan := some (1/3),zoomChange := some (1/4)}
  (shot 0 0) (shot 1 0) [(fractional 0).zoom] 3 == .unreachable

private def closeUp : Shot := ⟨{value := 2},(16,4)⟩
private def middle : Shot := ⟨{value := 3/2},(12,6)⟩
private def zoomRoute := rig.cameraRoute [focus] [] {zoomChange := some (1/2)} start closeUp
#guard zoomRoute [] 2 == .unreachable
#guard zoomRoute [middle] 2 == .found [middle,closeUp]

#guard (rig.gridShots [focus] [] [middle.zoom]).contains middle
#guard (rig.gridShots [focus] [] [middle.zoom]).all fun s => s.check rig [focus] []
#guard (rig.gridShots [focus] [] [middle.zoom]).length == 18 * 10
#guard rig.gridShots [{focus with world.width := 0}] [] [start.zoom] == []
#guard rig.gridShots [] (Id := Nat) [] [{value := 1/3}] == []

-- Repeated zooms must leave the order of equally short alternatives unchanged.
private def repeated := [middle.zoom,start.zoom,middle.zoom,closeUp.zoom,start.zoom]
private def unique := [middle.zoom,start.zoom,closeUp.zoom]
#guard rig.detours [focus] [panel,panel] repeated ==
  unique.flatMap (fun z => rig.detours [focus] [panel] [z])
#guard rig.gridShots [focus] [panel] repeated ==
  unique.flatMap (fun z => rig.gridShots [focus] [panel] [z])
#guard grid (List.replicate 100000 start.zoom) 3 == grid [start.zoom] 3
#guard rig.detours [focus] [panel] (List.replicate 100000 start.zoom) == via

-- None of these scales fits the viewport in the world.
private def tiny (i : Nat) : Zoom :=
  ⟨((↑(i + 3) : Rat))⁻¹, Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))⟩

#guard rig.gridShots [focus] [] ((List.range 20000).map tiny) == []
#guard rig.detours [focus] [panel] ((List.range 20000).map tiny) == []

-- At unit pan distance only cardinal neighbors are reachable. On a 3×3 grid
-- a one-cell subject covers exactly one HUD pixel at each possible origin.
private def compare (mask : Nat) :=
  let r : CameraRig := ⟨⟨0,0,5,5⟩,(3,3)⟩
  let target : Target Nat := ⟨0,⟨2,2,1,1⟩,r.screen⟩
  let cells := List.range 9
  let panels := (cells.filter fun i => mask.testBit i).map fun i =>
    Rect.mk (2-i%3) (2-i/3) 1 1
  let openCells := cells.filter fun i => !mask.testBit i
  let steps := (List.range 9).foldl (fun (dist : List (Nat × Nat)) k =>
    dist ++ (openCells.filter fun i =>
      !dist.any (fun p => p.1 == i) && dist.any fun p =>
        travel (p.1%3,p.1/3) (i%3,i/3) == 1).map (·,k+1))
    (if mask.testBit 0 then [] else [(0,0)])
  let expected := steps.lookup 8
  let origins := r.gridShots [target] panels [start.zoom]
  origins.length == openCells.length &&
   (openCells.all fun i => origins.contains (shot (i%3) (i/3))) &&
   match r.gridRoute [target] panels {pan := some 1} (shot 0 0) (shot 2 2) [start.zoom] 8 with
   | .found path => expected == some path.length
   | .unreachable => expected.isNone
   | _ => false

#guard (List.range 512).all compare

end GamelibTest.CameraRoute
