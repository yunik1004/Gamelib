import Gamelib.Space.Zoom

namespace GamelibTest.Zoom
open Gamelib Gamelib.CameraRig

private def half : Zoom := {value := 1/2}
private def one : Zoom := {value := 1}
private def mid : Zoom := {value := 3/2}
private def two : Zoom := {value := 2}
private def rig : CameraRig := ⟨⟨0,0,6,6⟩,(3,3)⟩
private def subject (x : Nat) : Target Nat := ⟨x,⟨x,0,1,1⟩,rig.screen⟩
private def choose := rig.autoZoom [subject 1] [] (0,0)

#guard choose 1 [] == none
#guard choose 1 [half,mid] == some ⟨half,(0,0)⟩
#guard choose 1 [mid,half] == some ⟨mid,(0,0)⟩
#guard choose 1 [mid,half,one] == some ⟨one,(0,0)⟩
#guard choose 1 [mid,half,one,one] == some ⟨one,(0,0)⟩
#guard rig.autoZoom [subject 0,subject 5] [] (0,0) 2
  [two,one,{value := 1/4},half] == some ⟨half,(0,0)⟩
#guard rig.autoZoom [subject 1] [rig.screen] (0,0) 1 [one,mid,two] == none

-- The last half pixel overlaps the HUD even though the leading edge is clear.
private def panel : Rect := ⟨2,0,1,3⟩
private def shot : Shot := ⟨mid,(2,0)⟩
#guard rig.autoZoom [subject 1] [panel] (0,0) (3/2) [mid] == some shot
#guard shot.worldOrigin == (2/3,0)
#guard (shot.camera rig).projection.apply (0,0) == none
#guard (shot.camera rig).projection.apply (1,0) == some (0,0)
#guard (shot.camera rig).projection.apply (2,0) == some (2,0)
#guard (shot.camera rig).projection.apply (3,0) == none

private def clearOrigins (x : Nat) (hidden : List Nat) (z : Zoom) :=
  let a := z.pixels
  let b := z.units
  (List.range (6*a-3*b+1)).filter fun o =>
    (List.range a).all fun i =>
      let pos := x*a+i
      o ≤ pos && pos < o+3*b && !hidden.contains ((pos-o)/b)

-- Enumerate horizontal origins. Full-height overlays make vertical movement irrelevant.
private def compareOrigins (n : Nat) :=
  let x := n % 6
  let preferred := n / 6 % 7
  let mask := n / 42
  let hidden := (List.range 3).filter fun i => mask.testBit i
  let overlays := hidden.map fun i => Rect.mk i 0 1 3
  let levels := [two,half,mid,one]
  let expected := [one,half,mid,two].findSome? fun z =>
    let origins := clearOrigins x hidden z
    (origins.minOn? fun o => travel (o,0) (preferred*z.pixels,0)).map fun o =>
      (z,travel (o,0) (preferred*z.pixels,0))
  let actual := rig.autoZoom [subject x] overlays (preferred,0) 1 levels
  (actual.map fun s => (s.zoom,travel s.origin (preferred*s.zoom.pixels,0))) == expected

#guard (List.range 336).all compareOrigins

#guard rig.trackZoom [subject 1] [] shot (3/2) [mid,one] == some shot
#guard rig.trackZoom [subject 1] [] shot 1 [mid,one] == some ⟨one,(1,0)⟩
#guard rig.trackZoom [subject 1] [] shot 2 [two] == some ⟨two,(1,0)⟩
#guard rig.trackZoom [subject 1] [] shot 1 [] == none
#guard rig.trackZoom [subject 1] [rig.screen] shot 1 [one,mid,two] == none
#guard rig.trackZoom [subject 0,subject 5] [] shot 1 [two,one,half] == some ⟨half,(0,0)⟩

-- At unit scale, each HUD pixel rules out exactly one of the nine possible origins.
private def compareTracking (n : Nat) :=
  let mask := n % 512
  let previous : Shot := ⟨mid,(1+n/512%2+3*(n/1024%2),1+n/2048%2+3*(n/4096%2))⟩
  let cells := List.range 9
  let overlays := (cells.filter fun i => mask.testBit i).map fun i => Rect.mk (i%3) (i/3) 1 1
  let target : Target Nat := ⟨0,⟨2,2,1,1⟩,rig.screen⟩
  let origins := (cells.filter fun i => !mask.testBit i).map fun i => (2-i%3,2-i/3)
  let cost := fun p : Point2 => travel (3*p.1,3*p.2) previous.origin
  match one.track rig [target] overlays previous with
  | none => origins.isEmpty
  | some p => origins.contains p && origins.all fun q => cost p ≤ cost q

#guard (List.range 8192).all compareTracking

private def bounded := rig.trackWithin [subject 1] [] shot 1
#guard bounded (1/3) [one,mid] == .placed ⟨one,(1,0)⟩
#guard bounded (1/4) [one,mid] == .placed shot
#guard bounded 0 [one,mid] == .placed shot
#guard bounded (-1) [mid] == .overLimit shot
#guard bounded 0 [one,two] == .overLimit ⟨two,(1,0)⟩
#guard bounded (1/6) [one,two] == .placed ⟨two,(1,0)⟩
#guard bounded 5 [] == .noFit
#guard rig.trackWithin [subject 1] [rig.screen] shot 1 5 [one,two] == .noFit
#guard bounded 1 [mid,half] == .placed shot
#guard bounded 1 [half,mid] == .placed ⟨half,(0,0)⟩
#guard shot.panDistance ⟨two,(3,1)⟩ == 4/3

-- Compare each budget against all horizontal placements, using rational world coordinates.
private def compareLimit (n : Nat) :=
  let x := n % 6
  let mask := n / 6 % 8
  let old : Shot := ⟨mid,(n / 48 % 6,0)⟩
  let limit := ((n / 288 : Nat) : Rat) / 3
  let hidden := (List.range 3).filter fun i => mask.testBit i
  let overlays := hidden.map fun i => Rect.mk i 0 1 3
  let levels := [two,half,mid,one]
  let options := levels.flatMap fun z =>
    let origins := clearOrigins x hidden z
    origins.map fun o => Shot.mk z (o,0)
  let cost := fun s : Shot =>
    let dx := s.worldOrigin.1 - old.worldOrigin.1
    if dx < 0 then -dx else dx
  let allowed := options.filter fun s => cost s ≤ limit
  match rig.trackWithin [subject x] overlays old 1 limit levels with
  | .noFit => options.isEmpty
  | .overLimit s =>
    allowed.isEmpty && options.contains s && options.all fun q => cost s ≤ cost q
  | .placed s =>
    allowed.contains s && allowed.all fun q =>
      s.zoom.distance 1 ≤ q.zoom.distance 1 && (s.zoom != q.zoom || cost s ≤ cost q)

#guard (List.range 1728).all compareLimit

end GamelibTest.Zoom
