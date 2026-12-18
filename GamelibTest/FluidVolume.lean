import Gamelib.Presentation.FluidVolume

namespace GamelibTest.FluidVolume
open Gamelib.FluidVolume

private def settings : Settings := {width := 2,height := 1,depth := 2}
private def ring (v : Int) : Array Voxel :=
  #[{u := v,w := -v,dye := scale},{w := v},{u := -v},{}]

#guard (project? settings #[]).isNone
#guard (step? settings #[{},{}]).isNone
#guard (step? settings #[{solid := true,dye := 1},{},{},{}]).isNone
#guard (project? {settings with sweeps := 0,correction := 0} #[{u := 1},{},{},{}]).isNone
#guard project? settings (ring 16384) == some (ring 16384)
#guard (step? settings (ring 16384)).any fun a =>
  a[0]!.dye == 51200 && a[1]!.dye == 14336 && a[0]!.w == -14336
#guard (step? {settings with viscosity := 1024} (ring 16384)).any fun a =>
  a[1]!.dye == 12544 && a[0]!.w == -12544
#guard (step? settings (ring (-16384))).any fun a => a[2]!.dye == 14336
#guard (step? settings (ring 200000)).isNone
#guard (step? {settings with viscosity := scale} (ring 0)).isNone

-- A solid slab separates two reservoirs. Flow cannot cross the slab.
private def chamber : Settings := {width := 3,height := 2,depth := 1}
private def sealed : Array Voxel :=
  #[{u := 500,dye := scale},{solid := true,u := 18},{w := 33},
    {v := -31},{solid := true},{}]
#guard !closed chamber sealed
#guard step? chamber sealed == some #[{dye := scale},{solid := true},{},{},{solid := true},{}]

-- Nonuniform flow across all three axes with two disconnected fluid regions.
private def volume : Array Voxel :=
  (Array.range 4096).map fun i => if i%16 == 8 then {solid := true}
    else {u := (i%29 : Nat),v := -(i%11 : Nat),w := (i%47 : Nat),dye := scale}
#guard
  let s : Settings := ⟨16,16,16,100,12,4096⟩
  (step? s volume).any fun b =>
    total b == 3840*scale && closed s b && project? s b == some b &&
    b.any fun c => c.u != 0 && c.v != 0 && c.w != 0

end GamelibTest.FluidVolume
