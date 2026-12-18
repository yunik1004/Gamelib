import Gamelib.Physics.UnitDynamics

namespace UnitDynamicsTests
open Gamelib Gamelib.Motion Gamelib.UnitClock

inductive Meter
inductive Kilogram

def film : UnitClock Frame := {rate := ⟨24⟩, origin := seconds ⟨125⟩}
def sim : UnitClock Tick := {rate := ⟨60⟩}

#guard film.convert? sim ⟨0⟩ == none
#guard film.convertSpan? sim ⟨0⟩ == some ⟨0⟩
#guard film.convertSpan? sim ⟨1⟩ == none
#guard film.convertSpan? sim ⟨2⟩ == some ⟨5⟩
#guard film.convertSpan? sim ⟨12⟩ == some ⟨30⟩
#guard sim.convertSpan? film ⟨30⟩ == some ⟨12⟩

def crate : UnitBody Meter Kilogram := {inverseMass := ⟨1/2⟩}
def push : Quantity (UnitBody.Force Meter Kilogram) Vector3 := ⟨⟨8,0,0⟩⟩
def kick : Quantity (UnitBody.Impulse Meter Kilogram) Vector3 := ⟨⟨4,0,0⟩⟩
def side : Quantity Meter Vector3 := ⟨⟨0,1,0⟩⟩
def struck := crate.impulse side kick

#guard struck.spin.z.value == -4
#guard struck.velocity.x.value == 2
#guard (crate.impulse crate.position kick).spin.z.value == 0
#guard (UnitBody.ofBody struck.toBody : UnitBody Meter Kilogram).toBody == struck.toBody
#guard (crate.advance ⟨-1⟩ push side).toBody == crate.toBody
#guard (crate.advanceSamples film ⟨0⟩ push side).toBody == crate.toBody

def moved := crate.advanceSamples film ⟨12⟩ push crate.position
#guard moved.velocity.x.value == 2
#guard moved.position.value.x == 1
#guard moved.toBody == (crate.advanceSamples sim ⟨30⟩ push crate.position).toBody

def fixed : UnitBody Meter Kilogram := {inverseMass := ⟨0⟩,inverseInertia := ⟨0⟩}
#guard (fixed.advanceSamples film ⟨12⟩ push side).toBody == fixed.toBody

def route := Animation.Transition.fromFrames? film sim true (fun _ : Unit => true)
#guard (route ⟨1⟩ ⟨4⟩).isNone
#guard (route ⟨2⟩ ⟨1⟩).isNone
#guard (route ⟨2⟩ ⟨4⟩).map (fun r => (r.minimumAge,r.duration)) == some (5,10)

def machine : Animation.BlendMachine Bool Unit Unit :=
  ⟨false,fun _ => (route ⟨2⟩ ⟨4⟩).toList,fun _ _ _ => {}⟩
def fade := machine.trigger (machine.start.advance 5) ()
#guard machine.trigger (machine.start.advance 4) () == machine.start.advance 4
#guard fade.source == some (false,5,10)
#guard fade.ageTicks == ⟨0⟩
#guard (fade.advanceFrames? film sim ⟨1⟩).isNone
#guard fade.advanceFrames? film sim ⟨2⟩ == some ⟨true,5,some (false,10,10)⟩
#guard fade.advanceFrames? film sim ⟨4⟩ == some ⟨true,10,none⟩

end UnitDynamicsTests
