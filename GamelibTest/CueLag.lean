import Gamelib.Presentation.Feedback.Lag

namespace GamelibTest.CueLag
open Gamelib

private abbrev Row := Timed Nat (Cue Nat Bool Nat)

private def rule (channel : Bool) : CueRule Nat Bool Nat :=
  ⟨⟨10,7⟩,channel,[1,2],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩

private def flash := rule false
private def chime := rule true
private def row (channel : Bool) (t : Nat) : Row := ⟨t,7,channel,1⟩
private def sync : Interval Int := ⟨0,0,by decide⟩
private def allowed : Interval Int := ⟨-2,3,by decide⟩
private def recording :=
  [row true 15,row false 14,row true 12,row false 12,⟨10,8,true,1⟩,⟨10,7,true,3⟩,row false 9]

#guard flash.withinLag chime recording allowed
#guard chime.withinLag flash recording ⟨-3,2,by decide⟩
#guard !flash.withinLag chime recording ⟨-1,3,by decide⟩
#guard !flash.withinLag chime recording ⟨-2,2,by decide⟩
#guard flash.withinLag chime [] sync
#guard flash.withinLag chime [row true 10] sync
#guard flash.withinLag chime [row false 10] sync
#guard flash.withinLag flash [row false 10] sync
#guard !flash.withinLag flash [row false 10] ⟨1,2,by decide⟩
#guard !flash.withinLag flash [row false 10,row false 11] sync

private def brute (trace : List Row) (lag : Interval Int) :=
  (trace.filter flash.accepts).all fun a =>
    (trace.filter chime.accepts).all fun b =>
      decide (lag.contains ((b.atTime : Int) - a.atTime))

private def sample (channel : Bool) (mask : Nat) :=
  ([4,1,5,0,2,3].filter mask.testBit).map fun offset => row channel (10 + offset)

#guard (List.range 64).all fun a => (List.range 64).all fun b =>
  let trace := sample false a ++ sample true b
  [sync,allowed,⟨-5,-1,by decide⟩,⟨1,4,by decide⟩,⟨-3,0,by decide⟩].all fun lag =>
    flash.withinLag chime trace lag == brute trace lag

private def large := List.replicate 100000 (row false 12) ++ List.replicate 100000 (row true 12)
#guard flash.withinLag chime large sync
#guard !flash.withinLag chime (large ++ [row true 13]) sync

end GamelibTest.CueLag
