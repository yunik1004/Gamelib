import Gamelib.Presentation.Animation

namespace GamelibTest.Animation
open Gamelib Gamelib.Animation

private def ok (times : List Nat) (duration : Nat := 6) :=
  ((Animation.mk (times.map fun t => ⟨t,t⟩)).prepare duration).isSome

#guard !ok []
#guard !ok [1,2]
#guard !ok [0,1,1]
#guard !ok [0,3,2]
#guard !ok [0,6]
#guard !ok [0] 0
#guard ok [0,2,5]

private def keys : Animation Nat (Bool → Rat) :=
  ⟨[⟨0,fun j => if j then 0 else 20⟩,⟨2,fun j => if j then 3 else 10⟩]⟩

private def sample (mode : Blend) (sampling : Sampling) (looping : Bool)
    (cut : Option Nat) (t : Nat) : Option (Rat × Rat) := do
  let clip ← keys.prepare 4
  let l : Layer Bool :=
    {clip,slot := ⟨1,10,by decide⟩,mode,sampling,looping,cut,mask := id,weight := 1/2}
  let pose := poseAt [l] (fun _ => 1) t
  return (pose true,pose false)

#guard sample .override .linear false none 2 == some (5/4,1)
#guard sample .override .hold false none 2 == some (1/2,1)
#guard sample .additive .linear true none 2 == some (7/4,1)
#guard sample .additive .linear false none 4 == some (5/2,1)
#guard sample .additive .linear false none 5 == some (1,1)
#guard sample .override .linear true none 5 == some (1/2,1)
#guard sample .additive .linear true (some 2) 2 == some (1,1)
#guard sample .additive .linear true (some 3) 2 == some (7/4,1)
#guard sample .override .linear true none 10 == some (1,1)

private def check (n : Nat) : Bool := Id.run do
  let some clip := keys.prepare 4 | return false
  let start := n%5
  let cut := n/5%14
  let fade : Fade := ⟨n/70%4,n/280%4⟩
  let slot : Window := ⟨start,start+9,by omega⟩
  let walk : Layer Bool := {clip,slot,mode := .override,looping := true}
  let hit : Layer Bool := {clip,slot,mode := .additive,fade,cut := some cut,mask := id}
  return (List.range 15).all fun t =>
    let pose := poseAt [walk,hit] (fun _ => 0) t
    let age := t-start
    let phase := if slot.active t then min 2 (age%4) else 0
    let offset : Rat := if age < 4 && t < cut then fade.gain slot t * (min 2 age : Nat) * 3/2 else 0
    pose true == (phase : Rat)*3/2 + offset &&
      pose false == if slot.active t then 20 - (phase : Rat)*5 else 0

#guard (List.range 1120).all check

private def degrees : Circular := {period := 360}
private def turn : Circular := {period := 1}
#guard degrees.wrap (-725) == 355
#guard degrees.wrap 720 == 0
#guard degrees.delta 350 10 == 20
#guard degrees.delta 10 350 == -20
#guard degrees.delta 0 180 == -180
#guard degrees.delta 180 0 == -180
#guard turn.delta (9/10) (1/10) == 1/5

private def rotation (a b base : Rat) (mode : Blend) (sampling : Sampling)
    (fade : Fade := {}) : Option (List (Rat × Rat)) := do
  let keys : Animation Nat (Bool → Rat) := ⟨[⟨0,fun _ => a⟩,⟨4,fun _ => b⟩]⟩
  let clip ← keys.prepare 5
  let layer : Layer Bool := {
    clip, mode, sampling, fade, slot := ⟨0,5,by decide⟩
    circular := fun j => if j then some degrees else none }
  return (List.range 5).map fun t =>
    let p := layer.apply t (fun _ => base)
    (p true,p false)

#guard rotation 350 10 350 .override .linear ==
  some [(350,350),(355,265),(360,180),(365,95),(370,10)]
#guard rotation 10 350 10 .override .linear ==
  some [(10,10),(5,95),(0,180),(-5,265),(-10,350)]
#guard rotation 10 10 350 .override .hold ⟨4,0⟩ ==
  some [(350,350),(355,265),(360,180),(365,95),(370,10)]
#guard rotation 0 720 10 .additive .linear ==
  some [(10,10),(190,190),(370,370),(550,550),(730,730)]
#guard rotation 0 720 10 .additive .hold ==
  some [(10,10),(10,10),(10,10),(10,10),(730,730)]
#guard rotation 0 720 0 .override .linear ==
  some [(0,0),(0,180),(0,360),(0,540),(0,720)]

private def compareArc (n : Nat) : Bool :=
  let a := ((n%41 : Nat) : Rat)/8 - 5/2
  let b := ((n/41 : Nat) : Rat)/8 - 5/2
  let d := turn.delta a b
  let options := (List.range 13).map fun (k : Nat) => b-a+((k : Rat)-6)
  options.contains d && options.all (fun v => decide (d.abs ≤ v.abs)) &&
    decide (d < 1/2) && turn.wrap (a+d) == turn.wrap b

#guard (List.range 1681).all compareArc

-- Include singleton clips, irregular spacing and a tail held beyond the last key.
private def seek (n : Nat) : Bool := Id.run do
  let keys := (List.range 9).filter fun i => i == 0 || n.testBit (i-1)
  let anim : Animation Nat Rat := ⟨keys.map fun i => ⟨2*i,((i*i : Nat) : Rat)⟩⟩
  let some clip := anim.prepare 20 | return false
  let idx := clip.index
  let mix := fun a b r : Rat => a + (b-a)*r
  return (List.finRange clip.duration).reverse.all fun t =>
    idx.sample mix t == clip.sample mix t &&
    idx.sample (fun a _ _ => a) t == clip.sample (fun a _ _ => a) t

#guard (List.range 256).all seek

private def stacked : Bool := Id.run do
  let some clip := keys.prepare 4 | return false
  let a : Layer Bool := {
    clip,slot := ⟨2,22,by decide⟩,mode := .override,looping := true
    circular := fun j => if j then some {period := 4} else none }
  let b : Layer Bool := {
    clip,slot := ⟨3,13,by decide⟩,mode := .additive,looping := true
    cut := some 10,fade := ⟨4,1⟩,mask := id }
  let c : Layer Bool := {clip,slot := ⟨8,15,by decide⟩,mode := .override,sampling := .hold}
  return [[],[a,b,c],[c,b,a],[a,a,b,b]].all fun ls =>
    let playback := prepareLayers ls
    (List.range 25).all fun t =>
      let base := fun (j : Bool) => if j then (t : Rat) else -1
      [true,false].all fun j => playback.poseAt base t j == poseAt ls base t j

#guard stacked

end GamelibTest.Animation
