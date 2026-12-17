import Gamelib.Time.Routing.Search

open Gamelib
namespace RoutingStableTest

private abbrev Cue := Booking Unit Nat

private def long : Cue := ⟨(),0,⟨0,4,by decide⟩⟩
private def early : Cue := ⟨(),1,⟨0,2,by decide⟩⟩
private def late : Cue := ⟨(),2,⟨2,4,by decide⟩⟩
private def extra : Cue := ⟨(),3,⟨4,5,by decide⟩⟩

private def allowed (b : Cue) :=
  match b.task with
  | 1 => [false]
  | 2 => [true]
  | _ => [false,false,true]

private def unrestricted (_ : Cue) := [false,true]

private def weight (p : Nat × Bool) := if p.1 == 0 then 5 else 3

private def eligible (mask : Nat) (b : Cue) :=
  [false,true].filter fun c => mask.testBit (2*b.task+c.toNat)

private def assignments (mask : Nat) (xs : List Cue) :=
  (List.range 16).filter fun bits =>
    let channel := fun b : Cue => bits.testBit b.task
    xs.all (fun b => (eligible mask b).contains (channel b)) &&
    (List.range 5).all fun t =>
      [false,true].all fun c =>
        (xs.countP fun b => channel b == c && b.slot.start ≤ t && t < b.slot.stop) ≤ 1

private def agrees (result : Except (List Cue) (List (Cue × Bool)))
    (answer : Option (List (Cue × Bool))) (conflict : Option (List Cue)) :=
  let key := fun b : Cue => (b.task,b.slot.start,b.slot.stop)
  let entry := fun e : Cue × Bool => (key e.1,e.2)
  match result with
  | .ok pairs => conflict.isNone && answer.map (List.map entry) == some (pairs.map entry)
  | .error core => answer.isNone && conflict.map (List.map key) == some (core.map key)

private def prompts : List Cue :=
  [⟨(),0,Window.mk 0 1⟩,⟨(),1,Window.mk 0 2⟩,⟨(),2,Window.mk 1 3⟩,⟨(),3,Window.mk 2 3⟩]

private def prompt (b : Cue) := b.task % 3
#guard (Booking.routeChannels unrestricted prompts).isSome
#guard (Booking.routeStable unrestricted prompt prompts).isNone
#guard (Booking.stableConflict unrestricted prompt (extra :: prompts)).map List.length == some 4

private def stableCheck (code mask : Nat) :=
  let key := fun b : Cue => code / (3^b.task) % 3
  let solutions := (assignments mask prompts).filter fun bits =>
    prompts.all fun a => prompts.all fun b =>
      key a != key b || bits.testBit a.task == bits.testBit b.task
  let answer := Booking.routeStable (eligible mask) key prompts
  agrees (Booking.routeStableOrConflict (eligible mask) key prompts) answer
    (Booking.stableConflict (eligible mask) key prompts) &&
  match answer with
  | none => solutions.isEmpty
  | some pairs => solutions.any fun bits =>
      pairs.map Prod.snd == prompts.map (fun b : Cue => bits.testBit b.task)

#guard (List.range 81).all fun code => (List.range 256).all (stableCheck code)

#guard (Booking.auditRouting unrestricted [] []).ok
#guard !(Booking.auditRouting unrestricted [] [false]).ok
#guard (Booking.auditRouting allowed [early,late] [false,true]).ok
#guard Booking.auditRouting allowed [long,early,late] [true,true] ==
  ⟨3,2,[1],[(0,1)],[]⟩
#guard Booking.auditRouting unrestricted [long,long,long] [false,false,false,true] ==
  ⟨3,4,[],[(0,1),(0,2),(1,2)],[]⟩
#guard Booking.auditStable unrestricted prompt prompts [false,true,false,true] ==
  ⟨4,4,[],[],[(0,3)]⟩
#guard (Booking.auditStable unrestricted (fun _ => ()) [early,late,extra]
  [false,true,false]).moved == [(0,1),(1,2)]
#guard (Booking.auditStable unrestricted (fun _ => ()) [early,late,extra]
  [false,false,false]).ok

-- The four task IDs coincide with their original indices. Check every
-- diagnostic against direct per-tick occupancy, including truncated input.
private def compareReport (mask bits n : Nat) :=
  let legal := eligible mask
  let slot := fun b : Cue => bits.testBit b.task
  let supplied := (List.range n).map bits.testBit
  let prefixRows := prompts.take n
  let invalid := (prefixRows.filter fun b => !(legal b).contains (slot b)).map Booking.task
  let pairs := prefixRows.flatMap fun a =>
    (prefixRows.filter fun b => a.task < b.task).map fun b => (a,b)
  let indices := fun p : Cue × Cue => (p.1.task,p.2.task)
  let overlap := (pairs.filter fun (a,b) => slot a == slot b &&
    (List.range 3).any fun t => a.slot.active t && b.slot.active t).map indices
  let moves := (pairs.filter fun (a,b) =>
    prompt a == prompt b && slot a != slot b).map indices
  let basic := Booking.auditRouting legal prompts supplied
  let stable := Booking.auditStable legal prompt prompts supplied
  Booking.checkRouting legal prompts supplied == basic.ok &&
    Booking.checkStable legal prompt prompts supplied == stable.ok &&
    basic == ⟨4,n,invalid,overlap,[]⟩ && stable == ⟨4,n,invalid,overlap,moves⟩ &&
    basic.ok == (n == 4 && invalid.isEmpty && overlap.isEmpty) &&
    stable.ok == (basic.ok && moves.isEmpty)

#guard (List.range 256).all fun mask => (List.range 16).all fun bits =>
  (List.range 6).all (compareReport mask bits)

private def draft := [false,true,true,true]
private def sequenceRows : List Cue :=
  [⟨(),0,Window.mk 0 1⟩,⟨(),1,Window.mk 0 2⟩,⟨(),2,Window.mk 2 3⟩,⟨(),3,Window.mk 3 4⟩]

-- The first and last rows share a key. Changing the last one is cheaper.
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [] draft with
  | .assigned ps changes total =>
    ps.map Prod.snd == [false,true,true,false] && changes == [(3,true)] && total == 3
  | _ => false
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [] draft 2).isNone
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [] draft 3).map
  Prod.snd == some 3
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [(3,true)] draft with
  | .assigned ps changes total =>
    ps.map Prod.snd == [true,false,true,true] && changes == [(0,false),(1,true)] && total == 8
  | _ => false
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [(3,true),(0,false)] [] with
  | .impossible => true
  | _ => false
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [] (draft ++ [true]) with
  | .invalidRow p => p == (4,true)
  | _ => false
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [(4,true)] [] 99).isNone
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [] [false] 0).isSome
#guard (Booking.repairStableWithin unrestricted prompt weight [] [] [] 0).isSome

private def checkRepair (mask : Nat) :=
  let legal := eligible mask
  let stable := (assignments mask sequenceRows).filter fun b => b.testBit 0 == b.testBit 3
  (List.range 32).all fun bits =>
    let fixed := [(2,bits.testBit 4)]
    let slots := (List.range 4).map bits.testBit
    let valid := (stable.filter fun b => b.testBit 2 == bits.testBit 4).map fun b =>
      (List.range 4).map b.testBit
    let changed := fun cs : List Bool => (List.range 4).filterMap fun i =>
      if cs[i]? != slots[i]? then some (i,bits.testBit i) else none
    let price := fun cs => ((changed cs).map weight).sum
    let best := fun cs n => valid.contains cs && price cs == n && valid.all fun v => n ≤ price v
    let budget := bits % 15
    let bounded := match Booking.repairStableWithin legal prompt weight sequenceRows fixed slots budget with
      | none => valid.all fun cs => budget < price cs
      | some (ps,n) => n ≤ budget && best (ps.map Prod.snd) n
    bounded && match Booking.repairStable legal prompt weight sequenceRows fixed slots with
      | .invalidRow _ => false
      | .impossible => valid.isEmpty
      | .assigned ps edits n =>
        let cs := ps.map Prod.snd
        best cs n && edits == changed cs && (Booking.auditStable legal prompt sequenceRows cs).ok

#guard (List.range 256).all checkRepair

private def locks := [(0,false),(2,true),(3,true)]

#guard match Booking.routeStablePinned unrestricted prompt sequenceRows locks with
  | .conflict core => core == [(0,false),(3,true)]
  | _ => false
#guard match Booking.routeStablePinned unrestricted prompt prompts [] with
  | .impossible => true
  | _ => false
#guard match Booking.routeStablePinned unrestricted prompt sequenceRows [(4,true)] with
  | .invalidRow p => p == (4,true)
  | _ => false
#guard match Booking.routeStablePinned unrestricted prompt sequenceRows [(3,true),(3,true)] with
  | .assigned ps => (ps.map Prod.snd)[0]? == some true
  | _ => false

#guard Booking.stableOptions unrestricted prompt sequenceRows locks 3 == some []
#guard Booking.stableOptions unrestricted prompt sequenceRows (locks.eraseIdx 2) 3 == some [false]
#guard Booking.stableOptions unrestricted prompt sequenceRows (locks.eraseIdx 0) 1 == some [false]
#guard Booking.stableOptions unrestricted prompt sequenceRows [(4,true)] 0 == some []
#guard Booking.stableOptions unrestricted prompt sequenceRows [] 4 == none
#guard Booking.stableOptions (fun _ => [true,true,false]) prompt sequenceRows [] 0 ==
  some [true,false]

-- Compare every row's choices with all ordinary and stable assignments satisfying the pins.
private def checkStablePins (mask : Nat) :=
  let legal := eligible mask
  let all := assignments mask sequenceRows
  let stable := all.filter fun b => b.testBit 0 == b.testBit 3
  let works := fun (pins : List (Nat × Bool)) (b : Nat) =>
    pins.all fun p => b.testBit p.1 == p.2
  (List.range 16).all fun bits =>
    let fixed := [(0,bits.testBit 0),(3,bits.testBit 1)] ++
      (if bits.testBit 2 then [(2,bits.testBit 3)] else [(1,bits.testBit 3)])
    let ordinary := all.filter (works fixed)
    let feasible := stable.filter (works fixed)
    let options := (List.range 4).all fun i =>
      Booking.channelOptionsWith legal sequenceRows fixed i ==
        some ([false,true].filter fun c => ordinary.any fun b => b.testBit i == c) &&
      Booking.stableOptions legal prompt sequenceRows fixed i ==
        some ([false,true].filter fun c => feasible.any fun b => b.testBit i == c)
    options && match Booking.routeStablePinned legal prompt sequenceRows fixed with
      | .invalidRow _ => false
      | .impossible => stable.isEmpty
      | .assigned ps => feasible.any fun b =>
        ps.map Prod.snd == (List.range 4).map b.testBit
      | .conflict core =>
        !core.isEmpty && core.all fixed.contains && !(stable.any (works core)) &&
          core.all fun p => stable.any (works (core.erase p))

#guard (List.range 256).all checkStablePins

end RoutingStableTest
