import Gamelib.Time.MixBalance

open Gamelib VoicePool GainMix

private def w : Window := ⟨0,12,by decide⟩
private def speech : Voice Bool := ⟨0,true,w⟩
private def music : Voice Bool := ⟨1,false,w⟩
private def fade (v : Voice Bool) : Fade := if v.task then {} else ⟨6,6⟩
private def level (s : Rat) (v : Voice Bool) := if v.task then 1 else s
private def rule (_ : Rat) : Balance := {ratio := 2}
private def check := firstDeficit fade [(speech,12)] [(music,12)] level

#guard check 1 [] rule w == some 4
#guard deficit fade [(speech,12)] [(music,12)] level rule 1 4 == 1/3
#guard check (1/2) [] rule w == none
#guard check 1 [⟨4,1/2⟩,⟨8,1⟩] rule w == some 8
#guard check 1 [⟨4,1/2⟩,⟨9,1⟩] rule w == none
#guard check 1 [] rule ⟨9,12,by decide⟩ == none
#guard firstDeficit fade [(speech,5)] [] level 1 [] (fun _ => {floor := 1/2}) w == some 5
#guard firstDeficit fade [] [] level 0 [] rule w == none
#guard firstDeficit fade [(speech,12)] [(music,6),(music,6)] level (1/2) [] rule w == some 4

private def compare (a b : Nat) :=
  let curve := fun (v : Voice Bool) => if v.task then Fade.mk a b else Fade.mk b a
  let fg := [(speech,11),({speech with slot := ⟨1,9,by decide⟩},6)]
  let bg := [(music,12),({music with slot := ⟨4,10,by decide⟩},5)]
  let changes : Timeline Nat Rat := [⟨8,3/4⟩,⟨5,1⟩,⟨5,2/3⟩]
  let policy := fun s : Rat => Balance.mk (1+s) (s/4)
  let start : Rat := 1/2
  (List.range 11).attach.all fun i =>
    let n := i.val
    have hn := List.mem_range.mp i.property
    let query : Window := ⟨n,12,by omega⟩
    firstDeficit curve fg bg level start changes policy query ==
      (List.range' n (12-n)).find? fun t =>
        0 < deficit curve fg bg level policy (Timed.valueAt start changes t) t

#guard (List.range 15).all fun a => (List.range 15).all (compare a)

private def long : Window := ⟨0,10^12,by decide⟩
#guard firstDeficit (fun v => if v.task then {} else ⟨10^12,0⟩)
  [({speech with slot := long},10^12)] [({music with slot := long},10^12)]
  level 1 [] rule long == some (5*10^11+1)

private def rangeOf (r : Except (Nat × Nat) (Interval Rat)) :=
  r.toOption.map fun x => (x.first,x.last)

private def fit := backgroundRange fade [(speech,12)] [(music,12)] level
#guard rangeOf (fit 1 [] rule w) == some (0,1/2)
#guard rangeOf (fit 1 [] (fun _ => ⟨2,1/3⟩) w) == some (0,1/3)
#guard rangeOf (fit 1 [⟨3,1/2⟩,⟨9,1⟩] rule w) == some (0,1)
#guard rangeOf (backgroundRange fade [(speech,12)] [] level 1 [] rule w) == some (0,1)
#guard (backgroundRange fade [(speech,5)] [] level 1 [] (fun _ => ⟨1,1/2⟩) w).toOption.isNone
#guard rangeOf (backgroundRange (fun _ => {}) [(speech,12)] [(music,12)] level 1
  [⟨6,2⟩] (fun s => if s == 1 then ⟨-1,4/3⟩ else ⟨1,0⟩) w) == some (1/3,1/2)

private def conflict := backgroundRange (fun _ => {}) [(speech,12)] [(music,12)] level 1
  [⟨6,2⟩] (fun s => if s == 1 then ⟨-1,5/3⟩ else ⟨1,0⟩) w
#guard match conflict with
  | .error (a,b) => a < 6 && 6 ≤ b
  | .ok _ => false

private def compareRange (a b : Nat) :=
  let curve := fun (v : Voice Bool) => if v.task then Fade.mk a b else Fade.mk b a
  let fg := [(speech,11)]
  let bg := [(music,12)]
  let history : Timeline Nat Rat := [⟨5,2/3⟩,⟨8,3/4⟩]
  let query : Window := ⟨2,11,by decide⟩
  let result := rangeOf (backgroundRange curve fg bg level 1 history rule query)
  (List.range 13).all fun n =>
    let k := (n : Rat)/12
    let actual := result.any fun (lo,hi) => lo ≤ k && k ≤ hi
    let expected := (List.range' 2 9).all fun t =>
      let state := Timed.valueAt 1 history t
      2 * total bg curve (fun v => level state v * k) t ≤ total fg curve (level state) t
    actual == expected

#guard (List.range 14).all fun a => (List.range 14).all (compareRange a)
#guard rangeOf (backgroundRange (fun v => if v.task then {} else ⟨10^12,0⟩)
  [({speech with slot := long},10^12)] [({music with slot := long},10^12)]
  level 1 [] rule long) == some (0,10^12 / (2*(10^12-1) : Rat))

#guard backgroundSlider fade [(speech,12)] [(music,12)] level 1 [] rule w 9 == .positions 0 4
#guard backgroundSlider fade [(speech,12)] [(music,12)] level 1 [] rule w 0 == .positions 0 0
#guard match backgroundSlider fade [(speech,5)] [] level 1 [] (fun _ => ⟨1,1/2⟩) w 8 with
  | .conflict _ b => b ≥ 5
  | _ => false

private def narrow := backgroundSlider (fun _ => {}) [(speech,12)] [(music,12)] level 1
  [⟨6,3⟩] (fun s => if s == 1 then ⟨-1,4/3⟩ else ⟨1,0⟩) w
#guard narrow 10 == .between (1/3) (1/3)
#guard narrow 12 == .positions 4 4
#guard narrow 0 == .between (1/3) (1/3)
