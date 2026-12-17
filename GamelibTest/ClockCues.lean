import Gamelib.Simulation.ClockCues

namespace GamelibTest.ClockCues
open Gamelib Gamelib.System

private def pool : Recharge := ⟨2,3,by decide⟩

private def use : Gamelib.System (Nat × pool.State) Nat String :=
  ⟨(0,pool.full),fun s delay => (s.2.spend? 1).map fun p => ⟨(delay,p),["use"]⟩⟩

private def clock := Clock.countdown.pair (Clock.recharge pool)
private def warning := Clock.Cues.remaining 1 "warning"
private def timer := (warning.append warning).append (.remaining 0 "expired")
private def combined := timer.pair ((Clock.Cues.restored pool).map (fun _ => "ready"))

#guard ((use.clockedRecording clock).resume [⟨0,3⟩,⟨3,1⟩]).toOption.any fun r =>
  let read := r.readCues combined
  read 0 (10^12) == [⟨0,.inr "use"⟩,⟨2,.inl "warning"⟩,⟨2,.inl "warning"⟩,
    ⟨3,.inl "expired"⟩,⟨3,.inl "ready"⟩,⟨3,.inr "use"⟩,
    ⟨4,.inl "expired"⟩,⟨6,.inl "ready"⟩] &&
  (r.fork? 2).any fun branch =>
    branch.readCues combined 3 9 == [⟨3,.inl "expired"⟩,⟨3,.inl "ready"⟩]

private def tuning : Tuning := ⟨"energy","points",0,3,6⟩
private def levelGame : Gamelib.System tuning.Level Unit Unit :=
  ⟨tuning.initialLevel (by decide),fun _ _ => some ⟨tuning.initialLevel (by decide),[]⟩⟩

private def crossing (rate : Rat) (threshold : Tuning.Threshold) :=
  Clock.Cues.reached tuning rate threshold "crossed"

#guard let r := levelGame.clockedRecording (.level tuning (2/3))
  r.readCues (crossing (2/3) (.atLeast (9/2))) 0 (10^12) == [⟨3,.inl "crossed"⟩] &&
  r.readCues (crossing (2/3) (.atLeast 7)) 0 (10^12) == [] &&
  r.readCues (crossing (2/3) (.atMost 4)) 0 (10^12) == []

#guard let r := levelGame.clockedRecording (.level tuning (-1/2))
  r.readCues (crossing (-1/2) (.atMost 0)) 0 (10^12) == [⟨6,.inl "crossed"⟩]

#guard ([-3/2,-1/3,0,1/3,3/2] : List Rat).all fun rate =>
  ((levelGame.clockedRecording (.level tuning rate)).resume [⟨5,()⟩,⟨8,()⟩]).toOption.any fun r =>
    let reader := r.prepare
    (List.range 9).all fun n =>
      let v := (n : Rat)-1
      let cues := (crossing rate (.atLeast v)).append (crossing rate (.atMost v))
      let read := reader.readCues cues
      let dense := r.signalReader cues.observe
      (List.range 15).all fun t => read t (t+8) == dense t (t+8)

private def parallel (p : Recharge) : Gamelib.System (Recharge.Parallel p) Nat Nat :=
  ⟨p.parallelFull,fun s amount => (s.spend? amount).map fun after => ⟨after,[amount]⟩⟩

private def start (p : Recharge) := (parallel p).clockedRecording (.parallelRecharge p)

#guard match (start pool).resume [⟨0,2⟩,⟨2,1⟩] with
  | .error stop => stop.index == 1 && stop.reason == .rejected
  | _ => false

#guard ((start pool).resume [⟨0,1⟩,⟨0,1⟩,⟨3,2⟩]).toOption.any fun r =>
  r.readCues (.parallelRestored pool) 0 (10^12) ==
    [⟨0,.inr 1⟩,⟨0,.inr 1⟩,⟨3,.inl 2⟩,⟨3,.inr 2⟩,⟨6,.inl 2⟩]

-- Count unexpired uses directly from the input list before and after each tick.
private def checkParallel (p : Recharge) (xs : Timeline Nat Nat) : Bool :=
  ((start p).resume xs).toOption.any fun r =>
    let expected := (List.range 16).flatMap fun t =>
      let pending := xs.filter fun x => x.atTime < t && t < x.atTime + p.period
      let free := p.capacity - (pending.map Timed.event).sum
      let due := xs.any fun x => x.event > 0 && x.atTime + p.period == t
      let actions := (xs.filter (·.atTime == t)).map fun x => Timed.mk t (Sum.inr x.event)
      if due then Timed.mk t (Sum.inl free) :: actions else actions
    r.readCues (.parallelRestored p) 0 16 == expected

#guard (List.range 5).all fun i =>
  let p : Recharge := ⟨6,i+1,by omega⟩
  (List.range 6).all fun gap =>
    (List.range 6).all fun later =>
      (List.range 27).all fun n =>
        checkParallel p [⟨0,n%3⟩,⟨gap,n/3%3⟩,⟨gap+later,n/9⟩]

private def rates := Clock.level tuning
private def variableLevel := (levelGame.withModes (1/2 : Rat)).clockedRecording (.byMode rates)
private def high := Clock.Cues.byMode rates (fun r => crossing r (.atLeast 4))

-- Reach the threshold before switching to drain, then cross it again after a hold.
#guard (variableLevel.resume [⟨2,.inl (-1/2)⟩,⟨4,.inl 0⟩,⟨8,.inl (2/3)⟩]).toOption.any fun r =>
  r.readCues high 0 (10^12) == [⟨2,.inl "crossed"⟩,⟨10,.inl "crossed"⟩] &&
  (r.state? 9).any (fun s => s.2.val == 11/3) &&
  (r.fork? 5).any fun branch =>
    branch.readCues high 0 (10^12) == [⟨2,.inl "crossed"⟩] &&
    (branch.state? (10^12)).any (fun s => s.2.val == 3)

-- Compare with independent signed one-tick arithmetic, including simultaneous changes.
private def checkRates (a b : Nat) (x y : Rat) : Bool :=
  (variableLevel.resume [⟨a,.inl x⟩,⟨a+b,.inl y⟩]).toOption.any fun r =>
    let (_,expected) := (List.range 16).foldl (fun (level,events) t =>
      let rate := if t < a then 1/2 else if t < a+b then x else y
      let next := max 0 (min 6 (level+rate))
      (next,if level < 4 && 4 ≤ next then Timed.mk (t+1) (Sum.inl "crossed") :: events
        else events)) ((3 : Rat),[])
    r.readCues high 0 17 == expected.reverse

#guard let options : List Rat := [-2,-1/3,0,1/2,3]
  options.all fun x => options.all fun y =>
    (List.range 7).all fun a => (List.range 7).all fun b => checkRates a b x y

private def reset : Gamelib.System Nat Nat String :=
  ⟨4,fun _ n => if n == 0 then none else some ⟨n,["reset"]⟩⟩

private def pausing := (reset.withModes false).clockedRecording Clock.countdown.pausable
private def expiry := (Clock.Cues.remaining 0 "expired").pausable

#guard (pausing.resume [⟨2,.inl true⟩,⟨10^12,.inl false⟩]).toOption.any fun r =>
  r.readCues expiry 0 (10^12+3) == [⟨10^12+2,.inl "expired"⟩] &&
  r.state? (10^12-1) == some (true,2)

#guard (pausing.resume [⟨4,.inl true⟩,⟨5,.inr 2⟩,⟨8,.inl false⟩]).toOption.any fun r =>
  r.readCues expiry 0 12 == [⟨4,.inl "expired"⟩,⟨5,.inr "reset"⟩,⟨10,.inl "expired"⟩]

#guard match pausing.resume [⟨2,.inl true⟩,⟨3,.inr 0⟩] with
  | .error stop => stop.index == 1 && stop.reason == .rejected
  | _ => false

#guard ((use.clockedRecording clock).prepare.resume [⟨0,3⟩]).toOption.any fun ⟨_,first⟩ =>
  (first.resume [⟨3,1⟩]).toOption.any fun ⟨_,updated⟩ =>
    first.readCues combined 3 5 == [⟨3,.inl "expired"⟩,⟨3,.inl "ready"⟩] &&
    updated.readCues combined 3 5 ==
      [⟨3,.inl "expired"⟩,⟨3,.inl "ready"⟩,⟨3,.inr "use"⟩,⟨4,.inl "expired"⟩]

end GamelibTest.ClockCues
