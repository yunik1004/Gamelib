import Gamelib.Simulation.Checked
namespace GamelibTest.CheckedReplay
open Gamelib

inductive Refusal where
  | unchanged | entryCost | inactive | insufficient
  deriving DecidableEq

def shop : Gamelib.System Nat Nat String :=
  ⟨0, fun n price => if price ≤ n then some ⟨n-price,["spent"]⟩ else none⟩

def switchMode (old target : Bool) (n : Nat) :
    Except Refusal (Change Nat String) :=
  if old == target then .error .unchanged
  else if !target then .ok ⟨n,[]⟩
  else if n < 3 then .error .entryCost
  else .ok ⟨n-3,["entered"]⟩

def rules := shop.modeRules false switchMode .insufficient
  (fun active _ _ => if active then .ok () else .error .inactive)

def clock : Gamelib.System.Clock (Bool × Nat) :=
  .byMode fun active => .byTick (· + (if active then 2 else 1))

def path : Timeline Nat (Bool ⊕ Nat) :=
  [⟨2,.inl true⟩, ⟨3,.inl true⟩, ⟨3,.inr 1⟩, ⟨4,.inr 1⟩]

#guard ((rules.reporting.clockedRecording clock).resume path).toOption.any fun r =>
  r.latest.state == (true,1) &&
  r.latest.signals == [⟨2,.inl .entryCost⟩, ⟨3,.inr "entered"⟩,
    ⟨3,.inl .insufficient⟩, ⟨4,.inr "spent"⟩]

#guard match (rules.strict.clockedRecording clock).resume (path.drop 1) with
  | .error stop => stop == ⟨1,⟨3,.inr 1⟩,.rejected⟩
  | _ => false

#guard ((rules.reporting.clockedRecording clock).resume path).toOption.any fun r =>
  (r.fork? 2).any fun fork =>
    match fork.resume [⟨1,.inl false⟩], fork.resume [⟨2,.inr 9⟩,⟨2,.inl false⟩] with
    | .error stop, .ok branch =>
      stop == ⟨1,⟨1,.inl false⟩,.rewind 2⟩ &&
      branch.latest.state == (false,2) &&
      branch.latest.signals == [⟨2,.inl .entryCost⟩,⟨2,.inl .inactive⟩,⟨2,.inl .unchanged⟩]
    | _, _ => false

#guard (List.range 10).all fun enter =>
  (List.range 10).all fun duration =>
    let leave := enter + duration
    let inputs := [⟨enter,.inl true⟩,⟨leave,.inl false⟩]
    ((rules.reporting.clockedRecording clock).resume inputs).toOption.any fun r =>
      let expected := if enter < 3 then leave else enter - 3 + 2 * duration
      r.latest.state == (false,expected) && r.latest.count == 2

def start := rules.strict.clockedRecording clock

#guard match rules.diagnose start (path.drop 1) with
  | .ok _ => false
  | .error f =>
    f.stop.index == 1 && f.cause == .refused (true,0) .insufficient &&
    (f.prefixLog.resume f.rest).toOption.any fun done =>
      done.latest.state == (true,1) &&
      done.latest.signals == [⟨3,"entered"⟩, ⟨4,"spent"⟩]

-- Resume from a prior chunk and replace a purchase after two idle ticks.
#guard (start.resume [⟨3,.inl true⟩]).toOption.any fun prior =>
  match rules.diagnose prior [⟨3,.inr 0⟩,⟨5,.inr 5⟩,⟨5,.inl false⟩] with
  | .ok _ => false
  | .error f =>
    f.stop.index == 2 && f.prefixLog.latest.tick == 3 &&
    f.cause == .refused (true,4) .insufficient &&
    (rules.diagnose f.prefixLog (⟨5,.inr 3⟩ :: f.rest)).toOption.any fun done =>
      done.latest.state == (false,1) && done.latest.count == 4

#guard match rules.diagnose start [⟨3,.inl true⟩,⟨2,.inr 9⟩,⟨4,.inr 2⟩] with
  | .ok _ => false
  | .error f => f.cause == .rewind && f.stop == ⟨1,⟨2,.inr 9⟩,.rewind 3⟩ &&
    f.rest == [⟨4,.inr 2⟩]

#guard let batch := List.replicate 50000 (Timed.mk 3 (Sum.inr 0 : Bool ⊕ Nat))
  match rules.diagnose start (⟨3,.inl true⟩ :: batch ++ [⟨3,.inr 1⟩]) with
  | .ok _ => false
  | .error f => f.stop.index == 50001 && f.rest.isEmpty

def orders : Timeline Nat (Bool ⊕ Nat) :=
  [⟨3,.inl true⟩, ⟨5,.inr 5⟩, ⟨5,.inr 2⟩]

#guard match rules.diagnose start orders with
  | .ok _ => false
  | .error f =>
    let edits := [[⟨5,.inr 3⟩], [], [⟨5,.inr 1⟩], [⟨5,.inr 2⟩]]
    (f.repair? edits (fun r => r.latest.state.2 ≤ 1)).any fun (edit,done) =>
      edit == [⟨5,.inr 1⟩] && done.latest.state == (true,1)

#guard match rules.diagnose start orders with
  | .ok _ => false
  | .error f =>
    (f.repair? []).isNone && (f.repair? [[⟨5,.inr 3⟩], [⟨6,.inr 1⟩]]).isNone &&
    (f.repair? [[]] (fun r => r.latest.state.2 == 0)).isNone &&
    (f.repair? [[], [⟨5,.inr 0⟩]]).any (fun (edit,_) => edit.isEmpty) &&
    (f.retry [⟨4,.inr 1⟩,⟨5,.inr 1⟩]).toOption.any fun done =>
      done.latest.count == 4 && done.latest.state == (true,0)

-- Compare both outcomes with full replay, including the next untouched tail.
#guard match rules.diagnose start orders with
  | .ok _ => false
  | .error f =>
    (List.range 9).all fun t =>
      (List.range 12).all fun price =>
        let edit := [Timed.mk t (Sum.inr price : Bool ⊕ Nat)]
        match f.retry edit, rules.diagnose start (orders.take 1 ++ edit ++ orders.drop 2) with
        | .ok a, .ok b => a.latest.state == b.latest.state &&
          a.latest.inputs == b.latest.inputs && a.latest.signals == b.latest.signals
        | .error a, .error b => a.stop == b.stop && a.cause == b.cause &&
          a.rest == b.rest && a.prefixLog.latest.inputs == b.prefixLog.latest.inputs
        | _, _ => false

#guard match rules.diagnose start [⟨3,.inl true⟩,⟨1,.inr 1⟩,⟨4,.inr 1⟩] with
  | .ok _ => false
  | .error f =>
    (f.repair? [[⟨2,.inr 1⟩],[⟨4,.inr 1⟩]]).any fun (_,done) =>
      done.latest.state == (true,0)

end GamelibTest.CheckedReplay
