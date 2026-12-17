import Gamelib.Verification.Save

namespace GamelibTest.Save
open Gamelib

private def game : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a => if s + a ≤ 3 then some ⟨s+a,[]⟩ else none⟩
private def allStates (_ : Nat) := true
private def checkpoint (s : Nat) := s > 0 |> decide
private def lossy : SaveCodec Nat Nat := ⟨(· % 2),some⟩
private def exactSave : SaveCodec Nat Nat := ⟨(· + 1),fun x => if x == 0 then none else some (x-1)⟩
private def unreadable : SaveCodec Nat Nat := ⟨id,fun _ => none⟩

#guard lossy.diagnose 2 == some (.changed 0 0)
#guard unreadable.diagnose 1 == some (.unreadable 1)
#guard unreadable.findLoss game allStates [] 0 == .found []
#guard unreadable.findLoss game checkpoint [1] 1 == .found [1]
#guard lossy.findLoss game allStates [1] 1 == .cutoff
#guard lossy.findLoss game allStates [1] 2 == .found [1,1]
#guard lossy.findLoss game checkpoint [2] 1 == .found [2]
#guard exactSave.findLoss game allStates [0,1,2,3] 1 == .unreachable
#guard lossy.findCollision game allStates [1] 1 == .cutoff
#guard lossy.findCollision game allStates [1] 2 == .found [1,1] []
#guard lossy.findCollision game checkpoint [1] 3 == .cutoff
#guard lossy.findCollision game checkpoint [1] 4 == .found [1,1,1] [1]
#guard lossy.findCollision game checkpoint [2] 2 == .unreachable
#guard unreadable.findCollision game allStates [1] 6 == .unreachable
#guard exactSave.findCollision game allStates [0,1,2,3] 2 == .unreachable

example : exactSave.Lossless game allStates := by
  apply exactSave.lossless_of_unreachable game allStates (actions := [0,1,2,3]) (limit := 1)
  · native_decide
  · intro s _ a out step
    simp [game] at step
    simp
    omega

private def update : Migration Nat Nat Unit Nat Nat Unit :=
  ⟨fun s => if s < 3 then some (s+1) else none,fun a => [a],fun e => [e],fun s t => t == s+1⟩
#guard update.convertSave exactSave exactSave 0 == none
#guard update.convertSave exactSave exactSave 4 == none
#guard update.convertSave exactSave exactSave 2 == some 3

private def graph (mask : Nat) : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a => if mask.testBit (3*s+a) then some ⟨a,[]⟩ else none⟩

-- A shortest route to any individual state in these graphs has at most two inputs.
private def paths : List (List Nat) :=
  [[]] ++ [0,1,2].flatMap fun x => [[x],[x,0],[x,1],[x,2]]

private def agrees (mask bits : Nat) : Bool :=
  let g := graph mask
  let save : SaveCodec Nat Bool := ⟨bits.testBit,fun b => some b.toNat⟩
  let clash := fun xs ys =>
    match g.endpoint 0 xs, g.endpoint 0 ys with
    | some x, some y => x != y && save.encode x == save.encode y
    | _,_ => false
  let lengths := paths.flatMap fun xs =>
    paths.filterMap fun ys => if clash xs ys then some (xs.length + ys.length) else none
  let correct := fun (limit : Nat) (result : SaveCodec.CollisionResult Nat) =>
    match result with
    | .found xs ys => clash xs ys && lengths.min? == some (xs.length + ys.length) &&
      xs.length + ys.length ≤ limit
    | .unreachable => lengths.isEmpty
    | .cutoff => limit < 4 && lengths.all (limit < ·)
    | .invalidCertificate => false
  (List.range 5).all fun limit =>
    correct limit (save.findCollision g allStates [0,1,2] limit) &&
    correct limit (save.findCollisionIndexed g allStates [0,1,2] limit)

example : ((List.range 512).all fun g => (List.range 8).all (agrees g)) = true := by
  native_decide

-- The individual graph is closed at depth three, but the shortest pair needs four inputs.
#guard lossy.findCollisionIndexed game checkpoint [1] 3 == .cutoff
#guard match lossy.findCollisionIndexed game checkpoint [1] 4 with
  | .found xs ys => xs.length + ys.length == 4
  | _ => false
#guard exactSave.findCollisionIndexed game allStates [1] 3 == .unreachable
#guard exactSave.findCollisionIndexed game allStates [1] 2 == .cutoff
#guard lossy.findCollisionIndexed game allStates [] 0 == .unreachable

private def chain : Gamelib.System Nat Unit Unit :=
  ⟨0,fun s _ => if s < 10000 then some ⟨s+1,[]⟩ else none⟩
private def wrapAround : SaveCodec Nat Nat := ⟨(· % 10000),some⟩

example : exactSave.findCollisionIndexed chain allStates [()] 10000 = .unreachable := by
  native_decide

private def distantCollision : Bool :=
  match wrapAround.findCollisionIndexed chain allStates [()] 10000 with
  | .found xs ys => xs.length + ys.length == 10000 && (xs.isEmpty || ys.isEmpty)
  | _ => false

example : distantCollision = true := by native_decide

private def ignoreCache : Observation Nat Unit Unit Unit :=
  ⟨fun _ => (),fun e => [e]⟩
private def clearCache : SaveCodec Nat Unit := ⟨fun _ => (),fun _ => some 0⟩
private def ticking : Gamelib.System Nat Unit Unit :=
  ⟨0,fun n _ => some ⟨(n+1)%3,[]⟩⟩
#guard clearCache.findLoss ticking allStates [()] 1 == .found [()]
#guard clearCache.findDrift ticking allStates ignoreCache [()] 9 == .unreachable
#guard unreadable.findDrift ticking allStates ignoreCache [] 1 == .found [.reload]
#guard unreadable.findDrift ticking checkpoint ignoreCache [] 1 == .unreachable

private def delayed : Gamelib.System Nat Unit Unit :=
  ⟨0,fun n _ => some ⟨(n+1)%3,if n == 2 then [()] else []⟩⟩
#guard clearCache.findDrift delayed checkpoint ignoreCache [()] 3 ==
  .found [.input (),.reload,.reload]
#guard clearCache.findDrift delayed allStates ignoreCache [()] 3 == .cutoff
#guard match clearCache.findDrift delayed allStates ignoreCache [()] 4 with
  | .found path => path.length == 4 && path.contains .reload
  | _ => false

private def creeping : SaveCodec Nat Nat := ⟨id,fun n => some (min 2 (n+1))⟩
private def visible : Observation Nat Unit Bool Unit :=
  ⟨(· == 2),fun e => [e]⟩
#guard creeping.findDrift ticking allStates visible [] 2 == .found [.reload,.reload]

#guard unreadable.firstLoss game allStates [.reload] == some ⟨1,0,.unreadable 0⟩
#guard (unreadable.firstLoss game checkpoint [.reload,.input 1,.reload]).isNone
#guard (unreadable.firstLoss game allStates [.input 4,.reload]).isNone
#guard lossy.firstLoss game allStates [.input 1,.reload,.input 2,.reload,.reload] ==
  some ⟨4,3,.changed 1 1⟩
#guard creeping.firstLoss ticking allStates [.reload,.reload] == some ⟨1,0,.changed 0 1⟩
#guard clearCache.firstLoss delayed allStates [.input (),.reload,.input (),.input ()] ==
  some ⟨2,1,.changed () 0⟩
#guard (exactSave.firstLoss ticking allStates (List.replicate 10000 .reload)).isNone

#guard lossy.inspectReloads game checkpoint [] == .passed 0
#guard lossy.inspectReloads game checkpoint [.reload,.input 2,.reload] == .rejected 0 0 .reload
#guard lossy.inspectReloads game checkpoint [.input 1,.input 3,.reload] == .rejected 1 1 (.input 3)
#guard unreadable.inspectReloads game allStates [.reload] == .failed 0 0 .reload 0 [] (.unreadable 0)
#guard lossy.inspectReloads game allStates [.input 2,.reload,.input 4] ==
  .failed 1 2 .reload 2 [] (.changed 0 0)
#guard exactSave.inspectReloads ticking allStates (List.replicate 10000 .reload) == .passed 0

-- Replay every prefix independently. Stop when the reference rejects an input
-- or when the codec produces a different result at a permitted reload.
private def expected (codec : SaveCodec Nat Nat) (permit : Nat → Bool)
    (xs : List (SaveCodec.Command Nat)) :
    ReplayReport Nat (SaveCodec.Command Nat) Unit (SaveCodec.Issue Nat Nat) := Id.run do
  let ref := SaveCodec.reference game permit
  let actual := codec.withReload game permit
  let mut state := game.initial
  for i in [:xs.length] do
    let prefixLog := xs.take (i+1)
    let some next := ref.endpoint game.initial prefixLog
      | return .rejected i state (xs[i]?.getD .reload)
    let data := codec.encode state
    match actual.endpoint game.initial prefixLog with
    | none => return .failed i state .reload state [] (.unreadable data)
    | some t =>
      if t != next then return .failed i state .reload state [] (.changed data t)
    state := next
  return .passed state

-- Compare the save report with the first difference in the complete state trace.
private def logs : Nat → List (List (SaveCodec.Command Nat))
  | 0 => [[]]
  | n+1 => (logs n).flatMap fun xs => [.reload :: xs,.input 1 :: xs,.input 2 :: xs]

private def matchesTrace (codec : SaveCodec Nat Nat) (permit : Nat → Bool) : Bool :=
  let view : Observation Nat Unit Nat Unit := ⟨id,fun e => [e]⟩
  (logs 7).all fun xs =>
    let d := view.diagnose view (SaveCodec.reference game permit) (codec.withReload game permit) xs
    codec.inspectReloads game permit xs == expected codec permit xs &&
    d.map Observation.Difference.index ==
      (codec.firstLoss game permit xs).map SaveCodec.ReloadLoss.index

example : ([exactSave,lossy,unreadable,creeping].all fun codec =>
    matchesTrace codec allStates && matchesTrace codec checkpoint) = true := by
  native_decide

-- Repair the first unreadable reload and stop at the next one.
private def longRepair : Bool :=
  let commands := List.replicate 100000 (SaveCodec.Command.input ()) ++
    [.reload, .input (), .reload, .input ()]
  let counter : Gamelib.System Nat Unit Nat := ⟨0, fun s _ => some ⟨s + 1, [s]⟩⟩
  let view : Observation Nat Nat Nat Nat := ⟨id, List.singleton⟩
  let (_, rows) := unreadable.repairRecord counter allStates view (· == 100001) commands
  rows.length == 100002 && rows.drop 100000 == [(100000, []), (100001, [100000])]

#guard longRepair

-- Each candidate replay reaches a visible difference before the long suffix.
private def lateMismatch : Bool :=
  let drifting : SaveCodec Nat Nat := ⟨Nat.succ, some⟩
  let counter : Gamelib.System Nat Unit Unit := ⟨0, fun s _ => some ⟨s + 1, []⟩⟩
  let view : Observation Nat Unit Bool Unit := ⟨(· == 64), List.singleton⟩
  let reloads := List.replicate 64 SaveCodec.Command.reload
  let repairs := drifting.singleRepairs counter allStates view
  repairs reloads == List.range' 1 64 &&
    (repairs (reloads ++ List.replicate 50000 (.input ()))).isEmpty

#guard lateMismatch

-- Either exact reload keeps the counter below two. A third reload requires two repairs.
#guard creeping.singleRepairs ticking allStates visible [.reload,.reload] == [1,2]
#guard creeping.singleRepairs ticking allStates visible [.reload,.reload,.reload] == []
#guard creeping.repairRecord ticking allStates visible (· ≤ 2) [.reload,.reload,.reload] ==
  (false,[(false,[]),(false,[]),(false,[])])
#guard unreadable.singleRepairs ticking allStates visible [.reload] == [1]
#guard unreadable.singleRepairs ticking checkpoint visible [.reload,.input (),.reload] == []
#guard clearCache.singleRepairs delayed allStates ignoreCache
  [.input (),.reload,.input (),.input ()] == [2]
#guard clearCache.singleRepairs ticking allStates ignoreCache [.input (),.reload] == []
#guard exactSave.singleRepairs ticking allStates visible [] == []

-- The first loss changes an unobserved cache. Only the second loss drops progress.
private def staged : SaveCodec Nat Nat := ⟨id,fun s => some (if s == 0 then 1 else 0)⟩
private def start : Gamelib.System Nat Unit Unit := ⟨0,fun _ _ => some ⟨2,[]⟩⟩
#guard staged.firstLoss start allStates [.reload,.input (),.reload] == some ⟨1,0,.changed 0 1⟩
#guard staged.singleRepairs start allStates visible [.reload,.input (),.reload] == [3]

private def exhaustiveRepairs (codec : SaveCodec Nat Nat) (permit : Nat → Bool) : Bool :=
  (logs 6).all fun xs =>
    let expected := visible.record (SaveCodec.reference game permit) xs
    let candidates := if visible.record (codec.withReload game permit) xs == expected then []
      else (List.range xs.length).filterMap fun i =>
        if codec.repairRecord game permit visible (· == i+1) xs == expected then some (i+1)
        else none
    codec.singleRepairs game permit visible xs == candidates

example : ([exactSave,lossy,unreadable,creeping,staged].all fun codec =>
    exhaustiveRepairs codec allStates && exhaustiveRepairs codec checkpoint) = true := by
  native_decide

end GamelibTest.Save
