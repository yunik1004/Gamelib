import Gamelib.Interaction.Policy

namespace GamelibTest.InputPolicy
open Gamelib

private def game : Gamelib.System Unit Bool Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
private def pad : Binding Unit Nat Bool := ⟨fun _ k => some (k < 2)⟩
private def noRepeat (prev : Option Nat) (k : Nat) :=
  if prev == some k then none else some 1
private def search {M F : Type} [DecidableEq M] [Hashable M] (p : Gamelib.System M Nat F) :=
  Binding.direct.findPolicyGap pad game id [0,1,2] p

#guard search (Binding.transitionPolicy noRepeat) [true] 3 == .unreachable
#guard search (Binding.transitionPolicy noRepeat) [true,false] 1 == .cutoff
#guard search (Binding.transitionPolicy noRepeat) [true,false] 2 == .found [false,false]
#guard search (Binding.effortPolicy noRepeat 2) [true] 3 == .found [true,true,true]
#guard search (Binding.effortPolicy noRepeat 0) [true] 1 == .found [true]
#guard search (Binding.effortPolicy (fun _ _ => some 0) 0) [true,false] 3 == .unreachable
#guard Binding.direct.findPolicyGap pad game id [] (Binding.transitionPolicy noRepeat) [true] 1 ==
  .found [true]

-- The cheaper first press leads to an expensive continuation. Both states must survive.
private def charge (prev : Option Nat) (k : Nat) :=
  some (match prev with | none => k | some last => if last == 0 then 5 else 1)
#guard search (Binding.effortPolicy charge 2) [true] 2 == .cutoff
#guard search (Binding.effortPolicy charge 2) [true] 3 == .found [true,true,true]

-- Rejected source inputs never count as gaps, even when the policy forbids them.
private def once : Gamelib.System Bool Bool Unit :=
  ⟨false,fun s a => if s || !a then none else some ⟨true,[]⟩⟩
#guard Binding.direct.findPolicyGap pad once (fun _ => ()) [0]
  (Binding.transitionPolicy noRepeat) [false,true] 2 == .unreachable

-- Every policy transition is disabled or leads to one of two states.
private def machine (code : Nat) : Gamelib.System Bool Nat Unit where
  initial := false
  step s k :=
    match code / 3 ^ (3*s.toNat+k) % 3 with
    | 0 => none
    | n => some ⟨n == 2,[]⟩

private def succeeds (p : Gamelib.System Bool Nat Unit) (s : Bool) : List Bool → Bool
  | [] => true
  | a :: xs => (if a then [0,1] else [2]).any fun k =>
    (p.step s k).any fun out => succeeds p out.state xs

private def paths : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (paths n).flatMap fun xs => [true :: xs,false :: xs]

-- Only three nonempty subsets of the two policy states precede a shortest gap.
private def agrees (code : Nat) : Bool :=
  let p := machine code
  let gaps := ((List.range 4).flatMap paths).filter fun xs => !succeeds p false xs
  match search p [false,true] 3 with
  | .found xs => gaps.contains xs && gaps.head?.map List.length == some xs.length
  | .unreachable | .cutoff => gaps.isEmpty
  | .invalidCertificate => false

example : ((List.range 729).all agrees) = true := by native_decide

-- Every complete recording has a translation. But after true, the key choice
-- commits to which of the two actions can follow.
private def guessing : Gamelib.System Nat Nat Unit where
  initial := 0
  step s k :=
    if s == 1 && k == 2 || s == 2 && k != 2 then none
    else some ⟨if k == 2 then 0 else k+1,[]⟩

private def choices := Binding.direct.live pad game id [0,1,2] guessing [true,false]
private def states := [((),0),((),1),((),2)]
#guard search guessing [true,false] 4 == .unreachable
#guard choices.closed states
#guard choices.region states == []

-- Only the second key keeps the player in a state that accepts both actions.
private def trap : Gamelib.System Bool Nat Unit :=
  ⟨false,fun s k => if s then none else some ⟨k == 0,[]⟩⟩
private def online := Binding.direct.live pad game id [0,1,2] trap [true,false]
private def domain := [((),false),((),true)]
private def safe := online.region domain
#guard online.closed domain
#guard !online.closed safe
#guard safe == [((),false)]
#guard online.reply safe ((),false) true == some (1,((),false))
#guard online.reply safe ((),true) false == none
#guard online.respond safe ((),false) [true,false,true] == some ([1,2,1],((),false))

private def restricted := Binding.direct.live pad once (fun _ => ()) [0] trap [true,false]
#guard restricted.region [(false,false),(true,true)] == [(false,false),(true,true)]
#guard restricted.reply [(false,false),(true,true)] (false,false) false == none
#guard restricted.reply [(false,false),(true,true)] (false,false) true == some (0,(true,true))
#guard restricted.region [(false,false)] == []
#guard !restricted.closed [(false,false)]

-- Enumerate all four candidate invariants independently of the pruning algorithm.
private def onlineAgrees (code : Nat) : Bool :=
  let p := machine code
  let g := Binding.direct.live pad game id [0,1,2] p [true,false]
  let keep := g.region domain
  let wins := fun (set : List Bool) => set.all fun s =>
    let usable := fun k => (p.step s k).any fun out => set.contains out.state
    (usable 0 || usable 1) && usable 2
  g.closed domain && [false,true].all fun s =>
    let possible := [[],[false],[true],[false,true]].any fun set => set.contains s && wins set
    (keep.contains ((),s) == possible) && [false,true].all fun i =>
      match g.reply keep ((),s) i with
      | none => !possible
      | some (k,(_,t)) => possible && k < 3 && (k < 2) == i &&
        (p.step s k).any (fun out => out.state == t) && keep.contains ((),t)

example : ((List.range 729).all onlineAgrees) = true := by native_decide

-- Even at depth zero the controller can avoid every unexamined successor.
#guard online.synthesize ((),false) 0 == .ready [((),false)]
#guard choices.synthesize ((),0) 0 == .cutoff
#guard choices.synthesize ((),0) 1 == .impossible
#guard restricted.synthesize (false,false) 0 == .cutoff
#guard match restricted.synthesize (false,false) 1 with
  | .ready region => restricted.respond region (false,false) [true] == some ([0],(true,true))
  | _ => false

-- One missing response is conclusive even when another input exits the known set.
private def broken : ResponseGame Nat Bool Unit where
  inputs := [true,false]
  keys := [()]
  enabled _ _ := true
  step s i _ := if i then some (s+1) else none
#guard !broken.closed (broken.explored 0 0)
#guard broken.synthesize 0 0 == .impossible
#guard {broken with inputs := [true]}.synthesize 0 5 == .cutoff
#guard {broken with inputs := []}.synthesize 0 0 == .ready [0]

private def synthesisAgrees (code : Nat) (start : Bool) : Bool :=
  let p := machine code
  let g := Binding.direct.live pad game id [0,1,2] p [true,false]
  let covers := fun (state : Bool) (ok : Bool → Bool) =>
    let allowed := fun k => (p.step state k).any fun out => ok out.state
    (allowed 0 || allowed 1) && allowed 2
  let localWin := covers start (· == start)
  let hasMove := covers start (fun _ => true)
  let canWin := localWin || (hasMove && covers (!start) (fun _ => true))
  let initial := ((),start)
  let zero := match g.synthesize initial 0 with
    | .ready safe => localWin && safe == [initial]
    | .impossible => !hasMove
    | .cutoff => hasMove && !localWin
  zero && match g.synthesize initial 1 with
    | .ready safe => canWin && safe.contains initial &&
      safe.all fun (_,s) => covers s (fun t => safe.contains ((),t))
    | .impossible => !canWin
    | .cutoff => false

example : ((List.range 729).all fun n => synthesisAgrees n false && synthesisAgrees n true) =
    true := by native_decide

-- The first action forces a guess. Each key has a different refuting continuation.
private def challengeAt (n : Nat) :=
  ((choices.challenges (choices.explored ((),0) 1)).find? (·.state == ((),n))).map
    fun c => (c.input,c.rounds)

#guard challengeAt 0 == some (true,2)
#guard challengeAt 1 == some (false,1)
#guard challengeAt 2 == some (true,1)
#guard (choices.challenges (choices.explored ((),0) 0)).isEmpty
#guard broken.challenges [0] == [⟨0,false,1⟩]
#guard ({broken with inputs := [true]}.challenges [0,1,2]).isEmpty
#guard (restricted.challenges [(false,false)]).isEmpty

private def countdown : ResponseGame Nat Unit Unit where
  inputs := [()]
  keys := [()]
  enabled _ _ := true
  step s _ _ := if s == 0 then none else some (s-1)
#guard (countdown.challenges (List.range 32)).map ResponseGame.Challenge.rounds ==
  ((List.range 32).map Nat.succ).reverse

private def checkChallenges (code : Nat) : Bool :=
  let g := Binding.direct.live pad game id [0,1,2] (machine code) [true,false]
  let table := g.challenges domain
  let region := g.region domain
  let partition := domain.all fun s =>
    (table.any (·.state == s)) == !region.contains s
  partition && table.all fun c =>
    c.rounds > 0 && c.rounds ≤ 2 &&
    [0,1,2].all fun k => (g.step c.state c.input k).all fun t =>
      table.any fun d => d.state == t && d.rounds < c.rounds

example : ((List.range 729).all checkChallenges) = true := by native_decide

end GamelibTest.InputPolicy
