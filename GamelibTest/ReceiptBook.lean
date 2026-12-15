import Gamelib.Simulation.ReceiptBook
import Gamelib.Logic.Leaderboard

open Gamelib
namespace ReceiptBookTest

abbrev Key := String × Nat
def empty : ReceiptBook Key (String × Nat) := {}
def check (key : Key) (score : Nat) :=
  if score ≤ 100 then some (key.1,score) else none

def first := empty.run check [(("Lee",1),101),(("Kim",1),60),(("Lee",1),40)]
def retries := [(("Lee",1),99),(("Kim",1),60),(("Lee",2),80)]
def second := first.state.run check retries

#guard first.signals == [.rejected ("Lee",1),.accepted ("Kim",1) ("Kim",60),
  .accepted ("Lee",1) ("Lee",40)]
#guard second.signals == [.replayed ("Lee",1) ("Lee",40),.replayed ("Kim",1) ("Kim",60),
  .accepted ("Lee",2) ("Lee",80)]
#guard (second.state.fresh check retries).isEmpty
#guard second.state.lookup ("Lee",1) == some ("Lee",40)
#guard second.state.lookup ("Lee",2) == some ("Lee",80)
#guard second.state.lookup ("Kim",2) == none

def scores (events : List (ReceiptBook.Event Key (String × Nat))) :=
  (events.filterMap ReceiptBook.Event.fresh).map Prod.snd

def board := (Leaderboard.higher.index (scores first.signals)).update (scores second.signals)
#guard board.page 0 2 == [⟨"Lee",80,1⟩,⟨"Kim",60,2⟩]

def validate (_ : Bool) (v : Nat) := if v = 0 then none else some v
def start : ReceiptBook Bool Nat := {}
def logs : Nat → List (List (Bool × Nat))
  | 0 => [[]]
  | n+1 => (logs n).flatMap fun xs => [true,false].flatMap fun k =>
    (List.range 3).map fun v => (k,v) :: xs

-- A direct scan for the first nonzero value ignores rejected attempts.
def agrees (xs : List (Bool × Nat)) : Bool :=
  let expected := fun k => (xs.find? fun x => x.1 == k && x.2 != 0).map Prod.snd
  let batch := start.run validate xs
  let added := batch.signals.filterMap ReceiptBook.Event.fresh
  let replay := batch.state.run validate xs
  let valid := xs.filter fun x => x.2 != 0
  let keys := (valid.map Prod.fst).eraseDups
  added.map Prod.fst == keys &&
    batch.signals.length == xs.length &&
    (replay.signals.filterMap ReceiptBook.Event.fresh).isEmpty &&
    [true,false].all (fun k => batch.state.lookup k == expected k &&
      replay.state.lookup k == expected k) &&
    (List.range (xs.length+1)).all fun n =>
      let pre := start.run validate (xs.take n)
      let post := pre.state.run validate (xs.drop n)
      pre.signals ++ post.signals == batch.signals &&
        [true,false].all fun k => post.state.lookup k == expected k

#guard (logs 5).all agrees

def large := (List.range 20000).map fun i => (i%1000,i)
#guard (({} : ReceiptBook Nat Nat).fresh (fun _ n => some n) large) ==
  (List.range 1000).map fun n => (n,n)

-- A conflict must also block the otherwise valid second run.
def remote := empty.run check [(("Lee",1),55),(("Kim",1),80),(("Lee",2),90)]
#guard match first.state.merge remote.state with
  | .error issues => issues.length == 2 &&
    issues.contains ⟨("Kim",1),("Kim",60),("Kim",80)⟩ &&
    issues.contains ⟨("Lee",1),("Lee",40),("Lee",55)⟩
  | .ok _ => false

def shared := empty.run check [(("Lee",1),40),(("Lee",2),90)]
#guard match first.state.merge shared.state with
  | .error _ => false
  | .ok result =>
    let initial := Leaderboard.higher.index (scores first.signals)
    result.signals == [(("Lee",2),("Lee",90))] &&
      (initial.update (result.signals.map Prod.snd)).page 0 2 ==
        [⟨"Lee",90,1⟩,⟨"Kim",60,2⟩]

-- Compare with both serial orders. Compare sets by key, independent of
-- the hash table's iteration order.
def mergeAgrees (base : ReceiptBook Bool Nat) (xs ys : List (Bool × Nat)) : Bool :=
  let a := (base.run validate xs).state
  let b := (base.run validate ys).state
  let ab := (a.run validate ys).state
  let ba := (b.run validate xs).state
  let keys := [false,true]
  let conflicts := keys.filterMap fun k =>
    match ab.lookup k, ba.lookup k with
    | some u, some v => if u == v then none else some (ReceiptBook.Conflict.mk k u v)
    | _,_ => none
  match a.merge b with
  | .error issues => !issues.isEmpty && issues.length == conflicts.length &&
    conflicts.all issues.contains
  | .ok result =>
    let added := keys.filterMap fun k =>
      if (a.lookup k).isSome then none else (b.lookup k).map (k,·)
    conflicts.isEmpty && result.signals.length == added.length && added.all result.signals.contains &&
      keys.all (fun k => result.state.lookup k == ab.lookup k && ab.lookup k == ba.lookup k) &&
      (result.state.merge b).toOption.any (fun again => again.signals.isEmpty &&
        keys.all fun k => again.state.lookup k == result.state.lookup k)

#guard (logs 3).all fun xs => (logs 3).all (mergeAgrees start xs)
#guard (logs 2).all fun xs => (logs 2).all (mergeAgrees (start.run validate [(true,2)]).state xs)

end ReceiptBookTest
