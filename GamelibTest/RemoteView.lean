import Gamelib.Presentation.RemoteView
import Gamelib.Logic.Leaderboard

open Gamelib
namespace RemoteViewTests

abbrev Board := Leaderboard.View String Nat
abbrev Panel := RemoteView Nat Board
abbrev Queue := Outbox Nat Unit

def usable (b : Board) := !b.top.isEmpty || b.me.isSome
def board := Leaderboard.higher.index [("Lee",(10 : Nat)),("Kim",25)]
def empty : Board := ⟨[],none⟩
def mine := board.view 0 "Lee"
def topOnly := board.view 1 "Park"
def full := board.view 1 "Lee"
def current : Panel := {status := .loading 8}
def active : Queue := {jobs := [(7,()),(8,())], running := true}
def old := current.complete usable active 0 7 (some mine)
def next : Queue := {jobs := [(8,())], running := true,ticket := 1}

#guard old.1.start = some (next,1,8,())
#guard old.2.status = .loading 8
#guard old.2.cache = some mine
#guard old.2.complete usable next 0 7 (some full) = (next,old.2)
#guard (old.2.complete usable next 1 8 none).2.status = .cached mine
#guard (current.complete usable next 1 8 none).2.status = .offline
#guard (current.close.complete usable next 1 8 (some full)).2 = ⟨.idle,some full⟩

def snapshots := [none,some empty,some mine,some topOnly,some full]
def statuses : List (RemoteStatus Nat Board) :=
  [.idle,.loading 7,.loading 8,.live full,.cached mine,.offline]

def checkCase (status : RemoteStatus Nat Board) (cache result : Option Board)
    (running : Bool) (ticket key : Nat) : Bool :=
  let view : Panel := ⟨status,cache⟩
  let q : Queue := {next with running}
  let actual := view.complete usable q ticket key result
  if !running || ticket != 1 || key != 8 then actual == (q,view)
  else
    let display := match status,result,cache with
      | .loading 8,some data,_ => RemoteStatus.live data
      | .loading 8,none,some data => if data == empty then .offline else .cached data
      | .loading 8,none,none => .offline
      | _,_,_ => status
    actual == ({ticket := 2},⟨display,if result.isSome then result else cache⟩)

#guard statuses.all fun s => snapshots.all fun c => snapshots.all fun r =>
  [true,false].all fun b => [0,1,2].all fun t => [7,8].all (checkCase s c r b t)

end RemoteViewTests
