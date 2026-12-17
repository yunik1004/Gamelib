import Gamelib.Logic.Leaderboard
import Gamelib.Time.TimeTrial

open Gamelib Leaderboard
namespace LeaderboardTest

def submissions : List (String × Int) :=
  [("zoe",8),("sam",5),("zoe",10),("ada",10),("sam",-2),("kim",-8),("zoe",10)]
#guard rankSorted [("sam",(10 : Nat)),("ada",10),("bob",12)] ==
  [⟨"sam",10,1⟩,⟨"ada",10,1⟩,⟨"bob",12,3⟩]
#guard rankSorted (ordered submissions) == rows submissions
#guard rows submissions ==
  [⟨"ada",10,1⟩,⟨"zoe",10,1⟩,⟨"sam",5,3⟩,⟨"kim",-8,4⟩]
#guard view submissions 1 "zoe" == ⟨[⟨"ada",10,1⟩],some ⟨"zoe",10,1⟩⟩
#guard view submissions 0 "sam" == ⟨[],some ⟨"sam",5,3⟩⟩
#guard (view submissions 8 "pat").me == none
#guard view [] 1 "pat" == ⟨[],none⟩

def sprint : TimeTrial Unit := { gates := [] }
def recorded := [(3,12),(1,10),(2,10),(3,9)].filterMap fun (player,ticks) =>
  (sprint.finish {} [⟨ticks,.finish⟩]).map fun r => (player,-(r.total : Int))
#guard rows recorded == [⟨3,-9,1⟩,⟨1,-10,2⟩,⟨2,-10,2⟩]

def times := [(3,12),(1,10),(2,10),(3,9)].filterMap fun (player,ticks) =>
  (sprint.finish {} [⟨ticks,.finish⟩]).map fun r => (player,r.total)
#guard lower.rows times == [⟨3,9,1⟩,⟨1,10,2⟩,⟨2,10,2⟩]
#guard lower.view times 2 2 == ⟨[⟨3,9,1⟩,⟨1,10,2⟩],some ⟨2,10,2⟩⟩
#guard (lower.view times 0 4).me == none
#guard higher.rows times == [⟨3,12,1⟩,⟨1,10,2⟩,⟨2,10,2⟩]
#guard (lower.best times)[3]? == some 9

def splits : List (String × Rat) := [("B",1/3),("B",1/2),("A",2/6),("C",1/4)]
#guard lower.rows splits == [⟨"C",1/4,1⟩,⟨"A",1/3,2⟩,⟨"B",1/3,2⟩]
#guard higher.rows splits == [⟨"B",1/2,1⟩,⟨"A",1/3,2⟩,⟨"C",1/4,3⟩]

def logs : Nat → List (List (Nat × Int))
  | 0 => [[]]
  | n+1 => (logs n).flatMap fun xs => (List.range 3).flatMap fun i =>
    ([-1,0,1] : List Int).map fun v => (i,v) :: xs

-- Score each ID by scanning its history, then count the opponents ahead.
def agrees (xs : List (Nat × Int)) : Bool :=
  let personal := fun i => ((xs.filter (fun x => x.1 == i)).map Prod.snd).max?
  let values := [0,1,2].filterMap personal
  let expected := [1,0,-1].flatMap fun v => [0,1,2].filterMap fun i =>
    if personal i == some v then some (Row.mk i v ((values.filter (· > v)).length + 1))
    else none
  let lowest := fun i => ((xs.filter (fun x => x.1 == i)).map Prod.snd).min?
  let minima := [0,1,2].filterMap lowest
  let low := ([-1,0,1] : List Int).flatMap fun v => [0,1,2].filterMap fun i =>
    if lowest i == some v then some (Row.mk i v ((minima.filter (· < v)).length + 1))
    else none
  rows xs == expected && rows xs.reverse == expected &&
    lower.rows xs == low && lower.rows xs.reverse == low

#guard (logs 4).all agrees

def large := (List.range 10000).flatMap fun i => [(i,-1),(i,Int.ofNat (i%10))]
#guard (view large 2 0) == ⟨[⟨9,9,1⟩,⟨19,9,1⟩],some ⟨0,0,9001⟩⟩

def cached := Leaderboard.index submissions
#guard cached.position "zoe" == some 1
#guard cached.page 1 2 == [⟨"zoe",10,1⟩,⟨"sam",5,3⟩]
#guard cached.page 1 0 == []
#guard cached.page 1000000000000 3 == []
#guard cached.around "pat" 1 == none
#guard cached.around "zoe" 0 == some [⟨"zoe",10,1⟩]
#guard cached.around "zoe" 1 == some [⟨"ada",10,1⟩,⟨"zoe",10,1⟩,⟨"sam",5,3⟩]
#guard cached.around "ada" 1 == some [⟨"ada",10,1⟩,⟨"zoe",10,1⟩]
#guard cached.around "kim" 1 == some [⟨"sam",5,3⟩,⟨"kim",-8,4⟩]
#guard cached.around "kim" 1000000000000 == some (rows submissions)

def checkIndex (d : Direction) (xs : List (Nat × Int)) : Bool :=
  let board := d.rows xs
  let cache := d.index xs
  let offsets := board.zipIdx
  (List.range 4).all fun i =>
    let pos := (offsets.find? (fun p => p.1.player == i)).map Prod.snd
    (List.range 4).all fun n =>
      let near := pos.map fun j => offsets.filterMap fun (r,k) =>
        if k ≤ j+n && j ≤ k+n then some r else none
      cache.view n i == d.view xs n i && cache.around i n == near &&
        cache.page i n == (board.drop i).take n

#guard (logs 3).all fun xs => checkIndex higher xs && checkIndex lower xs

def allPlayers : Bool :=
  let cache := higher.index large
  (List.range 10000).all fun i =>
    (cache.lookup i).any fun r => r.player == i && r.rank == (9-i%10)*1000+1

#guard allPlayers

def refreshed := cached.update [("sam",10),("sam",8),("zoe",12),("pat",10),("ada",4)]
#guard refreshed.page 0 10 ==
  [⟨"zoe",12,1⟩,⟨"ada",10,2⟩,⟨"pat",10,2⟩,⟨"sam",10,2⟩,⟨"kim",-8,5⟩]
#guard refreshed.position "sam" == some 3
#guard refreshed.around "pat" 1 == some [⟨"ada",10,2⟩,⟨"pat",10,2⟩,⟨"sam",10,2⟩]
#guard (refreshed.update [("pat",10),("zoe",1)]).board == refreshed.board
#guard ((lower.index times).update [(2,8),(3,11)]).view 1 3 ==
  ⟨[⟨2,8,1⟩],some ⟨3,9,2⟩⟩

def checkUpdates (d : Direction) (xs : List (Nat × Int)) : Bool :=
  let expected := d.index xs
  (List.range (xs.length+1)).all fun n =>
    let updated := (d.index (xs.take n)).update (xs.drop n)
    updated.board == expected.board &&
      (List.range 4).all fun i => updated.position i == expected.position i

#guard (logs 4).all fun xs => checkUpdates higher xs && checkUpdates lower xs

def series := ((higher.index large).update [(0,11),(10000,12)]).update [(10000,7),(0,12)]
#guard series.view 3 9 ==
  ⟨[⟨0,12,1⟩,⟨10000,12,1⟩,⟨9,9,3⟩],some ⟨9,9,3⟩⟩

#guard refreshed.ranks 2 2 == [⟨"ada",10,2⟩,⟨"pat",10,2⟩,⟨"sam",10,2⟩]
#guard refreshed.ranks 3 4 == []
#guard refreshed.rankCount 2 2 == 3
#guard refreshed.rankCount 3 4 == 0
#guard refreshed.rankCount 5 1 == 0
#guard refreshed.rankCount 0 (10^12) == 5
#guard (higher.index ([] : List (Nat × Nat))).rankCount 0 1 == 0
#guard (higher.index large).rankCount 1 1 == 1000
#guard refreshed.ranks 5 1 == []
#guard refreshed.rankOffset 4 == 4
#guard refreshed.rankOffset 5 == 4
#guard refreshed.ranks 0 (10^12) == refreshed.page 0 5
#guard (lower.index splits).ranks 2 2 == [⟨"A",1/3,2⟩,⟨"B",1/3,2⟩]
#guard (higher.index ([] : List (Nat × Nat))).ranks 1 1 == []
#guard (higher.index large).rankOffset 2 == 1000

def checkRanks (d : Direction) (xs : List (Nat × Int)) : Bool :=
  let expected := d.rows xs
  let idx := (d.index (xs.take 1)).update (xs.drop 1)
  (List.range 5).all fun lo =>
    idx.rankOffset lo == (expected.filter fun r => r.rank < lo).length &&
    (List.range 5).all fun hi =>
      let matchesRank := expected.filter (fun r => lo ≤ r.rank && r.rank ≤ hi)
      idx.ranks lo hi == matchesRank && idx.rankCount lo hi == matchesRank.length

#guard (logs 3).all fun xs => checkRanks higher xs && checkRanks lower xs

end LeaderboardTest
