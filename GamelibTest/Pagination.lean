import Gamelib.Interaction.Pagination

open Gamelib
namespace GamelibTest.Pagination

private def cycle : Pager := {size := 7,wrap := true}
private def stop : Pager := {size := 7}
private def items := List.range 16
#guard cycle.count 0 == 0
#guard cycle.count 14 == 2
#guard cycle.count 16 == 3
#guard cycle.rows items 2 == [14,15]
#guard cycle.rows items 3 == []
#guard (cycle.rows items 0)[7]? == none
#guard cycle.address 14 == (2,0)
#guard cycle.next 16 2 == some 0
#guard cycle.previous 16 0 == some 2
#guard cycle.next 7 0 == some 0
#guard cycle.previous 1 0 == some 0
#guard stop.next 16 2 == some 2
#guard stop.previous 16 0 == some 0
#guard cycle.next 0 0 == none
#guard cycle.previous 14 2 == none
#guard cycle.select 16 2 5 == some 15
#guard cycle.select 16 0 5 == some 5
#guard cycle.select 16 0 100 == some 6
#guard cycle.select 14 2 0 == none
#guard (List.range 3).flatMap (cycle.rows (items.map (·%3))) == items.map (·%3)

private def stack : StackLayout := {gap := 4}
private def region : Rect := ⟨13,9,200,248⟩
#guard stack.pager region 32 true == some cycle
#guard stack.pager {region with height := 247} 32 == some {size := 6}
#guard stack.pager region 0 == none
#guard stack.pager region 249 == none
#guard stack.pager {region with width := 0} 32 == none
#guard stack.capacity {region with height := 10^15} 1 == 2*10^14

private def check (code : Nat) :=
  let s := StackLayout.mk (if code%2 == 0 then .vertical else .horizontal) (code/2%5)
  let view := Rect.mk 4 9 (code/10%10) (code/100%10)
  let size := code/1000%6
  let valid := (List.range 11).filter fun n =>
    (s.place view (List.replicate n size)).isSome
  valid.getLast? == some (s.capacity view size)

#guard (List.range 6000).all check

private def labels := [(10,"Lamp"),(20,"Lamp"),(30,"Map"),(40,"Key")]
private def pair : Pager := {size := 2}
#guard pair.locate Prod.fst 10 labels == Pager.Location.unique (0,0)
#guard pair.locate Prod.fst 10 labels.reverse == Pager.Location.unique (1,1)
#guard pair.locate Prod.fst 10 (labels.drop 1) == Pager.Location.missing
#guard pair.locate Prod.snd "Lamp" labels == Pager.Location.ambiguous (0,0) (0,1)
#guard pair.locate Prod.snd "Key" labels == Pager.Location.unique (1,1)
#guard pair.locate id 0 [] == Pager.Location.missing
#guard pair.locate id 2 [0,2,3,4,2,2] == Pager.Location.ambiguous (0,1) (2,0)
#guard cycle.locate id 99999 (List.range 100000) == Pager.Location.unique (14285,4)

-- Read every page and compare the first two matching slots with the direct scan.
private def compare (n : Nat) :=
  let xs := (List.range 5).map fun i => n / 3^i % 3
  let requested := n/243%4
  let p : Pager := {size := n/972%6+1, positive := by omega}
  let hits := (List.range (p.count xs.length)).flatMap fun page =>
    ((p.rows xs page).zipIdx.filter fun x => x.1 == requested).map fun x => (page,x.2)
  let expected : Pager.Location := match hits with
    | [] => .missing
    | [a] => .unique a
    | a :: b :: _ => .ambiguous a b
  p.locate id requested xs == expected

#guard (List.range 5832).all compare

end GamelibTest.Pagination
