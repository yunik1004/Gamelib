import Gamelib.Time.Schedule.Quota

namespace GamelibTest.Quota
open Gamelib

private def once : Gamelib.Quota := ⟨3,⟨1,1,by decide⟩,by decide⟩
#guard once.violations id ([] : List Bool) == []
#guard once.violations id [true,true] == []
#guard once.violations id [false,false,true] == []
#guard once.violations id [false,false,false] == [0]
#guard once.violations id [false,true,false,true] == [1]
#guard once.blocks id [false,true,false,true] == []
#guard once.blocks id [false,true,false,true,true,false,false,false] == [3]
#guard once.violations (· == "jump") ["jump","jump","idle","idle","idle"] == [0,2]

private def traces : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 =>
    let tails := traces n
    [false,true].flatMap fun b => tails.map (b :: ·)

-- Count hits by their original indices without slicing the trace.
private def compare (xs : List Bool) (q : Gamelib.Quota) :=
  let hits := xs.zipIdx.filterMap fun (hit,i) => if hit then some i else none
  let fails := fun start =>
    let count := (hits.filter fun i => start ≤ i && i < start + q.width).length
    count < q.allowed.first || q.allowed.last < count
  let windows := (List.range xs.length).filter fun i => i + q.width ≤ xs.length && fails i
  let starts := (List.range (xs.length / q.width)).map (· * q.width)
  q.violations id xs == windows && q.blocks id xs == starts.filter fails

private def quotas : List Gamelib.Quota :=
  (List.range 7).flatMap fun w =>
    (List.range (w+3)).flatMap fun hi =>
      (List.range (hi+1)).filterMap fun lo =>
        if h : lo ≤ hi then some ⟨w+1,⟨lo,hi,h⟩,by omega⟩ else none

#guard ((List.range 7).flatMap traces).all fun xs => quotas.all (compare xs)

private def half : Gamelib.Quota := ⟨50000,⟨1,1,by decide⟩,by decide⟩
private def ends := true :: List.replicate 99998 false ++ [true]

private def stress (xs : List Bool) :=
  half.violations id xs == List.range' 1 49999 && half.blocks id xs == []

#guard stress ends

end GamelibTest.Quota
