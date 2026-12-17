import Gamelib.Core.CheckTable

namespace GamelibTest.CheckTable
open Gamelib

-- The subject has no equality instance. The two dimensions share the same label.
private structure Texture where
  width : Nat
  height : Nat
  icon : Bool

private def size : Check Nat := ⟨"size", (· == 32)⟩
private def rules := [(size.on Texture.width).when Texture.icon,
  (size.on Texture.height).when Texture.icon]
private def small : Texture := ⟨16,16,true⟩
private def catalog : List Texture := [⟨0,0,false⟩,⟨32,16,true⟩,small,small]

#guard Check.tableFailures rules catalog ==
  [⟨1,1,"size"⟩,⟨2,0,"size"⟩,⟨2,1,"size"⟩,⟨3,0,"size"⟩,⟨3,1,"size"⟩]
#guard Check.firstTableFailure? rules catalog == some ⟨1,1,"size"⟩
#guard Check.tableFailures [size,size] [0] == [⟨0,0,"size"⟩,⟨0,1,"size"⟩]
#guard Check.tableFailures rules [] == []
#guard Check.tableFailures [] catalog == []
#guard Check.firstTableFailure? rules [] == none
#guard Check.firstTableFailure? [] catalog == none
#guard Check.firstTableFailure? rules [⟨32,32,true⟩] == none

-- Compare every three-by-three pattern against a flat list of failed cell numbers.
private def checkMask (mask : Nat) : Bool :=
  let checks : List (Check Nat) := (List.range 3).map fun j =>
    ⟨toString j, fun i => !mask.testBit (3*i+j)⟩
  let expected : List Check.TableFailure := ((List.range 9).filter mask.testBit).map fun k =>
    ⟨k / 3,k % 3,toString (k % 3)⟩
  Check.tableFailures checks [0,1,2] == expected &&
    Check.firstTableFailure? checks [0,1,2] == expected.head?

#guard (List.range 512).all checkMask

-- A late failure exercises both scans on a long table.
private def late : List (Check Nat) := [⟨"limit", (· < 100000)⟩]
#guard Check.firstTableFailure? late (List.range 100001) == some ⟨100000,0,"limit"⟩
#guard Check.tableFailures late (List.range 100001) == [⟨100000,0,"limit"⟩]

end GamelibTest.CheckTable
