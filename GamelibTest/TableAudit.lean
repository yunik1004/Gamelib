import Gamelib.Verification.TableAudit
import Gamelib.Simulation.StandingIndex

namespace GamelibTest.TableAudit
open Gamelib

private def expected := Std.HashMap.ofList [(0,1),(1,2),(2,3)]
private def check := TableAudit.diagnose expected
#guard check [(2,3),(1,2),(0,1)] == none
#guard check [(2,3),(1,2)] == some (.missing 0 1)
#guard check [(2,3),(1,2),(0,1),(1,9)] == some (.duplicate 3 1 9)
#guard check [(1,2),(0,3),(1,2)] == some (.changed 1 0 1 3)
#guard check [(1,2),(7,0),(2,1)] == some (.unexpected 1 7 0)
#guard TableAudit.diagnose (∅ : Std.HashMap Nat Nat) [] == none

-- Compare the diagnostic against an independent scan of each preceding list.
private def agrees (rows : List (Nat × Nat)) : Bool :=
  let bad := (List.range rows.length).find? fun i =>
    let (k,v) := rows[i]?.getD (0,0)
    k ≥ 3 || (rows.take i).any (·.1 == k) || v != k+1
  let missing := (List.range 3).filter fun k => !(rows.any (·.1 == k))
  match check rows, bad with
  | none,none => missing.isEmpty
  | some (.missing k v),none => missing.contains k && v == k+1
  | some (.unexpected i k v),some j => i == j && rows[i]? == some (k,v) && k ≥ 3
  | some (.duplicate i k v),some j =>
    i == j && rows[i]? == some (k,v) && (rows.take i).any (·.1 == k)
  | some (.changed i k e v),some j =>
    i == j && rows[i]? == some (k,v) && k < 3 && e == k+1 && e != v &&
      !(rows.take i).any (·.1 == k)
  | _,_ => false

#guard (List.range 6).all fun len =>
  let choices := [(0,1),(1,2),(2,3),(1,7),(5,8)]
  (List.range (5^len)).all fun n =>
    agrees ((List.range len).map fun i => choices[n / 5^i % 5]?.getD (0,0))

private def rule (_ : Nat) : Standing Nat where
  low := 0
  initial := 1
  high := 2
  weight := fun id => if id == 1 then -1 else 1

private def snapshot := (Standing.Index.empty rule).rebuild [[(0,0),(0,1)],[(3,2)]]
private def audit := TableAudit.diagnose snapshot.table
#guard audit snapshot.save.reverse == none
#guard audit [(3,⟨2,[2]⟩)] == some (.missing 0 ⟨1,[0,1]⟩)
#guard audit [(0,⟨1,[]⟩)] == some (.changed 0 0 ⟨1,[0,1]⟩ ⟨1,[]⟩)
#guard audit [(0,⟨1,[1,0]⟩)] == some (.changed 0 0 ⟨1,[0,1]⟩ ⟨1,[1,0]⟩)

example (rows : List (Nat × Standing.Entry Nat)) (pass : audit rows = none) :
    (Standing.Index.load? rule rows).map Standing.Index.read = some snapshot.read :=
  snapshot.load_perm ((TableAudit.diagnose_iff _ _).mp pass)

end GamelibTest.TableAudit
