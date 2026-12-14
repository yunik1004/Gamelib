import Gamelib.Verification.Search
import Gamelib.Logic.Unlock

namespace GamelibTest.Search
open Gamelib

private def circle : List (Unlock Nat) := [⟨[1],2⟩,⟨[2],1⟩,⟨[2],3⟩]
#guard Unlock.blocked circle [] == [(2,[1]),(1,[2]),(3,[2])]
#guard Unlock.closure circle [1,1] == [1,2,3]
#guard Unlock.blocked (circle ++ [⟨[],1⟩]) [] == []
example : ¬Unlock.Obtainable circle [] 3 :=
  Unlock.unreachable circle [] [] (by simp) (by decide) (by decide)

private def rules : List (Check Nat) :=
  [⟨"not zero",(· != 0)⟩,⟨"not one",(· != 1)⟩,⟨"not two",(· != 2)⟩]
#guard Check.solution rules [0,1,2,3] == some 3
example : ¬ ∃ s ∈ [0,1,2], ∀ r ∈ rules, r.test s = true :=
  (Check.inconsistent_iff ..).mp (by decide)

private def counter (limit : Nat) : Gamelib.System Nat Bool Nat :=
  ⟨0,fun s advance => if !advance then some ⟨s,[0]⟩
    else if s < limit then some ⟨s+1,[s+1]⟩ else none⟩

private def pairSystem := (counter 2).sync (counter 3)
private def safe : Check Nat := ⟨"capacity",(· < 2)⟩
private def checks : List (Check (Nat × Nat)) := [safe.on Prod.snd]
#guard ((counter 2).disagreement (counter 3) [false,true] 1).isNone
#guard (counter 2).disagreement (counter 3) [false,true] 2 == some ([true,true],true)
#guard (pairSystem.replay [true,true,true]).isNone
#guard (pairSystem.violation [false,true] 1 checks).isNone
#guard (pairSystem.violation [false,true] 4 checks).map Trace.actions == some [true,true]
#guard ((counter 2).violation [] 0 [⟨"start",fun _ => false⟩]).map Trace.actions == some []
#guard (Check.failures [safe.when (· != 2)] 2).isEmpty
#guard ((counter 1).counterexample [true,false] 2
  (fun t => t.outcome.signals != [0,1])).map Trace.actions == some [false,true]

private def limit : Contract Nat Bool Nat := ⟨"cap",fun _ _ out => out.state ≤ 1⟩
#guard ((counter 2).breach [false,true] 3 [limit]).map
  (fun (xs,f) => (xs,f.index,f.violations)) == some ([true,true],2,["cap"])

-- Compare against direct enumeration without using the search frontier.
private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [false,true].flatMap fun a => (words n).map (a :: ·)
private def direct (cap goal bound : Nat) :=
  ((List.range (bound+1)).flatMap words).find? fun xs =>
    ((counter cap).replay xs).any fun out => out.state == goal
example : (List.range 5).all (fun cap => (List.range 6).all fun goal =>
    (List.range 6).all fun bound =>
      (((counter cap).counterexample [false,true] bound (·.outcome.state != goal)).map
        Trace.actions == direct cap goal bound)) = true := by native_decide

end GamelibTest.Search
