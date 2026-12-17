import Gamelib.Verification.Activation.Budget

namespace GamelibTest.ActivationBudget
open Gamelib

private def panel : Panel Nat Bool Unit Nat where
  viewport := ⟨0,0,120,40⟩
  widgets := (List.range 3).map fun i =>
    {id := i, frame := ⟨40*i,0,40,40⟩, handle := fun _ _ => none}

private def game : System Bool Nat Nat where
  initial := false
  step openMenu a :=
    if (openMenu && a < 2) || (!openMenu && a == 2) then some ⟨true,[a,7]⟩ else none

private abbrev Plan := FocusPlan Nat Bool String Nat
private def pad : Plan where
  moves _ := [⟨0,"right",1⟩,⟨1,"right",2⟩,⟨1,"left",0⟩,⟨2,"left",1⟩]
  activate _ i k := if k == "ok" then some i else none

private def keys := ["left","right","ok"]
private def need (n : Nat) (openMenu : Bool) := if openMenu then [(0,n),(1,2)] else [(2,3)]
private def diagnose (n depth : Nat) :=
  (panel.diagnoseActivationBudget game pad 2 keys (need n) depth).toOption

-- At depth zero, the opening focus still needs one press to activate.
#guard (panel.diagnoseActivationBudget game pad 2 keys (fun _ => [(2,0)]) 0).toOption ==
  some (.found [] (false,2) ⟨2,0,.found ["ok"]⟩)

-- The opening screen passes. The first press changes the requirements.
#guard diagnose 2 0 == some .cutoff
#guard diagnose 2 1 ==
  some (.found ["ok"] (true,2) ⟨0,2,.found ["left","left","ok"]⟩)
#guard diagnose 3 6 == some .unreachable
#guard (panel.diagnoseActivationBudget game pad 2 ["ok"] (need 5) 1).toOption ==
  some (.found ["ok"] (true,2) ⟨0,5,.unreachable⟩)
#guard (panel.diagnoseActivationBudget game pad 2 [] (fun _ => []) 0).toOption ==
  some .unreachable

-- Even an action at the current widget needs one press. Preserve duplicate requirements.
private def localIssue (plan : Plan) (rows : List (Nat × Nat)) :=
  panel.activationBudgetIssue? game plan keys (fun _ => rows) (true,0)

#guard localIssue pad [] == none
#guard localIssue pad [(0,1),(0,0),(1,1)] == some ⟨0,0,.found ["ok"]⟩
#guard localIssue pad [(1,1),(0,0)] == some ⟨1,1,.found ["right","ok"]⟩
#guard localIssue pad [(1,2),(0,1)] == none
#guard localIssue pad [(2,10)] == some ⟨2,10,.unreachable⟩

-- A blocked move consumes the key. Restoring focus outside the panel also fails.
#guard localIssue {pad with moves := fun _ => [⟨0,"ok",9⟩]} [(0,1)] ==
  some ⟨0,1,.unreachable⟩
#guard localIssue {pad with restore := fun _ _ _ _ => 9} [(1,2)] ==
  some ⟨1,2,.unreachable⟩

private def setupError (p : Panel Nat Bool Unit Nat) (start : Nat) :=
  match p.diagnoseActivationBudget game pad start keys (need 3) 0 with
  | .error issue => some issue
  | .ok _ => none

#guard setupError panel 3 == some (.unavailable 3)
#guard setupError {panel with widgets := panel.widgets ++ panel.widgets} 3 == some .invalidPanel

-- Compare the shortest activation cost with the distance along the row plus confirmation.
private def compare (i a n : Nat) : Bool :=
  let issue := panel.activationBudgetIssue? game pad keys (fun _ => [(a,n)]) (true,i)
  let presses := i - a + (a - i) + 1
  match issue with
  | none => presses ≤ n
  | some ⟨_,_,.found path⟩ => path.length == presses && n < presses
  | _ => false

#guard (List.range 3).all fun i => (List.range 2).all fun a => (List.range 5).all (compare i a)

end GamelibTest.ActivationBudget
