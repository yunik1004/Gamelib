import Lean.Elab.Command
import Gamelib.Tactic.DesignTrace

namespace TraceExample

def base : Nat := 4
def cost := base * 2
abbrev allowed (n : Nat) := n ≥ cost
theorem ready : allowed 9 := by unfold allowed; decide

end TraceExample

open Lean Gamelib.DesignDoc
run_cmd do
  let env ← getEnv
  let trace n := capture env [`TraceExample] [``TraceExample.ready,``TraceExample.ready] n
  let .ok rows := trace 4 | throwError "expected four declarations"
  unless rows.length == 4 do throwError "missed or repeated declaration"
  let .error (.budget _) := trace 3 | throwError "expected a cutoff"
  let .error (.outside _) := capture env [`TraceExample] [``Nat] | throwError "outside"
  let .error (.unknown _) := capture env [`TraceExample] [`TraceExample.unknown]
    | throwError "missing"
  let .ok saved := fromJson? (α := List Source) (toJson rows) | throwError "decode"
  unless saved == rows do throwError "changed during JSON round trip"
  let previous := saved.map fun x =>
    if x.key == "TraceExample.base" then {x with revision := "old"} else x
  let .ok changes := diff (attach previous) (attach rows) | throwError "broken references"
  unless changes.affected.contains ("TraceExample.ready",2) do
    throwError "unexpected dependency path {repr changes.affected}"
  let checks : Gamelib.RuleSuite String Nat :=
    ⟨[("TraceExample.allowed",⟨"cost",fun n => decide (TraceExample.allowed n)⟩),
      ("unrelated",⟨"other",fun _ => false⟩)]⟩
  let selected := checks.affected changes
  unless selected.audit [("low",7),("exact",8)] == [("low","TraceExample.allowed","cost")] do
    throwError "incorrect selection"
