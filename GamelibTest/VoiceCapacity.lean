import Gamelib.Time.VoiceLimits.Basic

namespace GamelibTest.VoiceCapacity
open Gamelib.VoicePool

private def infer : Nat → Except String CapacityMatch
  | 0 => .ok (.atLeast 2)
  | 1 => .ok (.atLeast 4)
  | 2 => .ok (.exact 3)
  | 3 => .ok (.exact 4)
  | 4 => .ok (.atLeast 4)
  | _ => .error "missing frame"

private def issue (scenes : List Nat) :=
  match CapacityMatch.shared infer scenes with
  | .error e => some e
  | .ok _ => none

#guard (CapacityMatch.shared infer []).toOption == some (.atLeast 0)
#guard (CapacityMatch.shared infer [0,1,4]).toOption == some (.atLeast 4)
#guard (CapacityMatch.shared infer [1,3,3,4]).toOption == some (.exact 4)
#guard issue [0,1,4,2,5] == some (.conflict 1 (.atLeast 4) 2 (.exact 3))
#guard issue [0,2,1] == some (.conflict 2 (.exact 3) 1 (.atLeast 4))
#guard issue [0,2,3] == some (.conflict 2 (.exact 3) 3 (.exact 4))
#guard issue [0,1,5,2] == some (.invalid 5 "missing frame")
#guard issue [5,1] == some (.invalid 5 "missing frame")

private def huge := 10^80
private def tailPass : Limits := ⟨#[true,false,true,false],true⟩
#guard tailPass.minimumMatching (.atLeast 1) == some 2
#guard tailPass.minimumMatching (.exact 1) == none
#guard tailPass.minimumMatching (.atLeast 3) == some 4
#guard tailPass.minimumMatching (.exact huge) == some huge
#guard tailPass.minimumMatching (.atLeast huge) == some huge
#guard ({tailPass with atPeak := false}).minimumMatching (.atLeast huge) == none

private def choices : List CapacityMatch :=
  (List.range 6).flatMap fun n => [.exact n,.atLeast n]

-- Every bound and every change of verdict falls below six.
private def compare (mask : Nat) (a b c : CapacityMatch) : Bool :=
  let limits : Limits := ⟨((List.range 5).map mask.testBit).toArray,mask.testBit 5⟩
  let result := (CapacityMatch.shared (fun x => (Except.ok (ε := Unit) x)) [a,b,c]).toOption
  let sizes := List.range 7
  let fits := fun n => a.accepts n && b.accepts n && c.accepts n
  (sizes.all fun n => result.any (·.accepts n) == fits n) &&
    result.bind limits.minimumMatching == sizes.find? fun n => fits n && limits.passes n

example : ((List.range 64).all fun mask => choices.all fun a => choices.all fun b =>
    choices.all (compare mask a b)) = true := by native_decide

end GamelibTest.VoiceCapacity
