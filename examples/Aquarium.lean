import Aquarium.Behavior
import Aquarium.Inventory
import Aquarium.Source
import Aquarium.Runtime
namespace Aquarium
open Data

def missingRefs := references.filter (!definitions.contains ·)
theorem references_resolve : missingRefs = [] := by native_decide

def sumParts (parts : List (List Nat)) :=
  [0,1,2].map fun i => (parts.map fun p => p[i]?.getD 0).sum

def timingOK : Bool :=
  let zonesOnly := budgets.filter (·.id != "len_main")
  zonesOnly.length == zones.length &&
    zonesOnly.all (fun b => b.parts.length == 4 && sumParts b.parts == b.totals) &&
    budgets.any fun b => b.id == "len_main" && sumParts (zonesOnly.map Budget.totals) == b.totals

theorem timing_consistent : timingOK = true := by native_decide

def inCanvas (b : Box) := b.width > 0 && b.height > 0 &&
  b.x + b.width ≤ 1920 && b.y + b.height ≤ 1080
theorem ui_fits : boxes.all inCanvas = true := by native_decide

def clipValid (c : Clip) := c.count > 0 && c.timesMs.all (· > 0) &&
  (c.id == "vis_anim_harin_flashlight" || !c.timesMs.isEmpty)

#guard clips.length == 14 && clips.all clipValid
#guard (clips.find? (·.id == "vis_anim_harin_hurt")).any fun c =>
  c.timesMs == [24*1000/60]
#guard Source.documents.length == 12
#guard (Source.documents.flatMap Source.Document.tables).all fun t =>
  t.rows.all fun (_,fields) => fields.length == t.columns.length

def allBonds := [false,true].flatMap fun j => [false,true].flatMap fun d =>
  [false,true].map fun q => Bond.mk (some j) (some d) (some q)

def outcomes := allBonds.flatMap fun b => [false,true].map fun r => b.finish r
#guard outcomes.count .together == 4 && outcomes.count .alone == 12
#guard allBonds.all fun b => checkpoints.any fun s => s.bond == b && s.index+1 == route.length

/-- A stuck non-terminal state and a missing target must both be reported. -/
private def bad : Gamelib.Progress Nat :=
  ⟨[0,1],fun n => if n == 0 then [0] else [2], fun _ => false, id⟩
#guard bad.faults == [0,1]

end Aquarium

namespace Aquarium
structure Plan where
  choices : Bond
  back : Bool
  deriving Repr

def plans := allBonds.flatMap fun b => [false,true].map fun r => Plan.mk b r

def Plan.select (p : Plan) (c : Choice) :=
  match c with
  | .jelly => p.choices.jelly.getD false
  | .deep => p.choices.deep.getD false
  | .quarantine => p.choices.quarantine.getD false

def replay (plan : Plan) (retry : Bool) (s : State) : List Task → List State
  | [] => []
  | task :: ts =>
    let pick := match task with
      | .choose c => plan.select c
      | .exit => plan.back
      | _ => false
    let attempts := match task with
      | .chase .. => if retry then [{s with failed := true},s] else []
      | .solve .. => if retry then [s] else []
      | _ => []
    match (advance s)[pick.toNat]? with
    | none => []
    | some t => attempts ++ t :: replay plan retry t ts

def validPlay (p : Plan) (retry : Bool) :=
  let xs := replay p retry start route
  let e := p.choices.finish p.back
  checkTrace e start xs && (xs.getLast?.any fun s => s.bond == p.choices) &&
    xs.countP (·.failed) == (if retry then 4 else 0) &&
    xs.length == route.length + (if retry then 22 else 0)

theorem all_routes_checked :
    plans.all (fun p => validPlay p false && validPlay p true) = true := by native_decide
end Aquarium

namespace Aquarium
open Data
theorem procedure_ids_resolve :
    stepRefs.all (fun id => stepIds.count id == 1) = true := by native_decide
end Aquarium
