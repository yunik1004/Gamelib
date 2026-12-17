import Gamelib.Presentation.Selection.Model
open Gamelib

private def plan : AssetPlan Nat Nat Bool where
  catalog := [⟨1,"frame",false⟩,⟨2,"light",true⟩]
  eligible slot a := a.id == slot
  relates left right a _ := left < right || a.content

#guard (plan.candidates 2).map Asset.id == [2]
#guard (plan.choices 0).isEmpty
#guard plan.compatible (1,⟨1,"frame",false⟩) (2,⟨2,"light",true⟩)
#guard !plan.compatible (1,⟨1,"frame",false⟩) (2,⟨2,"light",false⟩)
