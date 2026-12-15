import Gamelib.Presentation.Placement

namespace GamelibTest.Placement
open Gamelib

private def yaw : Rotation3 := {q := ⟨1,0,1,0⟩}
private def pitch : Rotation3 := {q := ⟨1,1,0,0⟩}
private def world : Rigid3 := ⟨⟨10,2,3⟩,yaw⟩

private def parts : Assembly String String Unit :=
  [⟨⟨"body","",()⟩,[⟨"left","arm"⟩,⟨"right","arm"⟩]⟩,
   ⟨⟨"arm","",()⟩,[⟨"tip","lamp"⟩]⟩,⟨⟨"lamp","",()⟩,[]⟩]

private def joint : String → String → String → Option Joint3
  | "body","left","arm" => some {socket := {position := ⟨-2,0,0⟩}}
  | "body","right","arm" => some {socket := {position := ⟨2,0,0⟩}}
  | "arm","tip","lamp" => some ⟨⟨⟨0,0,4⟩,pitch⟩,⟨⟨0,1,0⟩,yaw⟩⟩
  | _,_,_ => none

private def place (path : List String) := parts.placeAt joint "body" world path

#guard (place []).toOption == some (⟨"body","",()⟩,world)
#guard (place ["left","tip"]).toOption.any fun (asset,r) =>
  asset.id == "lamp" && r.point ⟨0,1,0⟩ == ⟨14,2,5⟩ && r.point ⟨1,1,0⟩ == ⟨14,1,5⟩
#guard (place ["right","tip"]).toOption.any fun (_,r) =>
  r.point ⟨0,1,0⟩ == ⟨14,2,1⟩
#guard match parts.placeAt joint "other" world ["tip"] with
  | .error (.missingRoot "other") => true
  | _ => false
#guard match place ["right","other"] with
  | .error (.missingSlot "arm" "other") => true
  | _ => false
#guard match parts.placeAt (fun _ _ _ => none) "body" world ["left"] with
  | .error (.missingJoint "body" "left" "arm") => true
  | _ => false
#guard match (parts ++ parts).placeAt joint "body" world [] with
  | .error (.invalid (_ :: _)) => true
  | _ => false

private def transforms : List Rigid3 :=
  [{},world,⟨⟨-3,2/7,4⟩,pitch⟩,⟨⟨1,2,3⟩,{q := ⟨1,2,3,4⟩}⟩]

#guard transforms.all fun parent => transforms.all fun socket => transforms.all fun pivot =>
  let child := parent.attach socket pivot
  [Vector3.mk 0 0 0,⟨-2,3/4,1⟩,⟨5,0,-9⟩].all fun v =>
    child.point (pivot.point v) == parent.point (socket.point v) &&
    child.inverse.point (child.point v) == v &&
    (world.compose (child.relativeTo world)).point v == child.point v &&
    (child.point v - child.point socket.position).normSq == (v - socket.position).normSq

private def paths : List (List String) :=
  [["left","tip"],[],["right"],["left","other"],["left"],["right","tip"],
   ["missing","tip"],["right","tip","other"],["left","tip"]]

private def result {E A : Type} : Except E A → Sum E A
  | .error e => .inl e
  | .ok x => .inr x

private def same (a : Assembly String String Unit) (root : String) (queries : List (List String)) :=
  let plan := a.preparePlacements root queries
  transforms.all fun pose =>
    [joint,fun _ _ _ => none,fun p s c =>
      (joint p s c).map fun j => {j with socket := pose.compose j.socket},
      fun p s c => if s == "left" then none else joint p s c].all fun frames =>
      (plan.run frames pose).map result ==
        queries.map (fun path => result (a.placeAt frames root pose path))

#guard same parts "body" paths
#guard same parts "body" paths.reverse
#guard same parts "body" []
#guard same parts "absent" paths
#guard same (parts ++ parts) "body" paths
#guard same parts "body" (List.replicate 16 ["left","tip"])

end GamelibTest.Placement
