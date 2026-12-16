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

-- The two instances share an asset ID but have different world poses.
private def tips : MountContact String :=
  ⟨["left","tip"],⟨0,1,0⟩,["right","tip"],⟨0,1,0⟩,4⟩

#guard parts.contactIssue "body" tips joint == none
#guard parts.contactIssue "body" {tips with maxGap := 399/100} joint == some (.separated 16)
#guard parts.contactIssue "body" {tips with maxGap := 0, right := tips.left} joint == none
#guard parts.contactIssue "body" {tips with right := ["absent"]} joint ==
  some (.right (.missingSlot "body" "absent"))
#guard parts.contactIssue "absent" {tips with maxGap := -1} joint == some (.negativeLimit (-1))
#guard parts.contactIssue "absent" tips joint == some (.left (.missingRoot "absent"))
#guard match (parts ++ parts).contactIssue "body" tips joint with
  | some (.left (.invalid (_ :: _))) => true
  | _ => false

private def drift (n : Nat) (p s k : String) : Option Joint3 :=
  if s != "right" then joint p s k else
  if n == 7 then none else some {socket := {position := ⟨2,n/2,0⟩}}

#guard parts.firstContactIssue "body" tips drift [0,0,3,2,7] == some (3,.separated (73/4))
#guard parts.firstContactIssue "body" tips drift [0,7,1] ==
  some (7,.right (.missingJoint "body" "right" "arm"))
#guard parts.firstContactIssue "absent" tips drift [] == none
#guard parts.firstContactIssue "body" tips drift [0,0] == none

-- Compare with direct world-space measurements, including rotated pivots.
private def checkGap (pose : Rigid3) (tick : Nat) (limit : Rat) : Bool := Id.run do
  let c := {tips with maxGap := limit, leftPoint := ⟨2,1,3/4⟩}
  let .ok (_,p) := parts.placeAt (drift tick) "body" pose c.left | return false
  let .ok (_,q) := parts.placeAt (drift tick) "body" pose c.right | return false
  let d := (p.point c.leftPoint - q.point c.rightPoint).normSq
  let expected := if d ≤ limit * limit then none else some (tick,ContactIssue.separated d)
  return parts.firstContactIssue "body" c drift [tick] == expected

example : (transforms.all fun pose => (List.range 7).all fun tick =>
    [0,1/8,1,2,3,4,5,10].all (checkGap pose tick)) = true := by native_decide

end GamelibTest.Placement
