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

example (target : Rigid3) :
    parts.placeAt joint "body" target ["right","other"] =
      .error (.missingSlot "arm" "other") :=
  (parts.placeAt_error_iff "body" joint ["right","other"] world target _).mp rfl

#guard Assembly.slideFraction 0 0 == 0
#guard Assembly.slideFraction 0 5 == 0
#guard Assembly.slideFraction 3 1 == 1/3
#guard Assembly.slideFraction 3 4 == 1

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

private def slides (parent slot child : String) : Option JointSlide := do
  let start ← joint parent slot child
  match slot with
  | "left" => return {start, socketEnd := ⟨2,0,0⟩}
  | "right" => return {start, socketEnd := ⟨-2,0,0⟩}
  | _ => return {start, socketEnd := ⟨1,2,0⟩, pivotEnd := ⟨3/4,-1,2⟩}

private def moving := Assembly.slideFrames slides

example (t : Rat) (lo : 0 ≤ t) (hi : t ≤ 1) (pose : Rigid3) :
    parts.MeetsContact "body" tips (moving t) pose := by
  apply (parts.slideContact_iff "body" tips slides).mp _ t lo hi pose
  rw [Assembly.firstContactIssue_eq]
  decide +kernel

#guard parts.contactIssue "body" {tips with maxGap := 0} (moving (1/2)) == none
#guard parts.contactIssue "body" tips (moving (5/4)) == some (.separated 36)
#guard parts.firstContactIssue "body" tips (Assembly.slideFrames (fun _ _ _ => none)) [0,1]
  == some (0,.left (.missingJoint "body" "left" "arm"))

-- The same endpoint argument fails for a rotating arm and a sliding target.
private def turn (t : Rat) (_ slot _ : String) : Option Joint3 :=
  if slot == "left" then
    some {socket := {rotation := Rotation3.identity.mix {q := ⟨0,0,0,1⟩} t}}
  else some {socket := {position := ⟨1-2*t,0,0⟩}}

private def meet : MountContact String := ⟨["left"],⟨1,0,0⟩,["right"],⟨0,0,0⟩,0⟩
#guard parts.firstContactIssue "body" meet turn [0,1] == none
#guard parts.contactIssue "body" meet (turn (1/2)) == some (.separated 1)

private def checkSlide (pose : Rigid3) (path : List String) (t : Rat) : Bool := Id.run do
  let point := fun u => (parts.placeAt (moving u) "body" pose path).toOption.map
    (fun x => x.2.point ⟨1/4,2,3⟩)
  let some p := point 0 | return false
  let some q := point 1 | return false
  return point t == some (p.lerp q t)

example : (transforms.all fun pose =>
    [[],["left"],["right"],tips.left,tips.right].all fun path =>
      (List.range 17).all fun n => checkSlide pose path (n/16)) = true := by native_decide

#guard (parts.closestSlide "body" tips slides).toOption == some ⟨1/2,0⟩
#guard (parts.closestSlide "body" tips (fun p s k => (joint p s k).map fun j => {start := j})).toOption
  == some ⟨0,16⟩
#guard match parts.closestSlide "body" {tips with right := ["unknown"]} slides with
  | .error (.right (.missingSlot "body" "unknown")) => true
  | _ => false
#guard match parts.closestSlide "body" tips (fun _ _ _ => none) with
  | .error (.left (.missingJoint "body" "left" "arm")) => true
  | _ => false

private def passBy (_ slot _ : String) : Option JointSlide :=
  if slot == "left" then some {
    start := {socket := {position := ⟨-1,0,1/4⟩}}, socketEnd := ⟨2,0,1/4⟩}
  else some {start := {socket := {}}}

private def range (r : Rat) : MountContact String :=
  ⟨["left"],⟨0,0,0⟩,["right"],⟨0,0,0⟩,r⟩

#guard (parts.closestSlide "body" (range (-1)) passBy).toOption == some ⟨1/3,1/16⟩
#guard parts.contactIssue "body" (range (1/4)) (Assembly.slideFrames passBy (1/3)) == none
#guard parts.contactIssue "body" (range (1/5)) (Assembly.slideFrames passBy (1/3)) ==
  some (.separated (1/16))

example (world : Rigid3) (r : Rat) :
    (∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧
      parts.MeetsContact "body" (range r) (Assembly.slideFrames passBy t) world) ↔
      0 ≤ r ∧ 1/16 ≤ r*r := by
  have ok : parts.closestSlide "body" (range r) passBy = .ok ⟨1/3,1/16⟩ := by
    change parts.closestSlide "body" (range 0) passBy = _
    have found : (parts.closestSlide "body" (range 0) passBy).toOption = some ⟨1/3,1/16⟩ := by
      decide +kernel
    cases h : parts.closestSlide "body" (range 0) passBy <;> simp_all [Except.toOption]
  exact parts.closestSlide_contact_iff "body" (range r) passBy ok world

-- On this grid the squared displacement is 0, 1, 2, 4, 5 or 8.
-- A grid of fortieths includes every minimizer with a unique fraction.
private def offsets : List Vector3 :=
  [-1,0,1].flatMap fun x => [-1,0,1].map fun y => ⟨x,y,1/4⟩

private def checkClosest (a b : Vector3) : Bool :=
  let sq := fun t => (a.lerp b t).normSq
  let best := (List.range 41).foldl (fun u (i : Nat) =>
    let t := (i : Rat)/40
    if sq t < sq u then t else u) 0
  a.closestFraction b == best

example : (offsets.all fun a => offsets.all (checkClosest a)) = true := by native_decide

private def ticksFor (r : Rat) (n : Nat) :=
  (parts.slideContactTicks "body" (range r) passBy n).toOption

#guard ticksFor (1/4) 12 == some (some (4,4))
#guard ticksFor (1/4) 10 == some none
#guard ticksFor (1/4) 0 == some none
#guard ticksFor 2 0 == some (some (0,0))
#guard ticksFor (5/4) 12 == some (some (0,8))
#guard ticksFor (1/4) 3000000000 == some (some (1000000000,1000000000))
#guard (parts.slideContactTicks "body" {tips with maxGap := 1} slides 16).toOption ==
  some (some (6,10))
#guard match parts.slideContactTicks "missing" (range (-1)) passBy 0 with
  | .error (.negativeLimit r) => r == -1
  | _ => false
#guard match parts.slideContactTicks "body" {tips with right := ["unknown"]} slides 1 with
  | .error (.right (.missingSlot "body" "unknown")) => true
  | _ => false

-- Scan all ticks independently, using scaled coordinates so the reference
-- comparison needs no division. The right point stays at the origin.
private def checkTicks (x y r : Rat) (ticks : Nat) : Bool := Id.run do
  let motion := fun (_ slot _ : String) =>
    if slot == "left" then some ({
      start := {socket := {position := ⟨x,1/2,0⟩}}, socketEnd := ⟨y,1/2,0⟩} : JointSlide)
    else some {start := {socket := {}}}
  let .ok found := parts.slideContactTicks "body" (range r) motion ticks | return false
  let n : Rat := max 1 ticks
  let hits := (List.range (ticks+1)).filter fun (i : Nat) =>
    let u := x*(n-i) + y*i
    u*u + n*n/4 ≤ r*r*n*n
  let reported := (List.range (ticks+1)).filter fun i =>
    found.any fun (lo,hi) => lo ≤ i && i ≤ hi
  return hits == reported && found == (hits.head?.bind fun l => hits.getLast?.map (l,·))

example : ([-2,-1,0,1,2].all fun x => [-2,-1,0,1,2].all fun y =>
    [0,1/2,1,3].all fun r => (List.range 9).all (checkTicks x y r)) = true := by native_decide

private def trigger (r : Rat) (n : Nat) :=
  (parts.firstSlideContact "body" (range r) passBy n).toOption

#guard trigger (1/4) 10 == some (some (4,1/3))
#guard trigger (1/4) 12 == some (some (4,1/3))
#guard trigger (1/4) 3000000001 == some (some (1000000001,1/3))
#guard trigger (1/4) 0 == some none
#guard trigger 2 0 == some (some (0,0))
#guard trigger (1/5) 10 == some none
#guard trigger (1/2) 10 == some (some (2,1/5))
#guard (parts.firstSlideContact "body" {tips with maxGap := 0} slides 3).toOption ==
  some (some (2,1/2))
#guard match parts.firstSlideContact "missing" (range (-1)) passBy 10 with
  | .error (.negativeLimit r) => r == -1
  | _ => false
#guard match parts.firstSlideContact "body" tips (fun _ _ _ => none) 10 with
  | .error (.left (.missingJoint "body" "left" "arm")) => true
  | _ => false

-- On one axis a crossing has occurred iff the interval spanned by the
-- initial and current positions intersects the trigger interval.
private def checkTrigger (x y r : Rat) (ticks : Nat) : Bool := Id.run do
  let motion := fun (_ slot _ : String) =>
    if slot == "left" then some ({
      start := {socket := {position := ⟨x,0,0⟩}}, socketEnd := ⟨y,0,0⟩} : JointSlide)
    else some {start := {socket := {}}}
  let .ok found := parts.firstSlideContact "body" (range r) motion ticks | return false
  let atTime := fun t => x + (y-x)*t
  let n : Rat := max 1 ticks
  let expected := (List.range (ticks+1)).find? fun (i : Nat) =>
    let z := atTime (i/n)
    min x z ≤ r && -r ≤ max x z
  if found.map Prod.fst != expected then return false
  let some (k,t) := found | return true
  return -r ≤ atTime t && atTime t ≤ r && t*n ≤ k &&
    (if k == 0 then t == 0 else (k : Rat)-1 < t*n)

example : ([-2,-1,0,1,2].all fun x => [-2,-1,0,1,2].all fun y =>
    [0,1/3,1,3].all fun r => (List.range 9).all (checkTrigger x y r)) = true := by native_decide

end GamelibTest.Placement
