import Gamelib.Space.Interpolation
import Gamelib.Verification.Reachability

namespace Gamelib.CameraRig

instance : Hashable Shot where
  hash s := hash (s.zoom.value,s.origin)

/-- Inclusive per-transition limits in world units and pixels per world unit. -/
structure CameraLimits where
  pan : Option Rat := none
  zoomChange : Option Rat := none
  deriving Repr, DecidableEq

variable {Id : Type} (rig : CameraRig) (targets : List (Target Id)) (overlays : List Rect)
  (limits : CameraLimits)

def SafeLeg (a b : Shot) : Prop :=
  (∀ d ∈ limits.pan, a.panDistance b ≤ d) ∧
  (∀ d ∈ limits.zoomChange, b.zoom.distance a.zoom.value ≤ d) ∧
  a.Valid rig targets overlays ∧ b.Valid rig targets overlays ∧
  ∀ subject ∈ targets, ∀ panel ∈ overlays, ∀ t : Rat, 0 < t → t < 1 →
    ¬((a.transition b subject.world).sample t).Overlaps (.ofRect panel)

def checkLeg (a b : Shot) : Bool :=
  limits.pan.all (fun d => a.panDistance b ≤ d) &&
  limits.zoomChange.all (fun d => b.zoom.distance a.zoom.value ≤ d) &&
  rig.checkTransition a b targets overlays

theorem checkLeg_iff (a b : Shot) :
    rig.checkLeg targets overlays limits a b ↔ rig.SafeLeg targets overlays limits a b := by
  simp [checkLeg,SafeLeg,checkTransition_iff,and_assoc,Option.all_eq_true]

/-- The path lists arrivals, excluding the initial shot. -/
def SafePath (last : Shot) : Shot → List Shot → Prop
  | first, [] => first = last ∧ first.Valid rig targets overlays
  | first, next::rest => rig.SafeLeg targets overlays limits first next ∧
      SafePath last next rest

theorem SafePath.endpoints {first last : Shot} {path : List Shot}
    (safe : rig.SafePath targets overlays limits last first path) :
    first.Valid rig targets overlays ∧ last.Valid rig targets overlays := by
  induction path generalizing first with
  | nil =>
    obtain ⟨rfl,valid⟩ := safe
    exact ⟨valid,valid⟩
  | cons next rest ih => exact ⟨safe.1.2.2.1,(ih safe.2).2⟩

def cameraSystem (first : Shot) : System Shot Shot Empty where
  initial := first
  step a b := if rig.checkLeg targets overlays limits a b then some ⟨b,[]⟩ else none

private def arrived (last current : Shot) :=
  current == last && current.check rig targets overlays

private theorem reaches_iff (first last : Shot) (choices path : List Shot) :
    (rig.cameraSystem targets overlays limits first).Reaches choices
      (rig.arrived targets overlays last) path ↔
    (∀ s ∈ path, s ∈ choices) ∧ rig.SafePath targets overlays limits last first path := by
  apply and_congr_right
  intro allowed
  clear allowed
  let m := rig.cameraSystem targets overlays limits first
  suffices ∀ a, (∃ out, m.runFrom a path = some out ∧
      rig.arrived targets overlays last out.state) ↔
        rig.SafePath targets overlays limits last a path from this first
  induction path with
  | nil => intro a; simp [System.runFrom,arrived,SafePath,Shot.check_iff]
  | cons b rest ih =>
    intro a
    by_cases ok : rig.checkLeg targets overlays limits a b
    · have step : m.step a b = some ⟨b,[]⟩ := by simp [m,cameraSystem,ok]
      rw [SafePath,← checkLeg_iff,ok,← ih b]
      cases run : m.runFrom b rest <;> simp [System.runFrom,step,run]
    · have step : m.step a b = none := by simp [m,cameraSystem,ok]
      simp [System.runFrom,step,SafePath,← checkLeg_iff,ok]

/-- Try the destination first, then the supplied intermediate shots. -/
def cameraRoute (first last : Shot) (via : List Shot) (limit : Nat) : RouteResult Shot :=
  if first.check rig targets overlays && last.check rig targets overlays then
    (rig.cameraSystem targets overlays limits first).findRoute (last::via) limit
      (rig.arrived targets overlays last)
  else .unreachable

theorem cameraRoute_spec (first last : Shot) (via : List Shot) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ s ∈ path, s ∈ last::via) ∧
      rig.SafePath targets overlays limits last first path) limit
      (rig.cameraRoute targets overlays limits first last via limit) := by
  unfold cameraRoute
  split
  · exact RouteResult.Spec.transfer
      ((rig.cameraSystem targets overlays limits first).findRoute_sound
        (actions := last::via) (limit := limit) (goal := rig.arrived targets overlays last) rfl)
      (rig.reaches_iff targets overlays limits first last (last::via))
  · rename_i bad
    intro path valid
    apply bad
    simpa only [Bool.and_eq_true,Shot.check_iff] using
      SafePath.endpoints rig targets overlays limits valid.2

private def outsideCorners (r : Rect) : List Point2 :=
  if r.width = 0 ∨ r.height = 0 then []
  else
    let left := r.x - 1
    let right := r.x + r.width
    let top := r.y - 1
    let bottom := r.y + r.height
    [(left,top),(right,top),(left,bottom),(right,bottom)]

/-- Candidate origins just outside each blocked rectangle on each zoom grid.
Keep only shots that satisfy all endpoint constraints. -/
def detours (levels : List Zoom) : List Shot :=
  let candidates := levels.flatMap fun z =>
    targets.flatMap fun subject =>
      overlays.flatMap fun panel =>
        let blocked := blockedOrigins (z.target subject).world (Zoom.rect z.units panel)
        (outsideCorners blocked).map (Shot.mk z)
  candidates.eraseDups.filter fun s => s.check rig targets overlays

theorem detours_valid {levels : List Zoom} {s : Shot}
    (member : s ∈ rig.detours targets overlays levels) :
    s.zoom ∈ levels ∧ s.Valid rig targets overlays := by
  obtain ⟨candidate,valid⟩ := List.mem_filter.mp member
  refine ⟨?_,(Shot.check_iff _ _ _ _).mp valid⟩
  obtain ⟨z,m,rest⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp candidate)
  obtain ⟨_,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨_,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp rest
  exact m

/-- Expand only the parts of each grid that satisfy all placement constraints. -/
def gridShots (levels : List Zoom) : List Shot :=
  levels.eraseDups.flatMap fun z =>
    let regions := (z.grid rig).clearRegions (targets.map z.target)
      (overlays.map (Zoom.rect z.units))
    (regions.flatMap Rect.points).map (Shot.mk z)

theorem mem_gridShots (levels : List Zoom) (s : Shot) :
    s ∈ rig.gridShots targets overlays levels ↔
      s.zoom ∈ levels ∧ s.Valid rig targets overlays := by
  obtain ⟨z,p⟩ := s
  simp only [gridShots,List.mem_flatMap,List.mem_eraseDups,List.mem_map,Shot.mk.injEq,
    Rect.mem_points,clearRegions_iff,Shot.Valid]
  simp [and_assoc,and_comm,and_left_comm]

theorem SafePath.valid {first last : Shot} {path : List Shot}
    (safe : rig.SafePath targets overlays limits last first path) :
    ∀ s ∈ path, s.Valid rig targets overlays := by
  induction path generalizing first with
  | nil => simp
  | cons next rest ih =>
    exact List.forall_mem_cons.mpr ⟨safe.1.2.2.2.1,ih safe.2⟩

/-- All intermediate origins on the listed zoom grids. Endpoints may use other scales. -/
def GridPath (first last : Shot) (levels : List Zoom) (path : List Shot) :=
  (∀ s ∈ path, s = last ∨ s.zoom ∈ levels) ∧ rig.SafePath targets overlays limits last first path

private def clipAxis (base width : Nat) (center radius : Rat) (scale : Nat) : Nat × Nat :=
  let lo := max base ((center-radius)*scale).ceil.toNat
  let hi := min (base+width) (((center+radius)*scale).floor+1).toNat
  (lo,hi-lo)

private theorem clipAxis_iff (base width n : Nat) (c r : Rat) {k : Nat} (pos : 0 < k) :
    let interval := clipAxis base width c r k
    (interval.1 ≤ n ∧ n < interval.1+interval.2) ↔
      (base ≤ n ∧ n < base+width) ∧ c-r ≤ (n : Rat)/k ∧ (n : Rat)/k ≤ c+r := by
  have positive := Rat.natCast_pos.mpr pos
  have lo : ((c-r)*k).ceil.toNat ≤ n ↔ c-r ≤ (n : Rat)/k := by
    rw [Int.toNat_le,Rat.ceil_le_iff,Rat.intCast_natCast,← Rat.not_lt (a := (n : Rat)/k),
      Rat.div_lt_iff positive,Rat.not_lt]
  have hi : n < (((c+r)*k).floor+1).toNat ↔ (n : Rat)/k ≤ c+r := by
    rw [← Rat.not_lt (a := c+r),Rat.lt_div_iff positive,Rat.not_lt,← Rat.intCast_natCast n,
      ← Rat.le_floor_iff]
    omega
  rw [← lo,← hi]
  simp only [clipAxis]
  omega

private def crop (a : Shot) (z : Zoom) (radius : Rat) (r : Rect) : Rect :=
  let x := clipAxis r.x r.width a.worldOrigin.1 radius z.pixels
  let y := clipAxis r.y r.height a.worldOrigin.2 radius z.pixels
  ⟨x.1,y.1,x.2,y.2⟩

private theorem crop_contains {a b : Shot} {radius : Rat} {r : Rect}
    (near : a.panDistance b ≤ radius) (inside : r.contains b.origin) :
    (crop a b.zoom radius r).contains b.origin := by
  rw [Shot.panDistance_world] at near
  simp only [Rect.contains,decide_eq_true_eq,crop] at inside ⊢
  have x := clipAxis_iff r.x r.width b.origin.1 a.worldOrigin.1 radius b.zoom.pixels_pos
  have y := clipAxis_iff r.y r.height b.origin.2 a.worldOrigin.2 radius b.zoom.pixels_pos
  simp only [Shot.worldOrigin] at *
  grind

private def nearby (a : Shot) (radius : Rat) (z : Zoom) (r : Rect) : List Shot :=
  let box := crop a z radius r
  if box.width = 0 then [] else box.points.map (Shot.mk z)

private def neighbors (last : Shot) (levels : List Zoom) (radius : Rat) : Shot → List Shot :=
  let grids := levels.eraseDups.map fun z =>
    (z,(z.grid rig).clearRegions (targets.map z.target) (overlays.map (Zoom.rect z.units)))
  fun a => last :: grids.flatMap fun (z,regions) =>
    if limits.zoomChange.all (fun d => z.distance a.zoom.value ≤ d) then
      regions.flatMap (nearby a radius z)
    else []

private theorem neighbors_iff {a b : Shot} (leg : rig.SafeLeg targets overlays limits a b)
    {radius : Rat} (cap : limits.pan = some radius) (last : Shot) (levels : List Zoom) :
    b ∈ rig.neighbors targets overlays limits last levels radius a ↔
      b = last ∨ b.zoom ∈ levels := by
  rw [neighbors,List.mem_cons]
  apply or_congr_right
  simp only [List.mem_flatMap,List.mem_map,List.mem_eraseDups]
  constructor
  · rintro ⟨_,⟨z,m,rfl⟩,hit⟩
    dsimp only at hit
    split at hit
    · obtain ⟨r,_,inBox⟩ := List.mem_flatMap.mp hit
      simp only [nearby] at inBox
      split at inBox
      · contradiction
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp inBox
      exact m
    · contradiction
  · intro m
    refine ⟨_,⟨b.zoom,m,rfl⟩,?_⟩
    have zoom : limits.zoomChange.all (fun d => b.zoom.distance a.zoom.value ≤ d) := by
      simpa [Option.all_eq_true] using leg.2.1
    dsimp only
    rw [ite_eq_left zoom]
    obtain ⟨r,mem,inside⟩ := (clearRegions_iff _ _ _ _).mpr leg.2.2.2.1
    have hit := crop_contains (leg.1 radius cap) inside
    apply List.mem_flatMap.mpr
    refine ⟨r,mem,?_⟩
    have width : (crop a b.zoom radius r).width ≠ 0 := by simp [Rect.contains] at hit; omega
    simp only [nearby,ite_eq_right width]
    exact List.mem_map.mpr ⟨b.origin,(Rect.mem_points _ _).mpr hit,rfl⟩

private theorem local_iff (first last : Shot) (levels : List Zoom) {radius : Rat}
    (cap : limits.pan = some radius) (path : List Shot) :
    (rig.cameraSystem targets overlays limits first).ReachesBy
      (rig.neighbors targets overlays limits last levels radius)
      (rig.arrived targets overlays last) path ↔
    rig.GridPath targets overlays limits first last levels path := by
  let m := rig.cameraSystem targets overlays limits first
  let choices := rig.neighbors targets overlays limits last levels radius
  have eq := rig.reaches_iff targets overlays limits first last path path
  simp only [System.Reaches,imp_self,implies_true,true_and] at eq
  unfold System.ReachesBy GridPath
  rw [eq]
  apply and_congr_left
  intro safe
  suffices ∀ a, rig.SafePath targets overlays limits last a path →
      (m.Permitted choices a path ↔ ∀ s ∈ path, s = last ∨ s.zoom ∈ levels) from this first safe
  clear eq safe
  induction path with
  | nil => simp [System.Permitted]
  | cons b rest ih =>
    intro a valid
    have step : m.step a b = some ⟨b,[]⟩ := by
      simp [m,cameraSystem,checkLeg_iff,valid.1]
    have edge : b ∈ choices a ↔ b = last ∨ b.zoom ∈ levels :=
      rig.neighbors_iff targets overlays limits valid.1 cap last levels
    simp only [System.Permitted,edge,step,Option.some.injEq,forall_eq',List.forall_mem_cons,
      ih b valid.2]

/-- Skip grid expansion when no intermediate shot is necessary or an endpoint fails. -/
def gridRoute (first last : Shot) (levels : List Zoom) (limit : Nat) : RouteResult Shot :=
  if first.check rig targets overlays && last.check rig targets overlays then
    if first = last then .found []
    else if 0 < limit && rig.checkLeg targets overlays limits first last then .found [last]
    else if limit ≤ 1 then .cutoff
    else match limits.pan with
      | some radius => (rig.cameraSystem targets overlays limits first).findRouteBy
          (rig.neighbors targets overlays limits last levels radius) limit
          (rig.arrived targets overlays last)
      | none => rig.cameraRoute targets overlays limits first last
          (rig.gridShots targets overlays levels) limit
  else .unreachable

theorem gridRoute_spec (first last : Shot) (levels : List Zoom) (limit : Nat) :
    RouteResult.Spec (rig.GridPath targets overlays limits first last levels) limit
      (rig.gridRoute targets overlays limits first last levels limit) := by
  unfold gridRoute
  split
  · rename_i ok
    simp only [Bool.and_eq_true,Shot.check_iff] at ok
    split
    · rename_i same
      exact ⟨⟨by simp,⟨same,ok.1⟩⟩,Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
    · rename_i different
      split
      · rename_i direct
        simp only [Bool.and_eq_true,checkLeg_iff,decide_eq_true_eq] at direct
        refine ⟨⟨by simp,⟨direct.2,rfl,ok.2⟩⟩,direct.1,fun other safe => ?_⟩
        cases other with
        | nil => exact absurd safe.2.1 different
        | cons => simp
      · rename_i blocked
        split
        · rename_i short
          simp only [Bool.and_eq_true,checkLeg_iff,decide_eq_true_eq] at blocked
          intro path valid
          match path with
          | [] => exact absurd valid.2.1 different
          | [a] =>
            have eq : a = last := valid.2.2.1
            have clear : rig.SafeLeg targets overlays limits first last := eq ▸ valid.2.1
            simp only [List.length_singleton]
            apply Nat.lt_of_not_ge
            intro h
            exact blocked ⟨h,clear⟩
          | _::_::_ => simp only [List.length_cons]; omega
        · cases cap : limits.pan with
          | some radius =>
            exact RouteResult.Spec.transfer
              ((rig.cameraSystem targets overlays limits first).findRouteBy_sound
                (actions := rig.neighbors targets overlays limits last levels radius)
                (goal := rig.arrived targets overlays last) (limit := limit) rfl)
              (rig.local_iff targets overlays limits first last levels cap)
          | none =>
            apply RouteResult.Spec.transfer (rig.cameraRoute_spec targets overlays limits first last _ limit)
            intro path
            apply and_congr_left
            intro safe
            have valid := SafePath.valid rig targets overlays limits safe
            simp only [List.mem_cons,mem_gridShots]
            grind
  · rename_i invalid
    simp only [Bool.and_eq_true,Shot.check_iff] at invalid
    intro path valid
    exact invalid (SafePath.endpoints rig targets overlays limits valid.2)

end Gamelib.CameraRig
