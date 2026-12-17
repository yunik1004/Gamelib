import Gamelib.Space.Basic
import Gamelib.Logic.Bands.Fitting

namespace Gamelib

/-- A fixed-size 2D viewport translated inside a world rectangle. -/
structure CameraRig where
  bounds : Rect
  size : Point2
  deriving Repr, DecidableEq

namespace CameraRig

inductive Axis where
  | horizontal | vertical
  deriving Repr, DecidableEq

/-- Keep the entire world rectangle inside a screen-local window. -/
structure Target (Id : Type) where
  id : Id
  world : Rect
  window : Rect
  deriving Repr, DecidableEq

inductive Constraint (Id : Type) where
  | bounds
  | target (subject : Target Id)
  deriving Repr, DecidableEq

variable {Id : Type} (rig : CameraRig)

def screen : Rect := ⟨0,0,rig.size.1,rig.size.2⟩

def viewport (origin : Point2) : Rect :=
  ⟨origin.1,origin.2,rig.size.1,rig.size.2⟩

def atOrigin (origin : Point2) (window : Rect) : Rect :=
  {window with x := origin.1 + window.x, y := origin.2 + window.y}

/-- Only points in the viewport have screen coordinates. -/
def camera (origin : Point2) : Camera Point2 (Option Point2) where
  visible p := (rig.viewport origin).contains p
  projection := ⟨fun p => if (rig.viewport origin).contains p then
    some (p.1-origin.1,p.2-origin.2) else none⟩

theorem project_iff (origin world localPt : Point2) :
    (rig.camera origin).projection.apply world = some localPt ↔
      rig.screen.contains localPt ∧ (rig.viewport origin).offset localPt = world := by
  by_cases visible : (rig.viewport origin).contains world
  all_goals simp only [camera,visible,↓reduceIte]
  all_goals simp only [Rect.contains,decide_eq_true_eq] at *
  all_goals simp [screen,viewport,Rect.offset,Prod.ext_iff] at * <;> omega

def Fits (targets : List (Target Id)) (origin : Point2) : Prop :=
  rig.bounds.fits (rig.viewport origin) ∧ ∀ t ∈ targets,
    rig.screen.fits t.window ∧ (atOrigin origin t.window).fits t.world

def Axis.coord (axis : Axis) (p : Point2) :=
  match axis with
  | .horizontal => p.1
  | .vertical => p.2

private def Axis.start (axis : Axis) (r : Rect) := axis.coord (r.x,r.y)
private def Axis.span (axis : Axis) (r : Rect) := axis.coord (r.width,r.height)

private def limit (axis : Axis) (rule : Constraint Id) : Band (Constraint Id) :=
  let size := axis.coord rig.size
  let impossible : Band (Constraint Id) := ⟨"",0,some 0,rule⟩
  match rule with
  | .bounds =>
    let start := axis.start rig.bounds
    if size == 0 then impossible
    else ⟨"",start,some (start + axis.span rig.bounds + 1 - size),rule⟩
  | .target t =>
    let x := axis.start t.world
    let w := axis.span t.world
    let u := axis.start t.window
    let v := axis.span t.window
    if w = 0 ∨ v = 0 ∨ size < u+v then impossible
    else ⟨"",x+w-(u+v),some (x+1-u),rule⟩

private def limits (targets : List (Target Id)) :=
  [Axis.horizontal,.vertical].flatMap fun axis =>
    (Constraint.bounds :: targets.map Constraint.target).map fun r => (axis,rig.limit axis r)

private theorem limit_output (axis : Axis) (r : Constraint Id) : (rig.limit axis r).output = r := by
  cases r <;> simp [limit] <;> split <;> rfl

private theorem limits_iff (targets : List (Target Id)) (p : Point2) :
    (∀ a b, (a,b) ∈ rig.limits targets → b.accepts (a.coord p)) ↔ rig.Fits targets p := by
  have both (r : Constraint Id) :
      ((rig.limit .horizontal r).accepts p.1 ∧ (rig.limit .vertical r).accepts p.2) ↔
        match r with
        | .bounds => rig.bounds.fits (rig.viewport p) = true
        | .target t => rig.screen.fits t.window ∧ (atOrigin p t.window).fits t.world := by
    cases r with
    | bounds =>
      by_cases x : rig.size.1 = 0 <;> by_cases y : rig.size.2 = 0 <;>
        simp only [Rect.fits,Bool.and_eq_true,decide_eq_true_eq] <;>
        simp [limit,Axis.start,Axis.span,Axis.coord,viewport,x,y,Band.accepts] <;> omega
    | target t =>
      by_cases x : t.world.width = 0 ∨ t.window.width = 0 ∨ rig.size.1 < t.window.x+t.window.width <;>
        by_cases y : t.world.height = 0 ∨ t.window.height = 0 ∨ rig.size.2 < t.window.y+t.window.height <;>
        simp only [Rect.fits,Bool.and_eq_true,decide_eq_true_eq] <;>
        simp only [limit,Axis.start,Axis.span,Axis.coord,
          screen,atOrigin,x,y,↓reduceIte] <;> simp [Band.accepts] <;> omega
  unfold Fits
  constructor
  · intro h
    have req (r : Constraint Id) (m : r ∈ Constraint.bounds :: targets.map Constraint.target) :=
      (both r).mp ⟨h .horizontal _ (List.mem_flatMap.mpr
        ⟨.horizontal,by simp,List.mem_map_of_mem m⟩),h .vertical _ (List.mem_flatMap.mpr
        ⟨.vertical,by simp,List.mem_map_of_mem m⟩)⟩
    exact ⟨req .bounds (by simp),fun t ht => req (.target t) (by simp [ht])⟩
  · rintro ⟨bounds,all⟩ a b m
    obtain ⟨axis,_,inside⟩ := List.mem_flatMap.mp m
    obtain ⟨r,mem,eq⟩ := List.mem_map.mp inside
    cases eq
    have ok := (both r).mpr (by
      rcases List.mem_cons.mp mem with rfl | m
      · exact bounds
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
        exact all t ht)
    cases a
    · exact ok.1
    · exact ok.2

structure Conflict (Id : Type) where
  axis : Axis
  first : Constraint Id
  second : Constraint Id
  deriving Repr, DecidableEq

/-- Use the previous origin to minimize panning, or a preferred origin to
follow a subject. Coordinates are integer world units at a fixed scale. -/
def frame (targets : List (Target Id)) (preferred : Point2) : Except (Conflict Id) Point2 :=
  match Band.fit (rig.limits targets) (fun a => a.coord preferred) with
  | .error (axis,x,y) => .error ⟨axis,x.output,y.output⟩
  | .ok get => .ok (get .horizontal,get .vertical)

def travel (p q : Point2) :=
  (p.1-q.1) + (q.1-p.1) + (p.2-q.2) + (q.2-p.2)

def permits (axis : Axis) (rule : Constraint Id) (n : Nat) : Prop :=
  (rig.limit axis rule).accepts n

private theorem source {targets : List (Target Id)} {axis : Axis} {b : Band (Constraint Id)}
    (m : (axis,b) ∈ rig.limits targets) :
    b.output ∈ Constraint.bounds :: targets.map Constraint.target ∧
    rig.limit axis b.output = b := by
  obtain ⟨a,_,inside⟩ := List.mem_flatMap.mp m
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp inside
  cases eq
  rw [limit_output]
  exact ⟨mem,rfl⟩

theorem frame_spec (targets : List (Target Id)) (preferred : Point2) :
    match rig.frame targets preferred with
    | .error issue =>
      let rules := Constraint.bounds :: targets.map Constraint.target
      issue.first ∈ rules ∧ issue.second ∈ rules ∧
      (∀ n, ¬ (rig.permits issue.axis issue.first n ∧ rig.permits issue.axis issue.second n)) ∧
      ∀ p, ¬ rig.Fits targets p
    | .ok p => rig.Fits targets p ∧
      ∀ q, rig.Fits targets q → q ≠ p → travel p preferred < travel q preferred := by
  have spec := Band.fit_spec (rig.limits targets) (fun a => a.coord preferred)
  unfold frame
  cases h : Band.fit (rig.limits targets) (fun a => a.coord preferred) <;> rw [h] at spec
  · rename_i err
    obtain ⟨axis,x,y⟩ := err
    obtain ⟨mx,my,bad⟩ := spec
    obtain ⟨sx,ex⟩ := rig.source mx
    obtain ⟨sy,ey⟩ := rig.source my
    refine ⟨sx,sy,?_,?_⟩
    · simpa only [permits,ex,ey] using bad
    · intro p valid
      have fits := (rig.limits_iff targets p).mpr valid
      exact bad _ ⟨fits _ _ mx,fits _ _ my⟩
  · rename_i get
    obtain ⟨valid,best⟩ := spec
    constructor
    · apply (rig.limits_iff ..).mp
      intro a b m
      cases a <;> exact valid _ _ m
    · intro q fits ne
      have ok := (rig.limits_iff targets q).mpr fits
      have x := best .horizontal _ (ok .horizontal)
      have y := best .vertical _ (ok .vertical)
      change q ≠ (get .horizontal,get .vertical) at ne
      simp only [Axis.coord,travel] at x y ⊢
      by_cases hx : q.1 = get .horizontal
      · have hy : q.2 ≠ get .vertical := fun eq => ne (Prod.ext hx eq)
        specialize y hy
        rw [hx]; omega
      · specialize x hx
        by_cases hy : q.2 = get .vertical
        · rw [hy]; omega
        · specialize y hy; omega

/-- Place a world point as close as possible to a screen anchor.
The viewport stays inside the map even at its edges. -/
def follow (point anchor : Point2) : Except (Conflict Unit) Point2 :=
  rig.frame [] (point.1-anchor.1,point.2-anchor.2)

private theorem anchor_distance (p point anchor : Point2) :
    travel ((rig.viewport p).offset anchor) point =
      travel p (point.1-anchor.1,point.2-anchor.2) +
        (anchor.1-point.1) + (anchor.2-point.2) := by
  simp only [travel,viewport,Rect.offset]
  omega

theorem follow_spec (point anchor : Point2) :
    match rig.follow point anchor with
    | .error _ => ∀ p, ¬ rig.bounds.fits (rig.viewport p)
    | .ok p => rig.bounds.fits (rig.viewport p) ∧
        ∀ q, rig.bounds.fits (rig.viewport q) → q ≠ p →
          travel ((rig.viewport p).offset anchor) point <
            travel ((rig.viewport q).offset anchor) point := by
  have spec := rig.frame_spec ([] : List (Target Unit)) (point.1-anchor.1,point.2-anchor.2)
  unfold follow
  cases h : rig.frame ([] : List (Target Unit)) (point.1-anchor.1,point.2-anchor.2) <;>
    rw [h] at spec
  · exact fun p fits => spec.2.2.2 p ⟨fits,by simp⟩
  · refine ⟨spec.1.1,fun q fits ne => ?_⟩
    rw [anchor_distance,anchor_distance]
    exact Nat.add_lt_add_right (Nat.add_lt_add_right (spec.2 q ⟨fits,by simp⟩ ne) _) _

theorem Fits.project {targets : List (Target Id)} {origin : Point2}
    (fits : rig.Fits targets origin) {t : Target Id} (m : t ∈ targets)
    {world : Point2} (inside : t.world.contains world) :
    ∃ pt, (rig.camera origin).projection.apply world = some pt ∧ t.window.contains pt := by
  obtain ⟨valid,placed⟩ := fits.2 t m
  have pos := Rect.contained placed inside
  refine ⟨(world.1-origin.1,world.2-origin.2),?_,?_⟩
  · rw [project_iff]
    have screen := Rect.contained valid (p := (world.1-origin.1,world.2-origin.2))
    simp only [Rect.contains,decide_eq_true_eq] at pos screen ⊢
    simp [atOrigin,viewport,Rect.offset,Prod.ext_iff] at pos ⊢
    exact ⟨screen (by omega),by omega⟩
  · simp only [Rect.contains,decide_eq_true_eq] at pos ⊢
    simp [atOrigin] at pos
    omega

end CameraRig
end Gamelib
