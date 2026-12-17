import Gamelib.Space.ScreenBox
import Gamelib.Space.Occlusion

/-! Project world points and rectangle edges at a fixed rational zoom. -/

namespace Gamelib.CameraRig

/-- Screen pixels per world unit, reduced to lowest terms by Rat. -/
structure Zoom where
  value : Rat
  positive : 0 < value := by decide +kernel
  deriving Repr, DecidableEq

/-- At scale a/b, each world unit spans a grid steps and each pixel spans b. -/
def Zoom.pixels (z : Zoom) := z.value.num.toNat
def Zoom.units (z : Zoom) := z.value.den

theorem Zoom.pixels_pos (z : Zoom) : 0 < z.pixels := by
  have h := Rat.num_nonneg.mpr (Rat.le_of_lt z.positive)
  have ne := mt Rat.num_eq_zero.mp (Ne.symm (Rat.ne_of_lt z.positive))
  unfold pixels
  omega

def Zoom.point (n : Nat) (p : Point2) : Point2 := (p.1*n,p.2*n)

def Zoom.rect (n : Nat) (r : Rect) : Rect :=
  ⟨r.x*n,r.y*n,r.width*n,r.height*n⟩

theorem Zoom.contains_iff {n : Nat} (positive : 0 < n) (r : Rect) (p : Point2) :
    (rect n r).contains p ↔ r.contains (p.1/n,p.2/n) := by
  simp only [Rect.contains,decide_eq_true_eq]
  simp only [rect,Nat.add_mul,Nat.le_div_iff_mul_le positive,Nat.div_lt_iff_lt_mul positive]

variable {Id : Type}

def Zoom.grid (z : Zoom) (rig : CameraRig) : CameraRig :=
  ⟨rect z.pixels rig.bounds,point z.units rig.size⟩

def Zoom.target (z : Zoom) (t : Target Id) : Target Id :=
  ⟨t.id,rect z.pixels t.world,rect z.units t.window⟩

structure Shot where
  zoom : Zoom
  origin : Point2
  deriving Repr, DecidableEq

def Shot.worldOrigin (s : Shot) : Rat × Rat :=
  (s.origin.1 / (s.zoom.pixels : Rat),s.origin.2 / (s.zoom.pixels : Rat))

def Shot.camera (s : Shot) (rig : CameraRig) : Camera Point2 (Option Point2) :=
  let cam := (s.zoom.grid rig).camera s.origin
  let scale := Zoom.point s.zoom.pixels
  { visible := fun p => cam.visible (scale p)
    projection := ⟨fun p => (cam.projection.apply (scale p)).map
      (fun q => (q.1/s.zoom.units,q.2/s.zoom.units))⟩ }

variable (rig : CameraRig) (targets : List (Target Id)) (overlays : List Rect)

def Shot.Valid (s : Shot) : Prop :=
  (s.zoom.grid rig).Unobscured (targets.map s.zoom.target)
    (overlays.map (Zoom.rect s.zoom.units)) s.origin

def Shot.check (s : Shot) : Bool :=
  (s.zoom.grid rig).checkClear (targets.map s.zoom.target)
    (overlays.map (Zoom.rect s.zoom.units)) s.origin

theorem Shot.check_iff (s : Shot) : s.check rig targets overlays ↔ s.Valid rig targets overlays :=
  checkClear_iff _ _ _ _

theorem Shot.Valid.project {s : Shot} (valid : s.Valid rig targets overlays)
    {t : Target Id} (m : t ∈ targets) {world : Point2} (inside : t.world.contains world) :
    ∃ pt, (s.camera rig).projection.apply world = some pt ∧ t.window.contains pt ∧
      ∀ r ∈ overlays, ¬r.contains pt := by
  have scaled : (s.zoom.target t).world.contains (Zoom.point s.zoom.pixels world) := by
    apply (Zoom.contains_iff s.zoom.pixels_pos t.world _).mpr
    simpa [Zoom.point,Nat.mul_div_cancel _ s.zoom.pixels_pos] using inside
  obtain ⟨pt,hit,window,clear⟩ := Unobscured.project _ _ _ valid
    (List.mem_map_of_mem m) scaled
  refine ⟨_,?_,(Zoom.contains_iff s.zoom.value.den_pos t.window pt).mp window,?_⟩
  · simp [camera,hit,Zoom.units]
  · exact fun r hr hidden => clear _ (List.mem_map_of_mem hr)
      ((Zoom.contains_iff s.zoom.value.den_pos r pt).mpr hidden)

/-- Project all four edges before rounding or clipping to the screen. -/
def Shot.projectBox (s : Shot) (world : Rect) : ScreenBox :=
  let project := fun (x offset : Nat) =>
    (((x*s.zoom.pixels : Nat) : Rat) - offset) / s.zoom.units
  ⟨project world.x s.origin.1,project world.y s.origin.2,
    project (world.x+world.width) s.origin.1,project (world.y+world.height) s.origin.2⟩

end Gamelib.CameraRig
