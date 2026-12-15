import Gamelib.Space.Occlusion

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

variable (preferred : Point2)

def Zoom.placeOnGrid (z : Zoom) : Option Point2 :=
  ((z.grid rig).frameClear (targets.map z.target) (overlays.map (rect z.units))
    preferred).toOption.join

theorem Zoom.placeOnGrid_spec (z : Zoom) :
    match z.placeOnGrid rig targets overlays preferred with
    | none => ∀ p, ¬(Shot.mk z p).Valid rig targets overlays
    | some p => (Shot.mk z p).Valid rig targets overlays ∧
        ∀ q, (Shot.mk z q).Valid rig targets overlays → travel p preferred ≤ travel q preferred := by
  have spec := (z.grid rig).frameClear_spec (targets.map z.target)
    (overlays.map (rect z.units)) preferred
  unfold placeOnGrid
  cases h : frameClear .. <;> rw [h] at spec
  · exact fun p valid => spec.2 p valid.1
  · rename_i result
    cases result
    · exact spec.2
    · exact spec

def Zoom.place (z : Zoom) : Option Point2 :=
  z.placeOnGrid rig targets overlays (point z.pixels preferred)

def Shot.Nearest (s : Shot) : Prop :=
  s.Valid rig targets overlays ∧ ∀ p, (Shot.mk s.zoom p).Valid rig targets overlays →
    travel s.origin (Zoom.point s.zoom.pixels preferred) ≤ travel p (Zoom.point s.zoom.pixels preferred)

theorem Zoom.place_spec (z : Zoom) :
    match z.place rig targets overlays preferred with
    | none => ∀ p, ¬(Shot.mk z p).Valid rig targets overlays
    | some p => (Shot.mk z p).Nearest rig targets overlays preferred :=
  z.placeOnGrid_spec rig targets overlays (Zoom.point z.pixels preferred)

def Zoom.distance (desired : Rat) (z : Zoom) : Rat :=
  if z.value < desired then desired - z.value else z.value - desired

private def closer (desired : Rat) (a b : Zoom) : Bool :=
  decide (a.distance desired ≤ b.distance desired)

private def selectLevel (place : Zoom → Option Point2) (desired : Rat) (levels : List Zoom) : Option Shot :=
  (levels.mergeSort (closer desired)).findSome? fun z =>
    (place z).map (Shot.mk z)

private theorem selectLevel_spec (place : Zoom → Option Point2) (best : Shot → Prop)
    (correct : ∀ z, match place z with
      | none => ∀ p, ¬(Shot.mk z p).Valid rig targets overlays
      | some p => best ⟨z,p⟩) (desired : Rat) (levels : List Zoom) :
    match selectLevel place desired levels with
    | none => ∀ s : Shot, s.zoom ∈ levels → ¬s.Valid rig targets overlays
    | some s => s.zoom ∈ levels ∧ best s ∧
        ∀ q : Shot, q.zoom ∈ levels → q.Valid rig targets overlays →
          s.zoom.distance desired ≤ q.zoom.distance desired := by
  have impossible (q : Shot)
      (h : (place q.zoom).map (Shot.mk q.zoom) = none) :
      ¬q.Valid rig targets overlays := by
    have spec := correct q.zoom
    rw [Option.map_eq_none_iff.mp h] at spec
    exact spec q.origin
  unfold selectLevel
  cases h : List.findSome? .. with
  | none =>
    exact fun s m => impossible s (List.findSome?_eq_none_iff.mp h _ (List.mem_mergeSort.mpr m))
  | some s =>
    obtain ⟨before,z,after,split,hit,prior⟩ := List.findSome?_eq_some_iff.mp h
    obtain ⟨p,placed,rfl⟩ := Option.map_eq_some_iff.mp hit
    have spec := correct z
    rw [placed] at spec
    refine ⟨(List.mem_mergeSort (le := closer desired)).mp ?_,spec,fun q m valid => ?_⟩
    · rw [split]
      simp
    have sorted := List.pairwise_mergeSort (le := closer desired)
      (by simp only [closer,decide_eq_true_eq]; exact fun _ _ _ => Rat.le_trans)
      (by simp only [closer,Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => Rat.le_total) levels
    have mem := (List.mem_mergeSort (le := closer desired)).mpr m
    rw [split] at mem sorted
    rcases List.mem_append.mp mem with prev | rest
    · exact absurd valid (impossible q (prior q.zoom prev))
    rcases List.mem_cons.mp rest with eq | later
    · rw [eq]
      exact Rat.le_refl
    exact of_decide_eq_true ((List.pairwise_cons.mp
      (List.pairwise_append.mp sorted).2.1).1 q.zoom later)

/-- Try the nearest scales first. Equal distances retain input order. -/
def autoZoom (desired : Rat) (levels : List Zoom) : Option Shot :=
  selectLevel (fun z => z.place rig targets overlays preferred) desired levels

theorem autoZoom_spec (desired : Rat) (levels : List Zoom) :
    match rig.autoZoom targets overlays preferred desired levels with
    | none => ∀ s : Shot, s.zoom ∈ levels → ¬s.Valid rig targets overlays
    | some s => s.zoom ∈ levels ∧ s.Nearest rig targets overlays preferred ∧
        ∀ q : Shot, q.zoom ∈ levels → q.Valid rig targets overlays →
          s.zoom.distance desired ≤ q.zoom.distance desired :=
  selectLevel_spec rig targets overlays _ (Shot.Nearest rig targets overlays preferred)
    (Zoom.place_spec rig targets overlays preferred) desired levels

/-- Grid lines on either side of a rational coordinate. -/
private def neighbors (n d : Nat) :=
  if n / d * d = n then [n / d] else [n / d, n / d + 1]

private theorem between_neighbor (n d q : Nat) (pos : 0 < d) :
    ∃ x ∈ neighbors n d, (q*d ≤ x*d ∧ x*d ≤ n) ∨ (n ≤ x*d ∧ x*d ≤ q*d) := by
  by_cases le : q ≤ n/d
  · exact ⟨n/d,by unfold neighbors; split <;> simp,
      .inl ⟨Nat.mul_le_mul_right d le,Nat.div_mul_le_self n d⟩⟩
  have step := Nat.mul_le_mul_right d (show n/d+1 ≤ q by omega)
  have upper := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (n/d))
  simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] at step upper
  unfold neighbors
  split
  · exact ⟨n/d,by simp,.inr (by omega)⟩
  · exact ⟨n/d+1,by simp,.inr (by rw [Nat.add_mul,Nat.one_mul]; omega)⟩

private def corners (p : Point2) (d : Nat) :=
  (neighbors p.1 d).flatMap fun x => (neighbors p.2 d).map (x,·)

private theorem axis_bound (p q x n : Nat)
    (between : (q ≤ x ∧ x ≤ n) ∨ (n ≤ x ∧ x ≤ q)) :
    (p-n)+(n-p)+((q-x)+(x-q)) ≤ (q-n)+(n-q)+((p-x)+(x-p)) := by
  omega

-- Rounding toward a competitor makes the triangle inequality tight for that competitor.
private theorem corner_bound (n : Point2) (d : Nat) (pos : 0 < d) (q : Point2) :
    ∃ c ∈ corners n d, ∀ p, travel p c ≤ travel q c →
      travel (Zoom.point d p) n ≤ travel (Zoom.point d q) n := by
  obtain ⟨x,hx,bx⟩ := between_neighbor n.1 d q.1 pos
  obtain ⟨y,hy,by'⟩ := between_neighbor n.2 d q.2 pos
  refine ⟨(x,y),List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩,fun p le => ?_⟩
  have scaled := Nat.mul_le_mul_right d le
  simp only [travel,Zoom.point,Nat.add_mul,Nat.sub_mul] at scaled ⊢
  have horizontal := axis_bound (p.1*d) _ _ _ bx
  have vertical := axis_bound (p.2*d) _ _ _ by'
  clear bx by'
  omega

variable (previous : Shot)

/-- Manhattan distance in steps of 1/(old numerator × new numerator) world units. -/
def Shot.panCost (z : Zoom) (p : Point2) :=
  travel (Zoom.point previous.zoom.pixels p) (Zoom.point z.pixels previous.origin)

def Zoom.track (z : Zoom) : Option Point2 :=
  let points := corners (Zoom.point z.pixels previous.origin) previous.zoom.pixels
  (points.filterMap (z.placeOnGrid rig targets overlays)).minOn? (previous.panCost z)

def Shot.Tracked (s previous : Shot) : Prop :=
  s.Valid rig targets overlays ∧ ∀ q, (Shot.mk s.zoom q).Valid rig targets overlays →
    previous.panCost s.zoom s.origin ≤ previous.panCost s.zoom q

theorem Zoom.track_spec (z : Zoom) :
    match z.track rig targets overlays previous with
    | none => ∀ p, ¬(Shot.mk z p).Valid rig targets overlays
    | some p => Shot.Tracked rig targets overlays ⟨z,p⟩ previous := by
  let points := corners (point z.pixels previous.origin) previous.zoom.pixels
  let ps := points.filterMap (z.placeOnGrid rig targets overlays)
  have cover (q) (valid : (Shot.mk z q).Valid rig targets overlays) :
      ∃ p ∈ ps, previous.panCost z p ≤ previous.panCost z q := by
    obtain ⟨c,m,bound⟩ := corner_bound (point z.pixels previous.origin) _
      previous.zoom.pixels_pos q
    have spec := z.placeOnGrid_spec rig targets overlays c
    cases h : z.placeOnGrid rig targets overlays c <;> rw [h] at spec
    · exact absurd valid (spec q)
    · exact ⟨_,List.mem_filterMap.mpr ⟨c,m,h⟩,bound _ (spec.2 q valid)⟩
  unfold track
  dsimp only
  cases hit : ps.minOn? (previous.panCost z) with
  | none =>
    intro q valid
    obtain ⟨_,m,_⟩ := cover q valid
    have found := List.isSome_minOn?_of_mem (f := previous.panCost z) m
    simp [hit] at found
  | some p =>
    obtain ⟨c,_,placed⟩ := List.mem_filterMap.mp (List.minOn?_mem hit)
    have spec := z.placeOnGrid_spec rig targets overlays c
    rw [placed] at spec
    refine ⟨spec.1,fun q valid => ?_⟩
    obtain ⟨_,m,le⟩ := cover q valid
    have nearest := List.apply_get_minOn?_le_of_mem (f := previous.panCost z) m
    rw [Option.get_of_eq_some _ hit] at nearest
    exact Nat.le_trans nearest le

/-- Retain the exact fractional origin whenever it remains legal at the same scale. -/
theorem Zoom.track_still (valid : previous.Valid rig targets overlays) :
    previous.zoom.track rig targets overlays previous = some previous.origin := by
  have spec := previous.zoom.track_spec rig targets overlays previous
  cases h : previous.zoom.track rig targets overlays previous <;> rw [h] at spec
  · exact absurd valid (spec previous.origin)
  · rename_i p
    have le := spec.2 previous.origin valid
    simp only [Shot.panCost,point,travel,Nat.sub_self] at le
    have x : p.1 * previous.zoom.pixels = previous.origin.1 * previous.zoom.pixels := by omega
    have y : p.2 * previous.zoom.pixels = previous.origin.2 * previous.zoom.pixels := by omega
    exact congrArg some (Prod.ext (Nat.eq_of_mul_eq_mul_right previous.zoom.pixels_pos x)
      (Nat.eq_of_mul_eq_mul_right previous.zoom.pixels_pos y))

/-- Select the closest feasible scale, then pan from the previous shot's exact world origin. -/
def trackZoom (desired : Rat) (levels : List Zoom) : Option Shot :=
  selectLevel (fun z => z.track rig targets overlays previous) desired levels

theorem trackZoom_spec (desired : Rat) (levels : List Zoom) :
    match rig.trackZoom targets overlays previous desired levels with
    | none => ∀ s : Shot, s.zoom ∈ levels → ¬s.Valid rig targets overlays
    | some s => s.zoom ∈ levels ∧ Shot.Tracked rig targets overlays s previous ∧
        ∀ q : Shot, q.zoom ∈ levels → q.Valid rig targets overlays →
          s.zoom.distance desired ≤ q.zoom.distance desired := by
  exact selectLevel_spec rig targets overlays _ (fun s => Shot.Tracked rig targets overlays s previous)
    (Zoom.track_spec rig targets overlays previous) desired levels

/-- Exact Manhattan distance between camera origins in world units. -/
def Shot.panDistance (next : Shot) : Rat :=
  (previous.panCost next.zoom next.origin : Rat) /
    ((previous.zoom.pixels * next.zoom.pixels : Nat) : Rat)

private theorem scaled_gap (x y a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    let u := (x : Rat) / (a : Rat)
    let v := (y : Rat) / (b : Rat)
    (if u < v then v-u else u-v) * ((a*b : Nat) : Rat) =
      ((y*a-x*b + (x*b-y*a) : Nat) : Rat) := by
  intro u v
  have pa := Rat.natCast_pos.mpr ha
  have pb := Rat.natCast_pos.mpr hb
  have pos := Rat.natCast_pos.mpr (Nat.mul_pos ha hb)
  have ux : u * ((a*b : Nat) : Rat) = ((x*b : Nat) : Rat) := by
    rw [Rat.natCast_mul,Rat.natCast_mul,← Rat.mul_assoc,Rat.div_mul_cancel (Ne.symm (Rat.ne_of_lt pa))]
  have vy : v * ((a*b : Nat) : Rat) = ((y*a : Nat) : Rat) := by
    rw [Nat.mul_comm a b,Rat.natCast_mul,Rat.natCast_mul,← Rat.mul_assoc,Rat.div_mul_cancel (Ne.symm (Rat.ne_of_lt pb))]
  split
  · rename_i lt
    have le := (Rat.mul_lt_mul_right pos).mpr lt
    rw [ux,vy,Rat.natCast_lt_natCast] at le
    have eq := congrArg (fun r => r * ((a*b : Nat) : Rat)) (Rat.sub_add_cancel (a := v) (b := u))
    rw [Rat.add_mul,ux,vy] at eq
    have sum := congrArg (fun n : Nat => (n : Rat)) (show y*a-x*b + (x*b-y*a) + x*b = y*a by omega)
    rw [Rat.natCast_add] at sum
    exact Rat.add_right_cancel _ (eq.trans sum.symm)
  · rename_i ge
    have le := mt (Rat.mul_lt_mul_right pos).mp ge
    rw [ux,vy,Rat.natCast_lt_natCast] at le
    have eq := congrArg (fun r => r * ((a*b : Nat) : Rat)) (Rat.sub_add_cancel (a := u) (b := v))
    rw [Rat.add_mul,vy,ux] at eq
    have sum := congrArg (fun n : Nat => (n : Rat)) (show y*a-x*b + (x*b-y*a) + y*a = x*b by omega)
    rw [Rat.natCast_add] at sum
    exact Rat.add_right_cancel _ (eq.trans sum.symm)

theorem Shot.panDistance_world (previous next : Shot) :
    let (x,y) := previous.worldOrigin
    let (u,v) := next.worldOrigin
    previous.panDistance next = (if x < u then u-x else x-u) + (if y < v then v-y else y-v) := by
  have ha := previous.zoom.pixels_pos
  have hb := next.zoom.pixels_pos
  dsimp only [worldOrigin]
  unfold panDistance
  rw [← Rat.mul_div_cancel (a := _ + _) (Ne.symm (Rat.ne_of_lt
    (Rat.natCast_pos.mpr (Nat.mul_pos ha hb)))),Rat.add_mul,
    scaled_gap _ _ _ _ ha hb,scaled_gap _ _ _ _ ha hb,← Rat.natCast_add]
  simp only [panCost,travel,Zoom.point,Nat.add_assoc]

theorem Shot.Tracked.min_pan {s : Shot} (tracked : Shot.Tracked rig targets overlays s previous)
    {q : Shot} (same : q.zoom = s.zoom) (valid : q.Valid rig targets overlays) :
    previous.panDistance s ≤ previous.panDistance q := by
  obtain ⟨z,p⟩ := q
  dsimp only at same
  subst z
  apply Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (tracked.2 p valid))
  exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr
    (Nat.mul_pos previous.zoom.pixels_pos s.zoom.pixels_pos)))

variable (levels : List Zoom)

/-- One minimum-pan shot per feasible level, in input order. -/
def panOptions : List Shot :=
  levels.filterMap fun z => (z.track rig targets overlays previous).map (Shot.mk z)

theorem panOptions_spec :
    (∀ s ∈ rig.panOptions targets overlays previous levels,
      s.zoom ∈ levels ∧ Shot.Tracked rig targets overlays s previous) ∧
    (∀ q : Shot, q.zoom ∈ levels → q.Valid rig targets overlays →
      ∃ s ∈ rig.panOptions targets overlays previous levels,
        s.zoom = q.zoom ∧ previous.panDistance s ≤ previous.panDistance q) := by
  constructor
  · intro s m
    obtain ⟨z,member,hit⟩ := List.mem_filterMap.mp m
    obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp hit
    have spec := z.track_spec rig targets overlays previous
    rw [h] at spec
    exact ⟨member,spec⟩
  · intro q m valid
    have spec := q.zoom.track_spec rig targets overlays previous
    cases h : q.zoom.track rig targets overlays previous <;> rw [h] at spec
    · exact absurd valid (spec q.origin)
    · rename_i p
      refine ⟨⟨q.zoom,p⟩,List.mem_filterMap.mpr ⟨q.zoom,m,?_⟩,rfl,?_⟩
      · simp [h]
      · exact Shot.Tracked.min_pan rig targets overlays previous spec rfl valid

inductive PanResult where
  | placed (shot : Shot)
  | overLimit (nearest : Shot)
  | noFit
  deriving Repr, DecidableEq

/-- Limit movement between two frames. An over-limit shot witnesses the minimum
distance required across all levels and is not a permitted move. -/
def trackWithin (desired limit : Rat) (scales : List Zoom) : PanResult :=
  let options := rig.panOptions targets overlays previous scales
  let allowed := options.filter fun s => previous.panDistance s ≤ limit
  match allowed.minOn? (fun s => s.zoom.distance desired) with
  | some s => .placed s
  | none => match options.minOn? previous.panDistance with
    | some s => .overLimit s
    | none => .noFit

private theorem minimum_spec (f : Shot → Rat) (xs : List Shot) :
    match xs.minOn? f with
    | none => ∀ s, s ∉ xs
    | some s => s ∈ xs ∧ ∀ q ∈ xs, f s ≤ f q := by
  cases h : xs.minOn? f with
  | none =>
    intro s m
    have found := List.isSome_minOn?_of_mem (f := f) m
    simp [h] at found
  | some s =>
    refine ⟨List.minOn?_mem h,fun q m => ?_⟩
    have best := List.apply_get_minOn?_le_of_mem (f := f) m
    rw [Option.get_of_eq_some _ h] at best
    exact best

theorem trackWithin_spec (desired limit : Rat) (scales : List Zoom) :
    match rig.trackWithin targets overlays previous desired limit scales with
    | .placed s => s.zoom ∈ scales ∧ Shot.Tracked rig targets overlays s previous ∧
        previous.panDistance s ≤ limit ∧
        ∀ q : Shot, q.zoom ∈ scales → q.Valid rig targets overlays → previous.panDistance q ≤ limit →
          s.zoom.distance desired ≤ q.zoom.distance desired
    | .overLimit s => s.zoom ∈ scales ∧ Shot.Tracked rig targets overlays s previous ∧
        limit < previous.panDistance s ∧
        ∀ q : Shot, q.zoom ∈ scales → q.Valid rig targets overlays →
          previous.panDistance s ≤ previous.panDistance q
    | .noFit => ∀ q : Shot, q.zoom ∈ scales → ¬q.Valid rig targets overlays := by
  obtain ⟨sound,cover⟩ := rig.panOptions_spec targets overlays previous scales
  let options := rig.panOptions targets overlays previous scales
  let allowed := options.filter fun s => previous.panDistance s ≤ limit
  have best := minimum_spec (fun s => s.zoom.distance desired) allowed
  unfold trackWithin
  dsimp only
  cases h : allowed.minOn? (fun s => s.zoom.distance desired) <;> rw [h] at best
  · have nearest := minimum_spec previous.panDistance options
    cases k : options.minOn? previous.panDistance <;> rw [k] at nearest
    · intro q m valid
      obtain ⟨_,mem,_⟩ := cover q m valid
      exact nearest _ mem
    · rename_i s
      obtain ⟨m,tracked⟩ := sound s nearest.1
      refine ⟨m,tracked,Rat.not_le.mp fun le => best s ?_,fun q mq valid => ?_⟩
      · exact List.mem_filter.mpr ⟨nearest.1,decide_eq_true le⟩
      · obtain ⟨_,mem,_,le⟩ := cover q mq valid
        exact Rat.le_trans (nearest.2 _ mem) le
  · rename_i s
    obtain ⟨mem,within⟩ := List.mem_filter.mp best.1
    obtain ⟨m,tracked⟩ := sound s mem
    refine ⟨m,tracked,of_decide_eq_true within,fun q mq valid ok => ?_⟩
    obtain ⟨r,mr,same,le⟩ := cover q mq valid
    rw [← same]
    exact best.2 r (List.mem_filter.mpr ⟨mr,decide_eq_true (Rat.le_trans le ok)⟩)

end Gamelib.CameraRig
