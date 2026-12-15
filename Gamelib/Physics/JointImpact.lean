import Gamelib.Physics.Impact

namespace Gamelib.Motion.Impact

/-- A face limits one component of the outgoing world velocity. -/
inductive Limit where
  | free
  | lower (speed : Rat)
  | upper (speed : Rat)
  deriving Repr, DecidableEq

namespace Limit

def accepts (limit : Limit) (v : Rat) : Bool :=
  match limit with
  | .free => true
  | .lower s => s ≤ v
  | .upper s => v ≤ s

private def clip (limit : Limit) (v : Rat) : Rat :=
  match limit with
  | .free => v
  | .lower s => max s v
  | .upper s => min s v

def between (a x b : Rat) : Prop := min a b ≤ x ∧ x ≤ max a b

private theorem clip_between {limit : Limit} {v : Rat} (ok : limit.accepts v) (x : Rat) :
    between x (limit.clip x) v := by
  cases limit <;> simp [accepts,clip,between] at * <;> grind

private theorem convex {limit : Limit} {a x b : Rat} (ha : limit.accepts a)
    (hb : limit.accepts b) (h : between a x b) : limit.accepts x := by
  cases limit <;> simp [accepts,between] at * <;> grind

private theorem project (limits : List Limit) (start target : Rat)
    (ok : ∀ c ∈ limits, accepts c target) :
    (∀ c ∈ limits, accepts c (limits.foldr clip start)) ∧
      between start (limits.foldr clip start) target := by
  induction limits with
  | nil => simp [between]; grind
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨valid,near⟩ := ih tail
    have mid := clip_between head (cs.foldr clip start)
    rw [List.foldr_cons,List.forall_mem_cons]
    refine ⟨⟨?_,fun k hk => convex (valid k hk) (tail k hk) mid⟩,?_⟩
    · cases c <;> simp [clip,accepts] <;> grind
    · unfold between at *
      grind

/-- Closest feasible velocity to start, or none for contradictory bounds. -/
def closest? (limits : List Limit) (start : Rat) : Option Rat :=
  let v := limits.foldr clip start
  if limits.all (·.accepts v) then some v else none

theorem closest_iff (limits : List Limit) (start v : Rat) :
    closest? limits start = some v ↔
      (∀ c ∈ limits, accepts c v) ∧
      ∀ w, (∀ c ∈ limits, accepts c w) → between start v w := by
  simp only [closest?,List.all_eq_true]
  constructor
  · split
    · rename_i valid
      rintro ⟨⟩
      exact ⟨valid,fun w ok => (project limits start w ok).2⟩
    · simp
  · rintro ⟨valid,near⟩
    obtain ⟨ok,mid⟩ := project limits start v valid
    have := near _ ok
    rw [ite_eq_left ok]
    unfold between at *
    grind

end Limit

/-- Apply restitution to the inward relative speed. A second contact may
require a stronger outward response than this face alone. -/
def face (e : Restitution) (d : Rat) (extent : Nat) (wall incoming : Rat) : Limit :=
  if d ≤ -(extent : Rat) then .upper (wall - e.value * max 0 (incoming - wall))
  else if (extent : Rat) ≤ d then .lower (wall + e.value * max 0 (wall - incoming))
  else .free

variable (e : Restitution) (incoming : Rat × Rat)

def horizontal (h : Impact) :=
  face e h.separation.1 h.extent.1 h.obstacle.1 incoming.1

def vertical (h : Impact) :=
  face e h.separation.2 h.extent.2 h.obstacle.2 incoming.2

/-- Check all contacted axes, including both axes of a corner. -/
def allows (h : Impact) (out : Rat × Rat) : Bool :=
  !h.penetrating && (horizontal e incoming h).accepts out.1 &&
    (vertical e incoming h).accepts out.2

/-- Resolve simultaneous contacts. The caller supplies the common incoming velocity. -/
def joint? (hits : List Impact) : Option (Rat × Rat) := do
  guard (!hits.any penetrating)
  let x ← Limit.closest? (hits.map (horizontal e incoming)) incoming.1
  let y ← Limit.closest? (hits.map (vertical e incoming)) incoming.2
  return (x,y)

theorem joint_iff (hits : List Impact) (out : Rat × Rat) :
    joint? e incoming hits = some out ↔
      (∀ h ∈ hits, allows e incoming h out) ∧
      ∀ w, (∀ h ∈ hits, allows e incoming h w) →
        Limit.between incoming.1 out.1 w.1 ∧ Limit.between incoming.2 out.2 w.2 := by
  obtain ⟨x,y⟩ := out
  have spec (a b : Rat) : (∀ h ∈ hits, allows e incoming h (a,b)) ↔
      (∀ h ∈ hits, h.penetrating = false) ∧
      (∀ h ∈ hits, (horizontal e incoming h).accepts a) ∧
      (∀ h ∈ hits, (vertical e incoming h).accepts b) := by
    simp only [allows,Bool.and_eq_true,Bool.not_eq_true']
    grind
  simp only [joint?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Limit.closest_iff,List.forall_mem_map,
    spec,Prod.forall]
  simp [guard]
  constructor
  · rintro ⟨hp,⟨hx,nx⟩,hy,ny⟩
    exact ⟨⟨hp,hx,hy⟩,fun a b _ ha hb => ⟨nx a ha,ny b hb⟩⟩
  · rintro ⟨⟨hp,hx,hy⟩,near⟩
    exact ⟨hp,⟨hx,fun a ha => (near a y hp ha hy).1⟩,hy,fun b hb => (near x b hp hx hb).2⟩

theorem joint_none (hits : List Impact) :
    joint? e incoming hits = none ↔ ¬ ∃ w, ∀ h ∈ hits, allows e incoming h w := by
  constructor
  · rintro miss ⟨w,ok⟩
    unfold joint? at miss
    have valid : hits.any penetrating = false := by
      simp [List.any_eq_false]
      intro i hi
      have := ok i hi
      simp [allows] at this
      exact this.1.1
    simp only [allows,Bool.and_eq_true] at ok
    have x := (Limit.project (hits.map (horizontal e incoming)) incoming.1 w.1
      (by rw [List.forall_mem_map]; exact fun h m => (ok h m).1.2)).1
    have y := (Limit.project (hits.map (vertical e incoming)) incoming.2 w.2
      (by rw [List.forall_mem_map]; exact fun h m => (ok h m).2)).1
    rw [← List.all_eq_true] at x y
    simp [valid,guard,Limit.closest?,x,y] at miss
  · intro impossible
    cases eq : joint? e incoming hits with
    | none => rfl
    | some w => exact (impossible ⟨w,((joint_iff ..).mp eq).1⟩).elim

theorem joint_perm {a b : List Impact} (perm : a.Perm b) :
    joint? e incoming a = joint? e incoming b := by
  cases eq : joint? e incoming a with
  | none => exact Eq.symm ((joint_none ..).mpr (by
      simpa only [perm.mem_iff] using (joint_none ..).mp eq))
  | some w => exact Eq.symm ((joint_iff ..).mpr (by
      simpa only [perm.mem_iff] using (joint_iff ..).mp eq))

private theorem face_safe {d wall v out t : Rat} {extent : Nat}
    (ok : (face e d extent wall v).accepts out) (outside : ¬ inside d extent)
    (later : 0 ≤ t) : ¬ inside (d+t*(out-wall)) extent := by
  have nonneg (x : Rat) : 0 ≤ e.value * max 0 x := by
    have := Rat.mul_le_mul_of_nonneg_left (c := e.value) (show 0 ≤ max 0 x by grind) e.valid.1
    grind
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at *
  unfold face at ok
  split at ok
  · simp [Limit.accepts] at ok
    have := nonneg (v-wall)
    have := Rat.mul_le_mul_of_nonneg_left (show out-wall ≤ 0 by grind) later
    grind
  · split at ok
    · simp [Limit.accepts] at ok
      have := nonneg (wall-v)
      have := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ out-wall by grind) later
      grind
    · grind

theorem allows_no_reentry {out : Rat × Rat} {h : Impact}
    (ok : allows e incoming h out) (t : Rat) (later : 0 ≤ t) :
    ¬ (inside (h.separation.1 + t * (out.1 - h.obstacle.1)) h.extent.1 ∧
       inside (h.separation.2 + t * (out.2 - h.obstacle.2)) h.extent.2) := by
  simp only [allows,Bool.and_eq_true,Bool.not_eq_true',horizontal,vertical] at ok
  obtain ⟨⟨apart,x⟩,y⟩ := ok
  rintro ⟨ix,iy⟩
  by_cases outside : inside h.separation.1 h.extent.1
  · have other : ¬ inside h.separation.2 h.extent.2 := by
      simp [penetrating,outside] at apart
      simp [apart]
    exact face_safe e y other later iy
  · exact face_safe e x outside later ix

theorem joint_no_reentry {hits : List Impact} {out : Rat × Rat}
    (solved : joint? e incoming hits = some out) {h : Impact} (mem : h ∈ hits)
    (t : Rat) (later : 0 ≤ t) :
    ¬ (inside (h.separation.1 + t * (out.1 - h.obstacle.1)) h.extent.1 ∧
       inside (h.separation.2 + t * (out.2 - h.obstacle.2)) h.extent.2) := by
  exact allows_no_reentry e incoming (((joint_iff ..).mp solved).1 h mem) t later

end Gamelib.Motion.Impact

namespace Gamelib.Motion

inductive Response where
  | clear
  | penetrating (time : Rat)
  | conflict (time : Rat)
  | resolved (time : Rat) (velocity : Rat × Rat)
  deriving Repr, DecidableEq

/-- A linear segment of a tick. Its center at absolute time t is origin + t * velocity.
The segment begins at time, which can be fractional after a bounce. -/
structure TickMotion where
  box : Box
  origin : Rat × Rat
  velocity : Rat × Rat
  time : Rat := 0
  deriving Repr

def Body.motion (actor : Body) (v : Point) : TickMotion :=
  ⟨actor.box,((actor.center.1 : Rat),(actor.center.2 : Rat)),((v.1 : Rat),(v.2 : Rat)),0⟩

namespace TickMotion
variable (m : TickMotion)

def position (t : Rat) : Rat × Rat :=
  (m.origin.1 + t*m.velocity.1,m.origin.2 + t*m.velocity.2)

def sweep (s : Body × Point) : Option (Rat × Rat) :=
  m.box.sweepRelative s.1.box
    (m.origin.1-s.1.center.1,m.origin.2-s.1.center.2)
    (m.velocity.1-s.2.1,m.velocity.2-s.2.2) m.time 1

/-- Include resting contacts that a new velocity could push into the actor. -/
def touchingAt (t : Rat) (obstacle : Body × Point) : Option Impact := do
  let (b,w) := obstacle
  guard (m.box.hasArea && b.box.hasArea)
  let dx := m.velocity.1-w.1
  let dy := m.velocity.2-w.2
  let x := m.origin.1-b.center.1 + t*dx
  let y := m.origin.2-b.center.2 + t*dy
  let width := m.box.halfX+b.box.halfX
  let height := m.box.halfY+b.box.halfY
  guard (-(width : Rat) ≤ x && x ≤ width && -(height : Rat) ≤ y && y ≤ height)
  return ⟨t,(x,y),(width,height),(dx,dy),((w.1 : Rat),(w.2 : Rat))⟩

/-- Resolve the first impact in a tick against all touching solid boxes.
Each obstacle supplies its own velocity, which remains unchanged. -/
def respond (scene : List (Body × Point)) (e : Restitution) : Response :=
  let times := scene.filterMap fun s => (m.sweep s).map Prod.fst
  match times.min? with
  | none => .clear
  | some t =>
    let hits := scene.filterMap (m.touchingAt t)
    match Impact.joint? e m.velocity hits with
    | some out => .resolved t out
    | none => if hits.any Impact.penetrating then .penetrating t else .conflict t

theorem respond_perm {a b : List (Body × Point)} (e : Restitution) (perm : a.Perm b) :
    m.respond a e = m.respond b e := by
  have same (xs ys : List Rat) (p : xs.Perm ys) : xs.min? = ys.min? := by
    cases eq : xs.min? with
    | none =>
      have := List.min?_eq_none_iff.mp eq
      subst xs
      simp at p
      simp [p]
    | some t =>
      exact Eq.symm (List.min?_eq_some_iff.mpr (by
        simpa only [p.mem_iff] using List.min?_eq_some_iff.mp eq))
  unfold respond
  dsimp only
  rw [same _ _ (perm.filterMap (fun s => (m.sweep s).map Prod.fst))]
  split
  · rfl
  · rename_i t _
    have ties := perm.filterMap (m.touchingAt t)
    rw [Impact.joint_perm _ _ ties,ties.any_eq (f := Impact.penetrating)]

theorem respond_clear (scene : List (Body × Point)) (e : Restitution) :
    m.respond scene e = .clear ↔ ∀ s ∈ scene, m.sweep s = none := by
  unfold respond
  dsimp only
  rw [← show (scene.filterMap fun s => (m.sweep s).map Prod.fst).min? = none ↔
      ∀ s ∈ scene, m.sweep s = none by
    simp [List.min?_eq_none_iff,List.filterMap_eq_nil_iff]]
  split <;> grind

end TickMotion

namespace Body
variable (actor : Body) (v : Point)

def touchingAt (t : Rat) (obstacle : Body × Point) : Option Impact :=
  (actor.motion v).touchingAt t obstacle

def respond (scene : List (Body × Point)) (e : Restitution) : Response :=
  (actor.motion v).respond scene e

theorem respond_perm {a b : List (Body × Point)} (e : Restitution) (perm : a.Perm b) :
    actor.respond v a e = actor.respond v b e :=
  (actor.motion v).respond_perm e perm

theorem motion_sweep (b : Body) (w : Point) :
    (actor.motion v).sweep (b,w) = actor.sweep v b w := by
  simp only [motion,TickMotion.sweep,sweep,Rat.intCast_sub]

theorem respond_clear (scene : List (Body × Point)) (e : Restitution) :
    actor.respond v scene e = .clear ↔ ∀ s ∈ scene, actor.sweep v s.1 s.2 = none := by
  rw [respond,TickMotion.respond_clear]
  simp only [Prod.forall,motion_sweep]

end Body
end Gamelib.Motion
