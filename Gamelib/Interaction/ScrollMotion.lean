import Gamelib.Interaction.FocusScroll.Basic

namespace Gamelib

/-- A scroll between two content offsets. Each tick shares a pixel budget
between both axes. -/
structure ScrollMotion where
  start : Point2
  finish : Point2
  deriving Repr, DecidableEq

namespace ScrollMotion

variable (m : ScrollMotion)

def distance := CameraRig.travel m.finish m.start

private def slide (a b d : Nat) :=
  if a ≤ b then min b (a+d) else max b (a-d)

private def horizontal := (m.start.1-m.finish.1) + (m.finish.1-m.start.1)

/-- Spend the horizontal part first and use any remaining pixels vertically.
After arrival the offset stays at the destination. -/
def atTick (speed tick : Nat) : Point2 :=
  let budget := tick * speed
  (slide m.start.1 m.finish.1 budget,
   slide m.start.2 m.finish.2 (budget - m.horizontal))

theorem atTick_zero (speed : Nat) : m.atTick speed 0 = m.start := by
  simp [atTick,slide,Prod.ext_iff]
  split <;> split <;> omega

theorem atTick_finish (speed tick : Nat) :
    m.atTick speed tick = m.finish ↔ m.distance ≤ tick * speed := by
  have done (a b d : Nat) : slide a b d = b ↔ (a-b)+(b-a) ≤ d := by
    unfold slide
    split <;> omega
  simp only [atTick,horizontal,distance,CameraRig.travel,Prod.ext_iff,done]
  omega

private theorem slide_remaining (a b d : Nat) :
    (slide a b d - b) + (b - slide a b d) = (a-b)+(b-a)-d := by
  unfold slide
  split <;> omega

/-- Each tick consumes the shared budget until the destination is reached. -/
theorem remaining (speed tick : Nat) :
    CameraRig.travel (m.atTick speed tick) m.finish = m.distance - tick * speed := by
  simp only [atTick,distance,CameraRig.travel,horizontal]
  rw [Nat.add_assoc (_ + _) _ _,slide_remaining,slide_remaining]
  omega

private theorem slide_bound (a b x y : Nat) (h : x ≤ y) :
    (slide a b y - slide a b x) + (slide a b x - slide a b y) ≤
      min y ((a-b)+(b-a)) - min x ((a-b)+(b-a)) := by
  unfold slide
  split <;> omega

theorem step_bound (speed tick : Nat) :
    CameraRig.travel (m.atTick speed (tick+1)) (m.atTick speed tick) ≤ speed := by
  let n := tick * speed
  have x := slide_bound m.start.1 m.finish.1 n (n+speed) (by omega)
  have y := slide_bound m.start.2 m.finish.2 (n-m.horizontal) (n+speed-m.horizontal) (by omega)
  have splitBudget (d h : Nat) :
      (min (n+speed) h - min n h) +
      (min (n+speed-h) d - min (n-h) d) ≤ speed := by omega
  simp only [CameraRig.travel,atTick,Nat.succ_mul]
  rw [Nat.add_assoc (_ + _) _ _]
  exact Nat.le_trans (Nat.add_le_add x y) (splitBudget _ m.horizontal)

def Within (limit p : Point2) : Prop := p.1 ≤ limit.1 ∧ p.2 ≤ limit.2

theorem atTick_within {limit : Point2} (a : Within limit m.start) (b : Within limit m.finish)
    (speed tick : Nat) : Within limit (m.atTick speed tick) := by
  simp only [Within,atTick,slide] at *
  split <;> split <;> omega

/-- The earliest arrival tick. A stationary scroll takes zero ticks at any speed. -/
def ticks (speed : Nat) : Option Nat :=
  if m.distance = 0 then some 0
  else if speed = 0 then none
  else some ((m.distance + speed - 1) / speed)

theorem ticks_iff (speed deadline : Nat) :
    (∃ t, m.ticks speed = some t ∧ t ≤ deadline) ↔ m.distance ≤ deadline * speed := by
  unfold ticks
  split
  · simp_all
  split
  · simp_all
  · rename_i pos
    simp [Nat.div_le_iff_le_mul (Nat.pos_of_ne_zero pos)]
    omega

/-- Every offset lies in the viewport's legal range up to the deadline.
The speed bound applies to each transition, including the last one. -/
def Path (limit start : Point2) (speed deadline : Nat) (f : Nat → Point2) : Prop :=
  f 0 = start ∧ (∀ i, i ≤ deadline → Within limit (f i)) ∧
    ∀ i, i < deadline → CameraRig.travel (f (i+1)) (f i) ≤ speed

private theorem triangle (a b c : Nat) :
    (a-c)+(c-a) ≤ (a-b)+(b-a)+((b-c)+(c-b)) := by omega

theorem travel_triangle (a b c : Point2) :
    CameraRig.travel a c ≤ CameraRig.travel a b + CameraRig.travel b c := by
  have x := triangle a.1 b.1 c.1
  have y := triangle a.2 b.2 c.2
  unfold CameraRig.travel
  rw [Nat.add_assoc (_ + _) _ _]
  exact Nat.le_trans (Nat.add_le_add x y) (by omega)

theorem Path.bound {limit start : Point2} {speed deadline : Nat} {f : Nat → Point2}
    (h : Path limit start speed deadline f) :
    CameraRig.travel (f deadline) start ≤ deadline * speed := by
  induction deadline with
  | zero => simp [h.1,CameraRig.travel]
  | succ n ih =>
    have prev := ih ⟨h.1,fun i le => h.2.1 i (by omega),fun i lt => h.2.2 i (by omega)⟩
    have step := h.2.2 n (by omega)
    rw [Nat.succ_mul,Nat.add_comm (n*speed) speed]
    exact Nat.le_trans (travel_triangle _ _ _) (Nat.add_le_add step prev)

theorem travel_bound (speed ticks : Nat) :
    CameraRig.travel (m.atTick speed ticks) m.start ≤ ticks * speed := by
  induction ticks with
  | zero => simp [atTick_zero,CameraRig.travel]
  | succ i ih =>
    rw [Nat.succ_mul,Nat.add_comm (i*speed) speed]
    exact Nat.le_trans (travel_triangle _ _ _) (Nat.add_le_add (m.step_bound speed i) ih)

end ScrollMotion

namespace FocusScroll

variable {I S P A : Type} [DecidableEq I] (layout : FocusScroll S I)
  (panel : Panel I S P A) (state : S × I) (current : Point2)

def scrollView : ScrollView := ⟨panel.viewport,layout.screen state.1⟩

/-- Clamp the starting offset to the new screen before measuring movement. -/
def motion : Except ScrollIssue ScrollMotion :=
  let initial := (layout.scrollView panel state).clamp current
  (layout.resolve panel state initial).map fun goal => ⟨initial,goal⟩

/-- A legal path that shows every requested frame at the deadline. The frames
may be partially visible or obscured while the list moves. -/
def CanArrive (speed deadline : Nat) : Prop :=
  let v := layout.scrollView panel state
  ∃ t, panel.focusFrame state.1 state.2 = some t ∧
    ∃ f, ScrollMotion.Path v.limit (v.clamp current) speed deadline f ∧
      v.Clear (t :: layout.companions state.1 state.2) (layout.overlays state.1 state.2)
        (f deadline)

/-- The sampled path stays in bounds and reaches a clear offset exactly when
the speed budget suffices. -/
theorem motion_path {m : ScrollMotion} (ok : layout.motion panel state current = .ok m)
    (speed deadline : Nat) :
    let v := layout.scrollView panel state
    ScrollMotion.Path v.limit (v.clamp current) speed deadline (m.atTick speed) ∧
      ∃ t, panel.focusFrame state.1 state.2 = some t ∧
        (v.Clear (t :: layout.companions state.1 state.2) (layout.overlays state.1 state.2)
          (m.atTick speed deadline) ↔ m.distance ≤ deadline * speed) := by
  let v := layout.scrollView panel state
  let initial := v.clamp current
  unfold motion resolve at ok
  cases h : panel.focusFrame state.1 state.2 <;> rw [h] at ok
  · contradiction
  rename_i t
  have spec := v.resolveClear_spec t (layout.companions state.1 state.2)
    (layout.overlays state.1 state.2) initial
  change ((v.resolveClear t _ _ initial).map fun q => ScrollMotion.mk initial q) = .ok m at ok
  cases e : v.resolveClear t _ _ initial <;> rw [e] at ok spec
  · contradiction
  rename_i q
  change Except.ok (ε := ScrollIssue) (ScrollMotion.mk initial q) = .ok m at ok
  cases ok
  let trip := ScrollMotion.mk initial q
  have start : ScrollMotion.Within v.limit initial := ⟨Nat.min_le_right _ _,Nat.min_le_right _ _⟩
  have finish := (spec.1 t (by simp)).1
  have endOk : ScrollMotion.Within v.limit q := ⟨finish.1,finish.2.1⟩
  have run : ScrollMotion.Path v.limit initial speed deadline (trip.atTick speed) :=
    ⟨trip.atTick_zero speed,fun i _ => trip.atTick_within start endOk speed i,
      fun i _ => trip.step_bound speed i⟩
  refine ⟨run,t,rfl,fun clear => Nat.le_trans (spec.2 _ clear) run.bound,fun budget => ?_⟩
  rw [(trip.atTick_finish speed deadline).mpr budget]
  exact spec.1

theorem clamp_travel (v : ScrollView) (p q : Point2) :
    CameraRig.travel (v.clamp p) (v.clamp q) ≤ CameraRig.travel p q := by
  have axis (x y k : Nat) :
      (min x k - min y k) + (min y k - min x k) ≤ (x-y)+(y-x) := by omega
  unfold CameraRig.travel
  rw [Nat.add_assoc (_ + _) _ _,Nat.add_assoc (_ + _) (p.2-q.2)]
  exact Nat.add_le_add (axis _ _ _) (axis _ _ _)

/-- A feasible trip from another start bounds the nearest destination from
this one, even when the new layout clamps the two offsets differently. -/
theorem motion_bound {other : Point2} {speed deadline : Nat}
    (possible : layout.CanArrive panel state other speed deadline) :
    ∃ m, layout.motion panel state current = .ok m ∧
      m.distance ≤ deadline * speed + CameraRig.travel other current := by
  obtain ⟨t,frame,f,path,clear⟩ := possible
  let v := layout.scrollView panel state
  let initial := v.clamp current
  have le := Nat.le_trans (ScrollMotion.travel_triangle (f deadline) (v.clamp other) initial)
    (Nat.add_le_add path.bound (clamp_travel v other current))
  have spec := v.revealClear_spec t (layout.companions state.1 state.2)
    (layout.overlays state.1 state.2) initial
  unfold ScrollView.revealClear at spec
  unfold motion resolve
  rw [frame]
  dsimp only
  cases e : v.resolveClear t (layout.companions state.1 state.2)
      (layout.overlays state.1 state.2) initial <;> rw [e] at spec
  · exact False.elim (spec _ clear)
  · rename_i q
    refine ⟨⟨initial,q⟩,?_,Nat.le_trans (spec.2 _ clear) le⟩
    unfold initial v scrollView at e ⊢
    rw [e]
    rfl

/-- A missed deadline excludes every legal path, including other choices of
destination and other ways to divide the speed budget between the two axes. -/
theorem motion_iff (speed deadline : Nat) :
    (∃ m, layout.motion panel state current = .ok m ∧ m.distance ≤ deadline * speed) ↔
      layout.CanArrive panel state current speed deadline := by
  constructor
  · rintro ⟨m,ok,budget⟩
    obtain ⟨path,t,frame,clear⟩ := layout.motion_path panel state current ok speed deadline
    exact ⟨t,frame,_,path,clear.mpr budget⟩
  intro possible
  simpa [CameraRig.travel] using layout.motion_bound panel state current possible

/-- First possible display tick. Use motion to inspect geometric failures. -/
def arrival (speed : Nat) : Option Nat :=
  (layout.motion panel state current).toOption.bind fun m => m.ticks speed

theorem arrival_iff (speed deadline : Nat) :
    (∃ tick, layout.arrival panel state current speed = some tick ∧ tick ≤ deadline) ↔
      layout.CanArrive panel state current speed deadline := by
  rw [← motion_iff]
  unfold arrival
  cases layout.motion panel state current with
  | error => simp [Except.toOption]
  | ok m => simpa [Except.toOption] using m.ticks_iff speed deadline

/-- Least whole pixels per tick that suffice for this deadline. -/
def minimumSpeed (deadline : Nat) : Option Nat :=
  layout.arrival panel state current deadline

theorem minimumSpeed_iff (speed deadline : Nat) :
    (∃ rate, layout.minimumSpeed panel state current deadline = some rate ∧ rate ≤ speed) ↔
      layout.CanArrive panel state current speed deadline := by
  rw [minimumSpeed,arrival_iff,← motion_iff,← motion_iff,Nat.mul_comm]

end FocusScroll
end Gamelib
