import Gamelib.Interaction.Interface
import Gamelib.Space.PixelPath
import Gamelib.Time.Schedule
import Gamelib.Time.Settings
import Gamelib.Verification.Assignment.Basic

namespace Gamelib

/-- Edge distances in the same units as the viewport. -/
structure Insets where
  left : Nat := 0
  top : Nat := 0
  right : Nat := 0
  bottom : Nat := 0
  deriving Repr, DecidableEq

/-- Return the interior only when both axes retain at least one pixel. -/
def Rect.inset (r : Rect) (m : Insets) : Option Rect :=
  if m.left + m.right < r.width ∧ m.top + m.bottom < r.height then
    some ⟨r.x + m.left, r.y + m.top, r.width - m.left - m.right, r.height - m.top - m.bottom⟩
  else none

theorem Rect.inset_contains (r : Rect) (m : Insets) (p : Point2) :
    (∃ s, r.inset m = some s ∧ s.contains p) ↔
      r.x + m.left ≤ p.1 ∧ p.1 + m.right < r.x + r.width ∧
      r.y + m.top ≤ p.2 ∧ p.2 + m.bottom < r.y + r.height := by
  unfold inset
  split <;> simp [contains] <;> omega

theorem Rect.inset_fits {r s : Rect} {m : Insets} (h : r.inset m = some s) : r.fits s := by
  unfold inset at h
  split at h
  · cases h
    simp [fits]
    omega
  · contradiction

/-- Fixed sizes count pixels. Centering leaves an odd spare pixel on the trailing side. -/
inductive AxisLayout where
  | fill
  | leading (size : Nat)
  | center (size : Nat)
  | trailing (size : Nat)
  deriving Repr, DecidableEq

namespace AxisLayout

def minimum : AxisLayout → Nat
  | .fill => 1
  | .leading n | .center n | .trailing n => n

private def span (available : Nat) : AxisLayout → Nat × Nat
  | .fill => (0,available)
  | .leading n => (0,n)
  | .center n => ((available-n)/2,n)
  | .trailing n => (available-n,n)

private theorem span_bounds (a : AxisLayout) (n : Nat)
    (pos : 0 < a.minimum) (le : a.minimum ≤ n) :
    0 < (a.span n).2 ∧ (a.span n).1 + (a.span n).2 ≤ n := by
  cases a <;> simp [minimum,span] at * <;> omega

end AxisLayout

structure FrameSpec where
  horizontal : AxisLayout := .fill
  vertical : AxisLayout := .fill
  margins : Insets := {}
  deriving Repr, DecidableEq

namespace FrameSpec

variable (f : FrameSpec)

/-- Zero fixed sizes make the specification impossible on every viewport. -/
def minimum : Option Point2 :=
  if 0 < f.horizontal.minimum ∧ 0 < f.vertical.minimum then
    some (f.margins.left + f.horizontal.minimum + f.margins.right,
          f.margins.top + f.vertical.minimum + f.margins.bottom)
  else none

/-- Place a frame relative to its parent's origin. Never shrink a fixed size. -/
def place (r : Rect) : Option Rect := do
  let s ← r.inset f.margins
  guard (0 < f.horizontal.minimum && f.horizontal.minimum ≤ s.width &&
         0 < f.vertical.minimum && f.vertical.minimum ≤ s.height)
  let x := f.horizontal.span s.width
  let y := f.vertical.span s.height
  return ⟨s.x + x.1,s.y + y.1,x.2,y.2⟩

theorem place_iff (r : Rect) :
    (f.place r).isSome ↔ ∃ size, f.minimum = some size ∧ size.1 ≤ r.width ∧ size.2 ≤ r.height := by
  unfold place minimum Rect.inset
  split <;> split <;> simp [guard] <;> try omega
  split <;> simp [failure] <;> omega

theorem place_fits {r b : Rect} (h : f.place r = some b) :
    ∃ s, r.inset f.margins = some s ∧ s.fits b := by
  unfold place at h
  cases hs : r.inset f.margins with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s,rfl,?_⟩
    simp [hs,guard] at h
    split at h
    · rename_i ok
      obtain ⟨⟨⟨px,lx⟩,py⟩,ly⟩ := ok
      have bx := f.horizontal.span_bounds s.width px lx
      have bys := f.vertical.span_bounds s.height py ly
      simp at h
      subst b
      simp [Rect.fits]
      omega
    · contradiction

end FrameSpec

/-- List visible widgets that cross a protected edge, including disabled widgets.
An empty interior rejects every visible widget. -/
def Panel.outsideSafe {I C K A : Type} (p : Panel I C K A) (ctx : C) (m : Insets) : List I :=
  let safe := p.viewport.inset m
  ((p.shown ctx).filter fun w => !(safe.any (·.fits w.frame))).map Widget.id

theorem Panel.mem_outsideSafe {I C K A : Type} (p : Panel I C K A) (ctx : C)
    (m : Insets) (id : I) :
    id ∈ p.outsideSafe ctx m ↔ ∃ w ∈ p.widgets, w.visible ctx ∧ w.id = id ∧
      ¬∃ s, p.viewport.inset m = some s ∧ s.fits w.frame := by
  unfold outsideSafe
  cases p.viewport.inset m <;> simp [shown,and_assoc,and_comm,and_left_comm]

inductive StackAxis where
  | horizontal
  | vertical
  deriving Repr, DecidableEq

/-- Lay out rows from the top or columns from the left. -/
structure StackLayout where
  axis : StackAxis := .vertical
  gap : Nat := 0
  deriving Repr, DecidableEq

namespace StackLayout

variable (s : StackLayout)

def start (r : Rect) := match s.axis with
  | .horizontal => r.x
  | .vertical => r.y

def extent (r : Rect) := match s.axis with
  | .horizontal => r.width
  | .vertical => r.height

def breadth (r : Rect) := match s.axis with
  | .horizontal => r.height
  | .vertical => r.width

/-- Count the gaps between items, with no trailing gap. -/
def required (sizes : List Nat) := sizes.sum + s.gap * (sizes.length - 1)

/-- Allow spare space before, between or after items and arbitrary cross-axis alignment. -/
def Valid (r : Rect) (sizes : List Nat) (frames : List Rect) : Prop :=
  frames.map s.extent = sizes ∧ (∀ b ∈ frames, r.fits b) ∧
    frames.Pairwise fun a b => s.start a + s.extent a + s.gap ≤ s.start b

private def strip (r : Rect) (pos n : Nat) : Rect := match s.axis with
  | .horizontal => ⟨pos,r.y,n,r.height⟩
  | .vertical => ⟨r.x,pos,r.width,n⟩

private def pack (r : Rect) (pos : Nat) (sizes : List Nat) :=
  List.zipWith (s.strip r) (sizes.scanl (fun x n => x + n + s.gap) pos) sizes

/-- Fill the cross axis. Reject the whole list if an item is empty or space runs out. -/
def place (r : Rect) (sizes : List Nat) : Option (List Rect) :=
  if (sizes = [] ∨ 0 < s.breadth r) ∧ 0 ∉ sizes ∧ s.required sizes ≤ s.extent r then
    some (s.pack r (s.start r) sizes)
  else none

private theorem required_cons (n : Nat) (ns : List Nat) :
    s.required (n :: ns) = n + (if ns = [] then 0 else s.gap) + s.required ns := by
  cases ns <;> simp [required,Nat.mul_succ] <;> omega

private theorem pack_valid (r : Rect) (pos : Nat) (ns : List Nat)
    (wide : ns = [] ∨ 0 < s.breadth r) (positive : 0 ∉ ns)
    (lo : s.start r ≤ pos)
    (hi : ns = [] ∨ pos + s.required ns ≤ s.start r + s.extent r) :
    s.Valid r ns (s.pack r pos ns) ∧ ∀ b ∈ s.pack r pos ns, pos ≤ s.start b := by
  induction ns generalizing pos with
  | nil => simp [pack,Valid]
  | cons n ns ih =>
    have width := wide.resolve_left (by simp)
    simp only [List.mem_cons,not_or] at positive
    rw [required_cons] at hi
    have bound := hi.resolve_left (by simp)
    have tail : ns = [] ∨ pos + n + s.gap + s.required ns ≤ s.start r + s.extent r := by
      by_cases e : ns = []
      · exact Or.inl e
      · simp [e] at bound
        exact Or.inr (by omega)
    obtain ⟨⟨sizes,fits,order⟩,after⟩ :=
      ih (pos+n+s.gap) (Or.inr width) positive.2 (by omega) tail
    have base : s.start (s.strip r pos n) = pos := by cases e : s.axis <;> simp [start,strip,e]
    have size : s.extent (s.strip r pos n) = n := by cases e : s.axis <;> simp [extent,strip,e]
    have ok : r.fits (s.strip r pos n) := by
      cases e : s.axis <;> simp [strip,Rect.fits,start,extent,breadth,e] at width lo bound ⊢ <;> omega
    have step : s.pack r pos (n :: ns) = s.strip r pos n :: s.pack r (pos+n+s.gap) ns := by
      simp [pack,List.scanl_cons]
    rw [step]
    simp only [Valid,List.map_cons,size,sizes,List.forall_mem_cons,List.pairwise_cons,base]
    exact ⟨⟨trivial,⟨ok,fits⟩,after,order⟩,Nat.le_refl _,fun b m => Nat.le_trans (by omega) (after b m)⟩

theorem place_valid {r : Rect} {ns : List Nat} {bs : List Rect}
    (h : s.place r ns = some bs) : s.Valid r ns bs := by
  unfold place at h
  split at h
  · rename_i ok
    cases h
    exact (s.pack_valid r (s.start r) ns ok.1 ok.2.1 (Nat.le_refl _)
      (Or.inr (Nat.add_le_add_left ok.2.2 _))).1
  · contradiction

private theorem bounds {r b : Rect} (fit : r.fits b) :
    0 < s.breadth r ∧ 0 < s.extent b ∧ s.start r ≤ s.start b ∧
      s.start b + s.extent b ≤ s.start r + s.extent r := by
  cases e : s.axis <;> simp [Rect.fits,start,extent,breadth,e] at fit ⊢ <;> omega

private theorem needed (r : Rect) (bs : List Rect)
    (fits : ∀ b ∈ bs, r.fits b)
    (order : bs.Pairwise fun a b => s.start a + s.extent a + s.gap ≤ s.start b)
    (pos : Nat) (lo : ∀ b ∈ bs, pos ≤ s.start b) :
    bs = [] ∨ pos + s.required (bs.map s.extent) ≤ s.start r + s.extent r := by
  induction bs generalizing pos with
  | nil => exact Or.inl rfl
  | cons a bs ih =>
    have head := (s.bounds (fits a (by simp))).2.2.2
    have first := lo a (by simp)
    obtain ⟨later,ord⟩ := List.pairwise_cons.mp order
    have tail := ih (fun b m => fits b (List.mem_cons_of_mem _ m)) ord _ later
    right
    rw [List.map_cons,required_cons]
    by_cases e : bs = []
    · simp [e,required] at *
      omega
    · simp [e] at tail ⊢
      omega

/-- Failure rules out even layouts that leave extra gaps or use narrower strips. -/
theorem place_iff (r : Rect) (ns : List Nat) :
    (s.place r ns).isSome ↔ ∃ bs, s.Valid r ns bs := by
  constructor
  · intro ok
    obtain ⟨bs,h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨bs,s.place_valid h⟩
  · rintro ⟨bs,rfl,fits,order⟩
    have req := s.needed r bs fits order (s.start r) (fun b m => (s.bounds (fits b m)).2.2.1)
    have positive : 0 ∉ bs.map s.extent := by
      intro mem
      obtain ⟨b,m,eq⟩ := List.mem_map.mp mem
      have := (s.bounds (fits b m)).2.1
      omega
    unfold place
    rw [ite_eq_left]
    · rfl
    refine ⟨?_,positive,?_⟩
    · cases bs with
      | nil => exact Or.inl rfl
      | cons b bs => exact Or.inr (s.bounds (fits b (by simp))).1
    · rcases req with eq | bound
      · simp [eq,required]
      · omega

theorem disjoint {r : Rect} {ns : List Nat} {bs : List Rect}
    (h : s.Valid r ns bs) : bs.Pairwise fun a b => ¬a.overlaps b := by
  apply h.2.2.imp
  intro a b sep
  cases e : s.axis <;> simp [start,extent,Rect.overlaps,e] at sep ⊢ <;> omega

/-- Shrink the requested gap only as far as necessary. Keep it for zero or one item. -/
def fitGap (r : Rect) (ns : List Nat) : Option Nat :=
  if (ns = [] ∨ 0 < s.breadth r) ∧ 0 ∉ ns ∧ ns.sum ≤ s.extent r then
    let count := ns.length - 1
    some (if count = 0 then s.gap else min s.gap ((s.extent r - ns.sum) / count))
  else none

/-- Every gap up to the result is feasible. Larger gaps exceed the request or run out of space. -/
theorem fitGap_iff (r : Rect) (ns : List Nat) (g : Nat) :
    (∃ best, s.fitGap r ns = some best ∧ g ≤ best) ↔
      g ≤ s.gap ∧ ∃ bs, ({s with gap := g}).Valid r ns bs := by
  rw [← place_iff]
  have eq : (StackLayout.mk s.axis g).extent r = s.extent r := rfl
  have wide : (StackLayout.mk s.axis g).breadth r = s.breadth r := rfl
  simp only [fitGap,place,required,eq,wide]
  by_cases zero : ns.length - 1 = 0
  · simp [zero]
    grind
  · have pos : 0 < ns.length - 1 := by omega
    simp [zero,and_assoc,Nat.le_min,Nat.le_div_iff_mul_le pos]
    grind

end StackLayout

private def placementChoices {A C : Type} (options : A → List C) (fits : A × C → Bool) (b : A) :=
  ((options b).filter fun c => fits (b,c)).map (b,·)

private theorem placementPicks {A C : Type} (options : A → List C) (fits : A × C → Bool)
    (items : List A) (plan : List (A × C)) :
    Assignment.Picks (items.map (placementChoices options fits)) plan ↔ plan.map Prod.fst = items ∧
      ∀ e ∈ plan, e.2 ∈ options e.1 ∧ fits e := by
  induction items generalizing plan with
  | nil => cases plan <;> simp [Assignment.Picks]
  | cons b items ih =>
    cases plan with
    | nil => simp [Assignment.Picks]
    | cons e plan =>
      obtain ⟨x,c⟩ := e
      simp [Assignment.Picks,placementChoices,ih]
      grind

/-- Candidate placements share a screen. Each occurrence keeps its chosen
rectangle throughout its half-open time window. -/
structure TimedLayout (I T C : Type) where
  safe : Rect
  options : Booking I T → List C
  frame : Booking I T → C → Rect

namespace TimedLayout
variable {I T C : Type} (layout : TimedLayout I T C)

private abbrev Entry (I T C : Type) := Booking I T × C

/-- First shared tick and top-left shared pixel, if both exist. -/
def collision? (a b : Booking I T × C) : Option (Nat × Point2) :=
  let x := layout.frame a.1 a.2
  let y := layout.frame b.1 b.2
  if a.1.slot.overlap b.1.slot && x.overlaps y then
    some (max a.1.slot.start b.1.slot.start,max x.x y.x,max x.y y.y)
  else none

def Shared (a b : Booking I T × C) (t : Nat) (p : Point2) :=
  a.1.slot.active t ∧ b.1.slot.active t ∧
    (layout.frame a.1 a.2).contains p ∧ (layout.frame b.1 b.2).contains p

theorem collision?_spec (a b : Booking I T × C) :
    match layout.collision? a b with
    | none => ∀ t p, ¬layout.Shared a b t p
    | some (t,p) => layout.Shared a b t p ∧
      ∀ u q, layout.Shared a b u q → t ≤ u ∧ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  simp only [collision?]
  have ord := a.1.slot.ordered
  have ord' := b.1.slot.ordered
  by_cases hit : (a.1.slot.overlap b.1.slot &&
      (layout.frame a.1 a.2).overlaps (layout.frame b.1 b.2)) = true
  · rw [ite_eq_left hit]
    simp only [Shared,Window.active,Rect.contains,Window.overlap,Rect.overlaps,
      Bool.and_eq_true,decide_eq_true_eq] at *
    constructor
    · omega
    · intros; omega
  · rw [ite_eq_right hit]
    rintro t p ⟨ha,hb,pa,pb⟩
    simp only [Bool.and_eq_true] at hit
    exact hit ⟨(Window.shared ..).mpr ⟨t,ha,hb⟩,Rect.shared pa pb⟩

private def clear (a b : Entry I T C) := (layout.collision? a b).isNone

private theorem clear_iff (a b : Entry I T C) :
    layout.clear a b ↔ ∀ t p, ¬layout.Shared a b t p := by
  have spec := layout.collision?_spec a b
  unfold clear
  cases h : layout.collision? a b with
  | none => rw [h] at spec; exact iff_of_true rfl spec
  | some hit =>
    obtain ⟨t,p⟩ := hit
    rw [h] at spec
    exact iff_of_false (by simp) (fun no => no t p spec.1)

/-- Each booking has one permitted, positive-area frame inside the safe area.
No two occurrences share a pixel at the same tick. -/
def Valid (items : List (Booking I T)) (plan : List (Booking I T × C)) :=
  plan.map Prod.fst = items ∧
  (∀ e ∈ plan, e.2 ∈ layout.options e.1 ∧ layout.safe.fits (layout.frame e.1 e.2)) ∧
  plan.Pairwise (fun a b => ∀ t p, ¬layout.Shared a b t p)

private def choices :=
  placementChoices layout.options fun e => layout.safe.fits (layout.frame e.1 e.2)

private theorem valid_iff (items : List (Booking I T)) (plan : List (Entry I T C)) :
    Assignment.Valid layout.clear (items.map layout.choices) plan ↔ layout.Valid items plan := by
  simp only [Assignment.Valid,choices,placementPicks,clear_iff,Valid,and_assoc]

/-- Check one proposed placement per booking without running the solver. -/
def check [DecidableEq C] (items : List (Booking I T)) (slots : List C) :=
  let ps := items.zip slots
  items.length == slots.length &&
    ps.all (fun e => (layout.options e.1).contains e.2 && layout.safe.fits (layout.frame e.1 e.2)) &&
    decide (ps.Pairwise fun a b => layout.clear a b)

theorem check_iff [DecidableEq C] (items : List (Booking I T)) (slots : List C) :
    layout.check items slots ↔
      items.length = slots.length ∧ layout.Valid items (items.zip slots) := by
  by_cases eq : items.length = slots.length
  · simp [check,Valid,eq,List.map_fst_zip (Nat.le_of_eq eq),clear_iff]
  · simp [check,eq]

/-- Place all occurrences in input order or return none if no complete plan fits. -/
def place (items : List (Booking I T)) : Option (List (Booking I T × C)) :=
  Assignment.solve layout.clear (items.map layout.choices)

theorem place_valid {items : List (Booking I T)} {plan : List (Booking I T × C)}
    (h : layout.place items = some plan) : layout.Valid items plan :=
  (layout.valid_iff ..).mp (Assignment.solve_valid _ h)

theorem place_check [DecidableEq C] {items : List (Booking I T)} {plan : List (Booking I T × C)}
    (h : layout.place items = some plan) : layout.check items (plan.map Prod.snd) := by
  have valid := layout.place_valid h
  rw [check_iff,← List.zip_of_prod valid.1 rfl]
  exact ⟨by rw [← valid.1]; simp,valid⟩

theorem place_none_iff (items : List (Booking I T)) :
    layout.place items = none ↔ ¬∃ plan, layout.Valid items plan := by
  simp only [place,Assignment.solve_none_iff,valid_iff,not_exists]

/-- Isolate an inclusion-minimal set of bookings that cannot fit together. -/
def conflict (items : List (Booking I T)) :=
  Assignment.conflict layout.clear layout.choices items

theorem conflict_none_iff (items : List (Booking I T)) :
    layout.conflict items = none ↔ ∃ plan, layout.Valid items plan := by
  simp only [conflict,Assignment.conflict_none_iff,Assignment.Feasible,valid_iff]

theorem conflict_minimal {items core : List (Booking I T)}
    (h : layout.conflict items = some core) :
    core.Sublist items ∧ (¬∃ plan, layout.Valid core plan) ∧
      ∀ xs, xs.Sublist core → xs.length < core.length → ∃ plan, layout.Valid xs plan := by
  simpa only [Assignment.Feasible,valid_iff] using
    Assignment.conflict_minimal layout.clear layout.choices h

end TimedLayout

/-- Each candidate follows a path in absolute ticks. The frame function maps
the current anchor to the rectangle occupied by the notice. -/
structure MovingLayout (I T C : Type) where
  safe : Rect
  options : Booking I T → List C
  path : Booking I T → C → PixelPath
  frame : Booking I T → C → Point2 → Rect

namespace MovingLayout
variable {I T C : Type} (layout : MovingLayout I T C)

def frameAt (a : Booking I T × C) (t : Nat) :=
  layout.frame a.1 a.2 ((layout.path a.1 a.2).position t)

/-- Active intervals with a zero-area frame or a frame outside the safe area. -/
def unsafeRuns (a : Booking I T × C) :=
  let path := layout.path a.1 a.2
  let render := layout.frame a.1 a.2
  Timed.matchRuns (render path.first.event) (path.changes render) () []
    (fun r _ => !layout.safe.fits r) a.1.slot

theorem unsafeRuns_spec (a : Booking I T × C) :
    let ws := layout.unsafeRuns a
    ws.Pairwise (fun u v => u.stop < v.start) ∧
      ∀ t, (∃ s ∈ ws, s.active t) ↔ a.1.slot.active t ∧ ¬layout.safe.fits (layout.frameAt a t) := by
  simp only [unsafeRuns]
  refine ⟨(Timed.matchRuns_spec ..).1,fun t => ?_⟩
  rw [(Timed.matchRuns_spec ..).2]
  simp [PixelPath.replay,frameAt]

/-- Intersect the booking windows before comparing the two paths. -/
def collisionRuns (a b : Booking I T × C) : List Window :=
  let lo := max a.1.slot.start b.1.slot.start
  let hi := min a.1.slot.stop b.1.slot.stop
  if h : lo < hi then
    let x := layout.path a.1 a.2
    let y := layout.path b.1 b.2
    let f := layout.frame a.1 a.2
    let g := layout.frame b.1 b.2
    Timed.matchRuns (f x.first.event) (x.changes f) (g y.first.event) (y.changes g)
      Rect.overlaps ⟨lo,hi,h⟩
  else []

def Shared (a b : Booking I T × C) (t : Nat) (p : Point2) :=
  a.1.slot.active t ∧ b.1.slot.active t ∧
    (layout.frameAt a t).contains p ∧ (layout.frameAt b t).contains p

theorem collisionRuns_spec (a b : Booking I T × C) :
    let ws := layout.collisionRuns a b
    ws.Pairwise (fun u v => u.stop < v.start) ∧
      ∀ t, (∃ s ∈ ws, s.active t) ↔ ∃ p, layout.Shared a b t p := by
  simp only [collisionRuns]
  split
  · refine ⟨(Timed.matchRuns_spec ..).1,fun t => ?_⟩
    rw [(Timed.matchRuns_spec ..).2,PixelPath.replay,PixelPath.replay]
    let x := layout.frameAt a t
    let y := layout.frameAt b t
    constructor
    · rintro ⟨on,hit⟩
      change x.overlaps y at hit
      refine ⟨(max x.x y.x,max x.y y.y),?_,?_,?_,?_⟩
      all_goals
        simp only [x,y,Window.active,Rect.overlaps,Rect.contains,Bool.and_eq_true,decide_eq_true_eq] at *
        omega
    · rintro ⟨p,ha,hb,pa,pb⟩
      exact ⟨by simp [Window.active] at ha hb ⊢; omega,Rect.shared pa pb⟩
  · refine ⟨by simp,fun t => ?_⟩
    simp only [List.not_mem_nil,false_and,exists_false, false_iff]
    rintro ⟨p,ha,hb,_⟩
    simp [Window.active] at ha hb
    omega

private theorem firstRun (ws : List Window) (P : Nat → Prop)
    (spec : ws.Pairwise (fun u v => u.stop < v.start) ∧
      ∀ t, (∃ s ∈ ws, s.active t) ↔ P t) :
    match ws.head?.map Window.start with
    | none => ∀ t, ¬ P t
    | some t => P t ∧ ∀ u, P u → t ≤ u := by
  obtain ⟨order,iff⟩ := spec
  cases ws with
  | nil => simp [← iff]
  | cons s rest =>
    have ord := s.ordered
    refine ⟨(iff _).mp ⟨s,by simp,by simp [Window.active,ord]⟩,fun u h => ?_⟩
    obtain ⟨v,m,on⟩ := (iff u).mpr h
    simp [Window.active] at on
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := (List.pairwise_cons.mp order).1 v m
      omega

/-- First active tick when the frame fails the safe-area check. -/
def firstUnsafe? (a : Booking I T × C) : Option Nat :=
  (layout.unsafeRuns a).head?.map Window.start

theorem firstUnsafe?_spec (a : Booking I T × C) :
    let bad := fun t => a.1.slot.active t ∧ ¬layout.safe.fits (layout.frameAt a t)
    match layout.firstUnsafe? a with
    | none => ∀ t, ¬ bad t
    | some t => bad t ∧ ∀ u, bad u → t ≤ u :=
  firstRun _ _ (layout.unsafeRuns_spec a)

/-- Top-left shared pixel at the earliest active collision tick. -/
def collision? (a b : Booking I T × C) : Option (Nat × Point2) :=
  ((layout.collisionRuns a b).head?.map Window.start).map fun t =>
    let x := layout.frameAt a t
    let y := layout.frameAt b t
    (t,max x.x y.x,max x.y y.y)

theorem collision?_spec (a b : Booking I T × C) :
    match layout.collision? a b with
    | none => ∀ t p, ¬layout.Shared a b t p
    | some (t,p) => layout.Shared a b t p ∧
      (∀ u q, layout.Shared a b u q → t ≤ u) ∧
      ∀ q, layout.Shared a b t q → p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  have first := firstRun _ _ (layout.collisionRuns_spec a b)
  unfold collision?
  cases e : (layout.collisionRuns a b).head?.map Window.start with
  | none => simpa [e] using first
  | some t =>
    rw [e] at first
    obtain ⟨⟨p,ha,hb,pa,pb⟩,early⟩ := first
    refine ⟨⟨ha,hb,?_,?_⟩,fun u q h => early u ⟨q,h⟩,?_⟩
    all_goals
      simp only [Shared,Rect.contains,decide_eq_true_eq] at *
      omega

private theorem empty_iff (ws : List Window) :
    ws.isEmpty ↔ ∀ t, ¬∃ s ∈ ws, s.active t := by
  cases ws with
  | nil => simp
  | cons s rest =>
    exact iff_of_false (by simp) (fun h => h s.start ⟨s,by simp,by simp [Window.active,s.ordered]⟩)

private def fits (a : Booking I T × C) := (layout.unsafeRuns a).isEmpty
private def clear (a b : Booking I T × C) := (layout.collisionRuns a b).isEmpty

private theorem fits_iff (a : Booking I T × C) :
    layout.fits a ↔ ∀ t, a.1.slot.active t → layout.safe.fits (layout.frameAt a t) := by
  rw [fits,empty_iff]
  simp [(layout.unsafeRuns_spec a).2]

private theorem clear_iff (a b : Booking I T × C) :
    layout.clear a b ↔ ∀ t p, ¬layout.Shared a b t p := by
  simp only [clear,empty_iff,(layout.collisionRuns_spec a b).2,not_exists]

/-- One permitted path per occurrence, entirely inside the safe area while
active, with no pixel shared by two notices at any tick. -/
def Valid (items : List (Booking I T)) (plan : List (Booking I T × C)) :=
  plan.map Prod.fst = items ∧
  (∀ e ∈ plan, e.2 ∈ layout.options e.1 ∧
    ∀ t, e.1.slot.active t → layout.safe.fits (layout.frameAt e t)) ∧
  plan.Pairwise (fun a b => ∀ t p, ¬layout.Shared a b t p)

private def choices := placementChoices layout.options layout.fits

private theorem valid_iff (items : List (Booking I T)) (plan : List (Booking I T × C)) :
    Assignment.Valid layout.clear (items.map layout.choices) plan ↔ layout.Valid items plan := by
  simp only [Assignment.Valid,choices,placementPicks,clear_iff,fits_iff,Valid,and_assoc]

/-- Validate one proposed path choice per booking. -/
def check [DecidableEq C] (items : List (Booking I T)) (slots : List C) :=
  let ps := items.zip slots
  items.length == slots.length &&
    ps.all (fun e => (layout.options e.1).contains e.2 && layout.fits e) &&
    decide (ps.Pairwise fun a b => layout.clear a b)

theorem check_iff [DecidableEq C] (items : List (Booking I T)) (slots : List C) :
    layout.check items slots ↔
      items.length = slots.length ∧ layout.Valid items (items.zip slots) := by
  by_cases eq : items.length = slots.length
  · simp [check,Valid,eq,List.map_fst_zip (Nat.le_of_eq eq),clear_iff,fits_iff]
  · simp [check,eq]

/-- Choose paths for all occurrences in input order or return none if no complete plan fits. -/
def place (items : List (Booking I T)) : Option (List (Booking I T × C)) :=
  Assignment.solve layout.clear (items.map layout.choices)

theorem place_valid {items : List (Booking I T)} {plan : List (Booking I T × C)}
    (h : layout.place items = some plan) : layout.Valid items plan :=
  (layout.valid_iff ..).mp (Assignment.solve_valid _ h)

theorem place_check [DecidableEq C] {items : List (Booking I T)} {plan : List (Booking I T × C)}
    (h : layout.place items = some plan) : layout.check items (plan.map Prod.snd) := by
  have valid := layout.place_valid h
  rw [check_iff,← List.zip_of_prod valid.1 rfl]
  exact ⟨by rw [← valid.1]; simp,valid⟩

theorem place_none_iff (items : List (Booking I T)) :
    layout.place items = none ↔ ¬∃ plan, layout.Valid items plan := by
  simp only [place,Assignment.solve_none_iff,valid_iff,not_exists]

/-- Isolate an inclusion-minimal set of bookings that cannot fit together. -/
def conflict (items : List (Booking I T)) :=
  Assignment.conflict layout.clear layout.choices items

theorem conflict_none_iff (items : List (Booking I T)) :
    layout.conflict items = none ↔ ∃ plan, layout.Valid items plan := by
  simp only [conflict,Assignment.conflict_none_iff,Assignment.Feasible,valid_iff]

theorem conflict_minimal {items core : List (Booking I T)}
    (h : layout.conflict items = some core) :
    core.Sublist items ∧ (¬∃ plan, layout.Valid core plan) ∧
      ∀ xs, xs.Sublist core → xs.length < core.length → ∃ plan, layout.Valid xs plan := by
  simpa only [Assignment.Feasible,valid_iff] using
    Assignment.conflict_minimal layout.clear layout.choices h

end MovingLayout
end Gamelib
