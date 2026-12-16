import Gamelib.Space.Interpolation
import Gamelib.Time.Settings
import Gamelib.Physics.Motion
import Gamelib.Time.Capacity

namespace Gamelib.CameraShake
open Motion

variable {I : Type} (camera : I)

/-- Schedule successive signed screen offsets. Zero-length holds take no time. -/
def play (start : Nat) : List (Nat × Point) → List (Booking I Point)
  | [] => []
  | (hold,p) :: rest =>
    let tail := play (start + hold) rest
    if h : 0 < hold then ⟨camera,p,⟨start,start + hold,by omega⟩⟩ :: tail else tail

/-- Add displacements before measuring their length. -/
def mix (xs : List Point) : Point := ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)

def squared (p : Point) := p.1.natAbs ^ 2 + p.2.natAbs ^ 2

variable [DecidableEq I] (plan : List (Booking I Point))

def offset (t : Nat) := mix (Capacity.activeAt camera plan t)

/-- Apply shake after projection. Pass false for layers fixed to the screen. -/
def project (enabled moves : Bool) (t : Nat) (p : Point) : Point :=
  if enabled && moves then
    let d := offset camera plan t
    (p.1 + d.1,p.2 + d.2)
  else p

theorem fixed (enabled moves : Bool) (t : Nat) (p : Point)
    (off : enabled = false ∨ moves = false) :
    project camera plan enabled moves t p = p := by
  rcases off with h | h <;> simp [project,h]

/-- The first tick attaining the largest squared displacement, including idle time. -/
def peakTick := Capacity.peakTimeBy camera plan (fun xs => squared (mix xs))

theorem peakTick_spec (t : Nat) :
    squared (offset camera plan t) ≤ squared (offset camera plan (peakTick camera plan)) ∧
    (squared (offset camera plan t) = squared (offset camera plan (peakTick camera plan)) →
      peakTick camera plan ≤ t) :=
  Capacity.peakBy_spec camera plan (fun xs => squared (mix xs)) t

/-- Audit the authored motion with shake enabled. Equality at the radius is allowed. -/
def firstExcess? (radius : Nat) :=
  Capacity.firstFailure? camera plan (fun xs => decide (squared (mix xs) ≤ radius ^ 2))

theorem firstExcess_spec (radius : Nat) :
    match firstExcess? camera plan radius with
    | none => ∀ t, squared (offset camera plan t) ≤ radius ^ 2
    | some t => radius ^ 2 < squared (offset camera plan t) ∧
        ∀ u < t, squared (offset camera plan u) ≤ radius ^ 2 := by
  have h := Capacity.firstFailure_spec camera plan (fun xs => decide (squared (mix xs) ≤ radius ^ 2))
  unfold firstExcess? offset
  split <;> rename_i e <;> rw [e] at h <;> simpa using h

open CameraRig

variable {Id : Type} (shot : Shot) (targets : List (Target Id)) (panels : List Rect)

/-- Apply a pixel offset after zoom, preserving fractional and negative edges. -/
def shifted (d : Point) (world : Rect) : ScreenBox :=
  let b := shot.projectBox world
  ⟨b.left + d.1,b.top + d.2,b.right + d.1,b.bottom + d.2⟩

def Inside (b : ScreenBox) (w : Rect) : Prop :=
  w.x ≤ b.left ∧ b.left < b.right ∧ b.right ≤ (w.x : Rat) + w.width ∧
  w.y ≤ b.top ∧ b.top < b.bottom ∧ b.bottom ≤ (w.y : Rat) + w.height

inductive Issue (Id : Type) where
  | outside (target : Target Id)
  | covered (target : Target Id) (panel : Rect)
  deriving Repr, DecidableEq

private instance (b : ScreenBox) (w : Rect) : Decidable (Inside b w) := by
  unfold Inside
  infer_instance

private instance (a b : ScreenBox) : Decidable (a.Overlaps b) := by
  unfold ScreenBox.Overlaps
  infer_instance

/-- Check each assigned window and every fixed panel at one displacement. -/
def issues (d : Point) : List (Issue Id) :=
  targets.flatMap fun target =>
    let b := shifted shot d target.world
    (if Inside b target.window then [] else [Issue.outside target]) ++
      (panels.filter fun panel => decide (b.Overlaps (.ofRect panel))).map (.covered target)

theorem mem_outside (d : Point) (target : Target Id) :
    .outside target ∈ issues shot targets panels d ↔
      target ∈ targets ∧ ¬Inside (shifted shot d target.world) target.window := by
  simp [issues,List.mem_flatMap,List.mem_map]

theorem mem_covered (d : Point) (target : Target Id) (panel : Rect) :
    .covered target panel ∈ issues shot targets panels d ↔
      target ∈ targets ∧ panel ∈ panels ∧
      (shifted shot d target.world).Overlaps (.ofRect panel) := by
  simp [issues,List.mem_flatMap,List.mem_map]

def Clear (d : Point) : Prop :=
  ∀ target ∈ targets, Inside (shifted shot d target.world) target.window ∧
    ∀ panel ∈ panels, ¬(shifted shot d target.world).Overlaps (.ofRect panel)

theorem issues_empty_iff (d : Point) :
    issues shot targets panels d = [] ↔ Clear shot targets panels d := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h target ht
    exact ⟨Classical.byContradiction fun bad => h _ ((mem_outside shot targets panels d target).mpr ⟨ht,bad⟩),
      fun panel hp hit => h _ ((mem_covered shot targets panels d target panel).mpr ⟨ht,hp,hit⟩)⟩
  · rintro clear (target | ⟨target,panel⟩) h
    · obtain ⟨ht,bad⟩ := (mem_outside ..).mp h
      exact bad (clear target ht).1
    · obtain ⟨ht,hp,hit⟩ := (mem_covered ..).mp h
      exact (clear target ht).2 panel hp hit

/-- Audit an enabled shake over a fixed shot, including the unshaken view. -/
def firstIssue? :=
  Capacity.firstFailure? camera plan fun xs => (issues shot targets panels (mix xs)).isEmpty

theorem firstIssue_spec :
    match firstIssue? camera plan shot targets panels with
    | none => ∀ t, Clear shot targets panels (offset camera plan t)
    | some t => ¬Clear shot targets panels (offset camera plan t) ∧
        ∀ u < t, Clear shot targets panels (offset camera plan u) := by
  have h := Capacity.firstFailure_spec camera plan fun xs =>
    (issues shot targets panels (mix xs)).isEmpty
  unfold firstIssue? offset
  split <;> rename_i e <;> rw [e] at h <;> simpa [issues_empty_iff] using h

/-- Hide all shake while disabled. Enabling restores the current authored offset. -/
def withSettings (initial : Bool) (changes : Timeline Nat Bool) :=
  Booking.selectBy initial changes (fun enabled _ _ => enabled) plan

theorem offset_withSettings (initial : Bool) (changes : Timeline Nat Bool) (t : Nat) :
    offset camera (withSettings plan initial changes) t =
      if Timed.valueAt initial changes t then offset camera plan t else (0,0) := by
  unfold offset withSettings
  rw [Booking.activeAt_selectBy]
  cases Timed.valueAt initial changes t
  · rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
  · rw [List.filter_eq_self.mpr (by simp)]; rfl

end Gamelib.CameraShake
