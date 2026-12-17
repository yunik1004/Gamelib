import Gamelib.Core.Threshold.Witness
import Gamelib.Presentation.CaptionSchedule.Retime

namespace Gamelib.Caption.Panel

variable {C T : Type} (p : Panel C T) (lead linger : Nat)

section Joint
variable (panels : List (Panel C T))

/-- Return the least common width and one synchronized track at that width. -/
def minimumTogether (rows : List (Caption C)) (screen : Nat) :=
  Threshold.findWith? (fun w => retimeTogether lead linger panels w rows) screen

theorem minimumTogether_spec (rows : List (Caption C)) (screen : Nat) :
    match minimumTogether lead linger panels rows screen with
    | none => ∀ w, w ≤ screen → ¬ CanSynchronize lead linger panels rows w
    | some (w,out) => Retimed lead linger rows out ∧ (∀ q ∈ panels, q.Fits out w) ∧
        w ≤ screen ∧ ∀ k, CanSynchronize lead linger panels rows k → w ≤ k := by
  have spec := Threshold.findWith_valid (fun w => retimeTogether lead linger panels w rows) screen
    (fun w ys => Retimed lead linger rows ys ∧ ∀ q ∈ panels, q.Fits ys w)
    (by
      intro w
      have ok := retimeTogether_spec lead linger panels w rows
      cases h : retimeTogether lead linger panels w rows <;> rw [h] at ok
      · exact fun ys v => ok ys v.1 v.2
      · exact ok)
    (fun ⟨r,fit⟩ le => ⟨r,fun q m => (fit q m).mono le⟩)
  unfold minimumTogether
  split at spec <;> rename_i h <;> rw [h] <;> simpa only [CanSynchronize,and_assoc] using spec

variable (allow : Caption C → Bool)

/-- Find the narrowest shared panel under a width-independent timing rule. -/
def minimumWhere (rows : List (Caption C)) (screen : Nat) :=
  Threshold.findWith? (fun w => retimeWhere lead linger panels w allow rows) screen

theorem minimumWhere_spec (rows : List (Caption C)) (screen : Nat) :
    match minimumWhere lead linger panels allow rows screen with
    | none => ∀ w, w ≤ screen → ¬ CanRetimeWhere lead linger panels allow rows w
    | some (w,out) => Retimed lead linger rows out ∧ out.all allow ∧
        (∀ q ∈ panels, q.Fits out w) ∧ w ≤ screen ∧
        ∀ k, CanRetimeWhere lead linger panels allow rows k → w ≤ k := by
  have spec := Threshold.findWith_valid (fun w => retimeWhere lead linger panels w allow rows) screen
    (fun w ys => Retimed lead linger rows ys ∧ ys.all allow ∧ ∀ q ∈ panels, q.Fits ys w)
    (by
      intro w
      have ok := retimeWhere_spec lead linger panels w allow rows
      cases h : retimeWhere lead linger panels w allow rows <;> rw [h] at ok
      · exact fun ys v => ok ys v.1 v.2.1 v.2.2
      · exact ok)
    (fun ⟨r,a,fit⟩ le => ⟨r,a,fun q m => (fit q m).mono le⟩)
  unfold minimumWhere
  split at spec <;> rename_i h <;> rw [h] <;> simpa only [CanRetimeWhere,and_assoc] using spec

end Joint

/-- Find the least width allowing both timing adjustments and line breaks. -/
def minimumRetimedWidth (rows : List (Caption C)) (screen : Nat) :=
  Threshold.find? (fun w => (p.retime lead linger w rows).isSome) screen

theorem minimumRetimedWidth_spec (rows : List (Caption C)) (screen : Nat) :
    match p.minimumRetimedWidth lead linger rows screen with
    | none => ∀ w, w ≤ screen → ¬ p.CanRetime lead linger rows w
    | some w => p.CanRetime lead linger rows w ∧ w ≤ screen ∧
        ∀ k, p.CanRetime lead linger rows k → w ≤ k :=
  Threshold.find_spec _ _ (fun w => p.retime_iff lead linger w rows)
    (fun ok le => ok.mono le) screen

/-- Return the minimum width and the schedule found at that width, without
running the timing search again. The screen limit is inclusive. -/
def minimumRetimed (rows : List (Caption C)) (screen : Nat) :=
  minimumTogether lead linger [p] rows screen

theorem minimumRetimed_spec (rows : List (Caption C)) (screen : Nat) :
    match p.minimumRetimed lead linger rows screen with
    | none => ∀ w, w ≤ screen → ¬ p.CanRetime lead linger rows w
    | some (w,out) => Retimed lead linger rows out ∧ p.Fits out w ∧
        w ≤ screen ∧ ∀ k, p.CanRetime lead linger rows k → w ≤ k := by
  simpa [minimumRetimed,CanSynchronize,CanRetime] using
    minimumTogether_spec lead linger [p] rows screen

theorem minimumRetimed_eq (rows : List (Caption C)) (screen : Nat) :
    p.minimumRetimed lead linger rows screen =
      (p.minimumRetimedWidth lead linger rows screen).bind fun w =>
        (p.retime lead linger w rows).map (Prod.mk w) :=
  Threshold.findWith_eq (fun w => p.retime lead linger w rows) screen

theorem minimumRetimed_width (rows : List (Caption C)) (screen : Nat) :
    (p.minimumRetimed lead linger rows screen).map Prod.fst =
      p.minimumRetimedWidth lead linger rows screen := by
  rw [minimumRetimed_eq]
  have spec := p.minimumRetimedWidth_spec lead linger rows screen
  cases h : p.minimumRetimedWidth lead linger rows screen with
  | none => rfl
  | some w =>
    rw [h] at spec
    obtain ⟨out,found⟩ := Option.isSome_iff_exists.mp ((p.retime_iff lead linger w rows).mpr spec.1)
    simp [found]

end Gamelib.Caption.Panel
