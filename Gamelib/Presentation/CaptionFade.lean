import Gamelib.Presentation.CaptionSchedule.Solver
import Gamelib.Interaction.TextFade
import Gamelib.Presentation.CaptionPanel

namespace Gamelib.Caption
variable {C T : Type} (row : Caption C)

/-- The slot includes both ramps. An unavailable interval gives zero
readable ticks, even if the row occupies the panel for much longer. -/
def readableTicks (contrast : Contrast) (fade : Fade) : Nat :=
  match (TextFade.mk contrast row.slot row.slot fade).readableWindow with
  | none => 0
  | some w => w.stop - w.start

theorem readableTicks_eq (contrast : Contrast) (fade : Fade) {level : Rat}
    (ok : contrast.minimumInkOpacity = some level) :
    row.readableTicks contrast fade =
      fade.gainTicks row.slot level (row.slot.stop - row.slot.start) := by
  by_cases h : 0 < fade.gainTicks row.slot level (row.slot.stop - row.slot.start)
  · simp [readableTicks,TextFade.readableWindow,ok,h]
  · simp [readableTicks,TextFade.readableWindow,ok,h]; omega

inductive FadeIssue (C : Type) where
  | noContrast (row : Caption C)
  | short (row : Caption C) (actual required : Nat)
  deriving Repr

namespace Panel
variable (p : Panel C T) (contrast : Caption C → Contrast) (fade : Caption C → Fade)
  (rows : List (Caption C))

/-- Audit the actual slots, including ramps clipped by short displays. -/
def fadeIssues : List (FadeIssue C) :=
  rows.filterMap fun r =>
    let c := contrast r
    if !c.passes then some (.noContrast r)
    else
      let actual := r.readableTicks c (fade r)
      let need := p.ticks r.content
      if actual < need then some (.short r actual need) else none

theorem fadeIssues_empty :
    p.fadeIssues contrast fade rows = [] ↔
      ∀ r ∈ rows, (contrast r).passes ∧
        p.ticks r.content ≤ r.readableTicks (contrast r) (fade r) := by
  simp only [fadeIssues,List.filterMap_eq_nil_iff]
  apply forall_congr'
  intro r
  split <;> grind

/-- Keep line demand for the entire slot. Only the readable part counts
towards the reading requirement. -/
def checkFades (width : Nat) :=
  p.check rows width && (p.fadeIssues contrast fade rows).isEmpty

theorem checkFades_iff (width : Nat) :
    p.checkFades contrast fade rows width ↔ p.Fits rows width ∧
      ∀ r ∈ rows, (contrast r).passes ∧
        p.ticks r.content ≤ r.readableTicks (contrast r) (fade r) := by
  simp only [checkFades,Bool.and_eq_true,check_iff,List.isEmpty_iff,fadeIssues_empty]

/-- Plan with an uncut rise and fall shared across this panel. Use the
result with the existing width and timing searches. -/
def withTextFade (c : Contrast) (f : Fade) : Option (Panel C T) :=
  c.minimumInkOpacity.map fun level =>
    {p with ticks := fun text => f.fullSpan level (p.ticks text)}

theorem withTextFade_iff (c : Contrast) (f : Fade) {q : Panel C T}
    (made : p.withTextFade c f = some q) (width : Nat) :
    q.Fits rows width ↔ p.checkFades (fun _ => c) (fun _ => f) rows width ∧
      ∀ r ∈ rows, f.rise ≤ r.slot.stop - r.slot.start ∧ f.fall ≤ r.slot.stop - r.slot.start := by
  obtain ⟨level,hit,rfl⟩ := Option.map_eq_some_iff.mp made
  have pass : c.passes := by
    have := c.minimumInkOpacity_none
    grind
  have hi := ((c.inkPasses_iff _).mp (c.minimumInkOpacity_optimal hit).1).2.2.1
  rw [checkFades_iff]
  simp only [Fits,readableTicks_eq _ _ _ hit,Fade.fullSpan_iff _ _ _ _ hi]
  constructor
  · rintro ⟨all,layout⟩
    refine ⟨⟨⟨?_,layout⟩,fun r h => ⟨pass,(all r h).2.2⟩⟩,
      fun r h => ⟨(all r h).1,(all r h).2.1⟩⟩
    intro r h
    have := (all r h).2.2
    unfold Fade.gainTicks at this
    omega
  · rintro ⟨⟨⟨_,layout⟩,all⟩,ramp⟩
    exact ⟨fun r h => ⟨(ramp r h).1,(ramp r h).2,(all r h).2⟩,layout⟩

end Panel

/-- A localized layout and its visual style for each proposed caption. -/
structure FadePanel (C T : Type) where
  panel : Panel C T
  contrast : Caption C → Contrast
  fade : Caption C → Fade

namespace FadePanel
variable (tracks : List (FadePanel C T)) (lead linger width : Nat)

/-- Render the candidate before evaluating its style, keeping its proposed timestamps. -/
def onContent {K : Type} (p : FadePanel C T) (lookup : K → C) : FadePanel K T where
  panel := p.panel.onContent lookup
  contrast r := p.contrast ⟨r.booking,lookup r.content,r.slot⟩
  fade r := p.fade ⟨r.booking,lookup r.content,r.slot⟩

theorem check_onContent {K : Type} (p : FadePanel C T) (lookup : K → C)
    (rows : List (Caption K)) (w : Nat) :
    let q := p.onContent lookup
    q.panel.checkFades q.contrast q.fade rows w =
      p.panel.checkFades p.contrast p.fade
        (rows.map fun r => ⟨r.booking,lookup r.content,r.slot⟩) w := by
  apply Bool.eq_iff_iff.mpr
  simp only [onContent,Panel.checkFades,Panel.check_onContent,Bool.and_eq_true,
    List.isEmpty_iff,Panel.fadeIssues_empty,List.forall_mem_map]
  rfl

private def allow (r : Caption C) :=
  tracks.all fun t =>
    let c := t.contrast r
    c.passes && t.panel.ticks r.content ≤ r.readableTicks c (t.fade r)

/-- Search for shared timestamps using the actual clipped ramps. -/
def retimeTogether (rows : List (Caption C)) :=
  Panel.retimeWhere lead linger (tracks.map FadePanel.panel) width (allow tracks) rows

def Fits (rows : List (Caption C)) :=
  ∀ t ∈ tracks, t.panel.checkFades t.contrast t.fade rows width

private theorem fits_iff (rows : List (Caption C)) :
    Fits tracks width rows ↔ rows.all (allow tracks) ∧
      ∀ p ∈ tracks.map FadePanel.panel, p.Fits rows width := by
  simp only [Fits,Panel.checkFades_iff,List.all_eq_true,allow,Bool.and_eq_true,
    decide_eq_true_eq,List.forall_mem_map]
  grind

theorem retimeTogether_spec (rows : List (Caption C)) :
    match retimeTogether tracks lead linger width rows with
    | none => ∀ ys, Panel.Retimed lead linger rows ys → ¬Fits tracks width ys
    | some ys => Panel.Retimed lead linger rows ys ∧ Fits tracks width ys := by
  have spec := Panel.retimeWhere_spec lead linger (tracks.map FadePanel.panel) width (allow tracks) rows
  unfold retimeTogether
  cases h : Panel.retimeWhere lead linger (tracks.map FadePanel.panel) width (allow tracks) rows <;>
    rw [h] at spec
  · exact fun ys ret fits => spec ys ret ((fits_iff ..).mp fits).1 ((fits_iff ..).mp fits).2
  · exact ⟨spec.1,(fits_iff ..).mpr spec.2⟩

/-- Return the least width up to the screen limit and a schedule readable on every track. -/
def minimumTogether (rows : List (Caption C)) (screen : Nat) :=
  Panel.minimumWhere lead linger (tracks.map FadePanel.panel) (allow tracks) rows screen

def CanSynchronize (rows : List (Caption C)) (w : Nat) :=
  ∃ ys, Panel.Retimed lead linger rows ys ∧ Fits tracks w ys

theorem minimumTogether_spec (rows : List (Caption C)) (screen : Nat) :
    match minimumTogether tracks lead linger rows screen with
    | none => ∀ w, w ≤ screen → ¬ CanSynchronize tracks lead linger rows w
    | some (w,out) => Panel.Retimed lead linger rows out ∧ Fits tracks w out ∧
        w ≤ screen ∧ ∀ k, CanSynchronize tracks lead linger rows k → w ≤ k := by
  have spec := Panel.minimumWhere_spec lead linger (tracks.map FadePanel.panel)
    (allow tracks) rows screen
  unfold minimumTogether
  cases h : Panel.minimumWhere lead linger (tracks.map FadePanel.panel) (allow tracks) rows screen <;>
    rw [h] at spec <;>
    simpa only [CanSynchronize,Panel.CanRetimeWhere,fits_iff,and_assoc] using spec

end FadePanel
end Gamelib.Caption
