import Gamelib.Presentation.CaptionPanel
import Gamelib.Presentation.CaptionSchedule.Timing

namespace Gamelib.Caption.Panel

variable {C T : Type} (p : Panel C T) (lead linger : Nat)

/-- Apply a panel to shared cue keys through a locale's text lookup. -/
def onContent {K : Type} (lookup : K → C) : Panel K T where
  limit := p.limit
  tokens := p.tokens ∘ lookup
  measure := p.measure
  allowed := p.allowed
  ticks := p.ticks ∘ lookup

theorem check_onContent {K : Type} (lookup : K → C) (cues : List (Caption K)) (w : Nat) :
    (p.onContent lookup).check cues w =
      p.check (cues.map fun r => ⟨r.booking,lookup r.content,r.slot⟩) w := by
  apply Bool.eq_iff_iff.mpr
  rw [check_render_iff,check_render_iff]
  simp only [List.forall_mem_map,demand,sumBy_eq,List.filter_map,List.map_map,Function.comp_def]
  rfl

end Gamelib.Caption.Panel
