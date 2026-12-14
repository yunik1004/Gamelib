import Footprints.Presentation
open Gamelib
namespace Footprints

theorem bounds (p : Progress) : p.total < 12 := by
  obtain ⟨s,⟨n,h⟩⟩ := p
  cases s <;> simp [Progress.total, rankDistance, target] <;> omega

theorem trustCap (p : Phase) : p.total ≤ 12 := by
  cases p <;> simp [Phase.total, Night.total]
  all_goals
    first
    | exact Nat.le_of_lt (bounds _)
    | rename_i n
      have h := bounds n.progress
      unfold award
      split <;> omega

theorem noDuplicate (s : State) (day : Nat) :
    (launch (launch s day).state day).signals = [] := by
  obtain ⟨phase,m,l,d,j⟩ := s
  cases phase <;> try rfl
  case wait lock n =>
    by_cases h : eligible l lock (max m day) = true <;> simp [launch,h,Nat.max_assoc]
  case finalWait lock =>
    by_cases h : eligible l lock (max m day) = true <;> simp [launch,h,Nat.max_assoc]

theorem calendar (s : State) (day : Nat) (h : s.lastResult = some s.maxSeen)
    (old : day ≤ s.maxSeen) : (launch s day).signals = [] := by
  cases he : s.phase <;> simp [launch, he, eligible, h, Nat.max_eq_left old]

theorem oneResult (s : State) (day : Nat) : (launch s day).signals.length ≤ 1 := by
  obtain ⟨phase,m,l,d,j⟩ := s
  cases phase <;> simp [launch] <;> split <;> simp

theorem confirmKeepsTotal (s : State) (n : Night) :
    (confirm s n).state.phase.total = n.total := by
  have h := advance_exact n.progress n.result
  cases e : advance n.progress n.result <;>
    simp [confirm, e, Phase.total, Night.total, totalAfter] at h ⊢ <;> exact h

theorem launchGrowth (s : State) (day : Nat) :
    s.phase.total ≤ (launch s day).state.phase.total ∧
      (launch s day).state.phase.total ≤ s.phase.total + 1 := by
  obtain ⟨phase,m,l,d,j⟩ := s
  cases phase <;> simp [launch]
  all_goals split <;> simp [Phase.total, Night.total, award] <;> split <;> omega

theorem step_spec (s : State) (a : Action) : step s a = (
  let go := fun phase => some (Change.mk { s with phase } [])
  match s.phase, a with
  | _, .launch d => some (launch s d)
  | _, .close d => some (close s d)
  | .start, .footprint => go (.prep ⟨.wary,0⟩ none)
  | .prep p _, .place x =>
    if s.journal.isEmpty && x != ⟨.box,.far⟩ then none else go (.prep p (some x))
  | .prep p _, .remove => go (.prep p none)
  | .observe n, .exitCat => some ⟨{ s with phase := .trace n }, [.traceShown n]⟩
  | .trace n, .confirmTrace => some (confirm s n)
  | .finalPrep _, .cushionInside => go (.finalPrep true)
  | .finalPrep _, .remove => go (.finalPrep false)
  | .sleeping, .clickCat => some ⟨{ s with phase := .credits }, [.credits]⟩
  | .credits, .continueViewing => go .sleeping
  | _, _ => none) := by
  obtain ⟨phase,m,l,d,j⟩ := s
  cases a <;> cases phase <;> try rfl
  all_goals simp [step,flow,onPhase,Workflow.step,Workflow.dispatch,List.findSome?,
    Effect.batch,Effect.require,moveTo,Effect.update]
  all_goals split <;> simp_all <;> grind

theorem trustStep (s : State) (a : Action) (c : Update) (h : step s a = some c) :
    s.phase.total ≤ c.state.phase.total ∧ c.state.phase.total ≤ s.phase.total + 1 := by
  cases a with
  | launch d =>
    simp [step_spec] at h
    subst c
    exact launchGrowth s d
  | close d =>
    simp [step_spec] at h
    subst c
    obtain ⟨phase,m,l,d,j⟩ := s
    cases phase <;> simp [close]
    all_goals split <;> simp_all [Phase.total]
  | _ =>
    cases e : s.phase <;> simp [step_spec,e] at h
    all_goals try obtain ⟨_,rfl⟩ := h
    all_goals try subst c
    all_goals try rw [confirmKeepsTotal]
    all_goals simp [Phase.total, Progress.total, rankDistance, target]

theorem monotone (s : State) (a : Action) (c : Update) (h : step s a = some c) :
    s.phase.total ≤ c.state.phase.total := (trustStep s a c h).1

theorem zonesValid : ledge.valid viewport := by decide
theorem sillFits : sill.contained (fun p => viewport.contains p) :=
  ledge.within zonesValid

theorem anchored (d : Distance) : sill.bounds d (anchor d) := by
  cases d <;> rfl

theorem uniqueZone (a b : Distance) (x : Pixel)
    (ha : sill.bounds a x) (hb : sill.bounds b x) : a = b :=
  ledge.unique zonesValid (by cases a <;> decide) (by cases b <;> decide) ha hb

theorem legible (r : Result) : contrastSpec.holds (marks r).content := by
  simp [contrastSpec,marks] <;> decide


theorem traceMatches (s : State) (n : Night) (h : s.phase = .observe n) :
    ∃ c, step s .exitCat = some c ∧ c.signals = [.traceShown n] ∧
      render c.state.phase = some (.clue (marks n.result)) := by
  simp [step_spec,h,render,presentation]

theorem noReplayAward (s : State) (n : Night) (d : Nat) (h : s.phase = .observe n) :
    (launch s d).signals = [] ∧ (launch s d).state.phase.total = n.total ∧
      render (launch s d).state.phase = some (.performance (scene n)) := by
  simp [launch,h,Phase.total,render,presentation]

end Footprints
