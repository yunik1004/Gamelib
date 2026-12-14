import Footprints.Verification
import Footprints.Assets
open Gamelib
namespace Footprints

def night (day : Nat) (i : Item) (z : Distance) : List Action :=
  [.place ⟨i,z⟩, .close day, .launch (day+1), .exitCat, .confirmTrace]

def campaign : List Action :=
  [.footprint] ++
  night 0 .box .far ++ night 1 .water .far ++ night 2 .ball .far ++ night 3 .blanket .far ++
  night 4 .water .middle ++ night 5 .blanket .middle ++ night 6 .box .middle ++ night 7 .ball .middle ++
  night 8 .blanket .near ++ night 9 .ball .near ++ night 10 .box .near ++ night 11 .water .near

def ending : List Action :=
  campaign ++ [.cushionInside, .close 12, .launch 13, .clickCat, .continueViewing]

def reference : List Action :=
  [.footprint] ++
  night 0 .box .far ++ night 1 .box .near ++ night 2 .water .far ++ night 3 .blanket .far ++
  night 4 .water .far ++ night 5 .blanket .far ++ night 6 .box .far ++ night 7 .ball .near ++
  night 8 .blanket .middle ++ night 9 .ball .middle ++ night 10 .box .middle ++ night 11 .water .middle ++
  night 12 .blanket .near ++ night 13 .water .near ++ night 14 .ball .near ++ night 15 .box .near ++
  [.cushionInside, .close 16, .launch 17, .clickCat, .continueViewing]

def finished (s : State) : Bool :=
  match s.phase with
  | .sleeping => s.phase.total == 12
  | _ => false

abbrev Policy := Contract State Action Event
def trust (s : State) := s.phase.total
def growth : Policy := .nondecreasing "DBT-TR02" trust
def limit : Policy := .increasesByAtMost "DBT-TR02.limit" trust 1
def traceBalance : Policy :=
  (Contract.preserves "TRACE-01" trust).whenAction (fun _ a =>
    match a with | .confirmTrace => true | _ => false)
def traceEvent : Policy :=
  (Contract.emits "RT-FLOW-07" (fun e =>
    match e with | .traceShown _ => true | _ => false) 1).whenAction
    (fun _ a => match a with | .exitCat => true | _ => false)
def controls := [growth,limit,traceBalance,traceEvent]

#guard (game.monitor controls reference).isOk
#guard (game.monitor controls ending).isOk
#guard ((useItem .box).frames.map (·.atTime)) == [0,1500,7500,9000]
#guard ((posture .stay).frames.map (·.atTime)) == [0,2500,3100]

def design : Specification (Gamelib.System State Action Event) where
  intent := "다녀간 자리"
  requirements := [
    invariant (fun s => s.phase.total ≤ 12),
    objective (fun s => finished s = true)] ++ controls.map Contract.requirement

theorem endingReached : (game.replay ending).any (fun c => finished c.state) = true := by
  decide +kernel

theorem verified : design.Valid game := by
  intro rule h
  simp [design,controls] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun s _ => trustCap s.phase
  · have run := endingReached
    cases e : game.replay ending with
    | none => simp [e] at run
    | some c =>
      exact ⟨c.state, game.run_reachable .start (actions := ending) (c := c) e, by simpa [e] using run⟩

  · intro s a c h
    exact decide_eq_true (monotone s a c h)
  · intro s a c h
    exact decide_eq_true (trustStep s a c h).2
  · intro s a c h
    change step s a = some c at h
    cases a <;> simp [traceBalance, Contract.whenAction, Contract.preserves, Contract.compareBy,trust]
    apply decide_eq_true
    cases e : s.phase <;> simp [step_spec,e] at h
    subst c
    rw [confirmKeepsTotal]
    rfl
  · intro s a c h
    change step s a = some c at h
    cases a <;> simp [traceEvent, Contract.whenAction, Contract.emits]
    cases e : s.phase <;> simp [step_spec,e] at h
    subst c
    rfl

theorem checkedReplay (actions : List Action) (out : Update) :
    game.monitor controls actions = .ok out ↔ game.replay actions = some out := by
  constructor
  · exact game.monitored_run controls
  · apply game.monitor_complete controls
    intro rule hr
    apply verified rule.requirement
    exact List.mem_append_right _ (List.mem_map.mpr ⟨rule,hr,rfl⟩)

theorem referenceReached : (game.replay reference).any (fun c =>
    finished c.state && c.state.lastResult == some 17 && c.state.journal.length == 16 &&
    (c.state.journal.filter (fun n => n.result == .trust)).length == 12) = true := by
  decide +kernel

def summary (script : List Action) :=
  (game.replay script).map fun c =>
    (c.state.phase.total, c.state.journal.length, c.state.lastResult,
     c.state.journal.reverse.map (·.result))

def first : List Action := [.footprint, .place ⟨.box,.far⟩, .close 0]
def recorded := first ++ [.launch 1, .exitCat, .confirmTrace]

#guard (game.replay [.footprint,.place ⟨.water,.near⟩]).isNone
#guard (game.replay [.footprint,.cushionInside]).isNone
#guard (game.replay (first ++ [.confirmTrace])).isNone
#guard summary (first ++ [.launch 0]) == some (0,0,none,[])
#guard summary (first ++ [.launch 90,.launch 90,.launch 91]) == some (1,0,some 90,[])
#guard summary (recorded ++ [.place ⟨.water,.far⟩,.close 0,.launch 0,.launch 1]) ==
  some (1,1,some 1,[.trust])
#guard summary (recorded ++ night 1 .box .near) == some (1,2,some 2,[.trust,.tooClose])
#guard summary (recorded ++ night 1 .box .far) == some (1,2,some 2,[.trust,.wrongItem])
#guard (game.replay (recorded ++ night 1 .box .far)).bind (·.state.known .dry) == some .water
#guard (game.replay (recorded ++ night 1 .box .near)).bind (·.state.known .dry) == none
#guard (game.replay (first ++ [.launch 1])).bind (·.state.known .rain) == none
#guard judge .mild .stay ⟨.ball,.middle⟩ == .tooFar
#guard judge .rain .watch ⟨.water,.far⟩ == .wrongItem
#guard (game.replay (campaign ++ [.close 12,.launch 13,.clickCat])).isNone
#guard (game.replay (campaign ++ [.cushionInside,.close 12,.launch 12,.clickCat])).isNone
#guard slider 1517 == 0 && slider 1518 == 5 && slider 1800 == 100
#guard (pointer.resolve (.prep ⟨.watch,0⟩ none) ⟨(),.drag .water,(1680,720)⟩).isNone

#eval summary reference
end Footprints

namespace Footprints
def tutorial : Context := { state := { phase := .prep ⟨.wary,0⟩ none } }
def afterFirst : Context := { state := {
  phase := .prep ⟨.wary,1⟩ none
  journal := [⟨⟨.wary,0⟩,⟨.box,.far⟩,.rain⟩] } }

#guard playfield.valid && toolbar.valid
#guard (drag tutorial (130,950) (1536,720)).isNone
#guard (drag tutorial (260,900) (1536,720)).isSome
#guard (drag tutorial (260,900) (1248,720)).isNone
#guard toolbar.conflicts afterFirst == [(.shelf .water,.journal)]
#guard (dragPanel.conflicts afterFirst).isEmpty && (clickPanel.conflicts afterFirst).isEmpty
#guard (navigate afterFirst (130,950)).bind Context.page == some 0
#guard match drag afterFirst (130,950) (1104,648) with
  | some ⟨{ phase := .prep _ (some ⟨.water,.middle⟩), .. },_⟩ => true
  | _ => false
#guard (drag { afterFirst with page := some 0 } (130,950) (1104,648)).isNone
#guard (navigate { afterFirst with page := some 0 } (1500,920)).isNone
#guard (game.replay reference).any fun out =>
  let c : Context := ⟨out.state,some 1⟩
  (navigate c (1500,920)).bind Context.page == some 2 &&
  (navigate c (1010,920)).bind Context.page == some 0

#guard !artDirection (catalog.filter (·.asset.id != .ear))
#guard !artDirection (catalog.map fun p =>
  if p.asset.id == .eyes then { p with asset.content := .eyes .cream } else p)
#guard (flow.dispatch tutorial.state (.place ⟨.water,.near⟩)).map Prod.fst == some "PLACEMENT-01"
#guard (flow.step tutorial.state .clickCat).isNone
end Footprints
