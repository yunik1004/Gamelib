import Gamelib.Verification.Branch
import Gamelib.Presentation.Lifecycle
import Gamelib.Verification.FlowRoute
import Gamelib.Verification.Search

namespace GamelibTest.Lifecycle
open Gamelib
private def model : Assembly Nat Nat (Visual Unit Nat Nat) :=
  [⟨⟨0,"",⟨(),1,2⟩⟩,[⟨5,1⟩]⟩,⟨⟨1,"",⟨(),3,4⟩⟩,[]⟩]
#guard model.appearance 0 [5] 3 4
#guard !model.appearance 0 [5] 3 2
#guard !model.appearance 0 [6] 3 4

inductive Channel where
  | music | particles | animation
  deriving DecidableEq
private def showScene : Presentation Bool Unit Channel Nat where
  catalog := ⟨[(0,[.music]),(1,[.particles]),(2,[.animation]),(3,[.music])]⟩
  active := fun s => if s then [⟨.music,3⟩] else [⟨.music,0⟩,⟨.particles,1⟩]
  cues := fun s _ t => if s != t then [⟨.animation,2⟩] else []
private def events : List (Playback Channel Nat) :=
  [.stop ⟨.music,0⟩,.stop ⟨.particles,1⟩,.start ⟨.music,3⟩,.once ⟨.animation,2⟩]
private def rule := showScene.contract "exit"
#guard rule.test false () ⟨true,events⟩
#guard !rule.test false () ⟨true,events.tail⟩
#guard !rule.test false () ⟨true,events.dropLast⟩
#guard rule.test true () ⟨true,[]⟩
#guard !({ showScene with catalog := ⟨[]⟩ } : Presentation Bool Unit Channel Nat).ready false () true
private def edges : Transitions Bool Unit := [⟨true,(),true⟩,⟨true,(),false⟩]
#guard (showScene.missingCues edges (fun _ => [.animation])).map Prod.snd == [[.animation]]
#guard (showScene.missingCues edges (fun e =>
  if e.source == e.target then [] else [.animation])).isEmpty
private def bad : Gamelib.System Bool Unit (Playback Channel Nat) :=
  ⟨false,fun _ _ => some ⟨true,events.tail⟩⟩
#guard (bad.breach [()] 1 [rule]).map (fun (xs,f) => (xs,f.violations)) == some ([()],["exit"])

private def music : Track Channel Nat := ⟨.music,0⟩
private def dust : Track Channel Nat := ⟨.particles,1⟩
private def theme : Track Channel Nat := ⟨.music,3⟩
private def checkLog := @Playback.audit Channel Nat _ _
#guard checkLog [music,dust] [theme] events == none
#guard checkLog [music,dust] [theme] events.reverse == none
#guard !rule.test false () ⟨true,events.reverse⟩
#guard checkLog [music,dust] [dust,music] [.once music] == none
#guard checkLog [music,music] [] [] == some .duplicateInitial
#guard checkLog [] [music,music] [] == some .duplicateTarget
#guard checkLog [] [] [.once music,.start music,.start music] == some (.alreadyActive 3 music)
#guard checkLog [music] [] [.stop music,.stop music] == some (.inactive 2 music)
#guard checkLog [music,dust] [theme] [.stop dust] == some (.mismatch [theme] [music])
#guard checkLog [music,dust] [theme] events.tail == some (.mismatch [] [music])
#guard checkLog [music,dust] [theme] events.dropLast == none
#guard checkLog [] [] (events ++ events) == some (.inactive 1 music)

private def toggle : Gamelib.System Bool Unit (Playback Channel Nat) :=
  ⟨false,fun s a => some ⟨!s,showScene.expected s a (!s)⟩⟩
private theorem valid : rule.requirement.holds toggle := by
  intro s a out h
  simp [toggle] at h
  subst out
  cases s <;> rfl

example {xs : List Unit} {out : Change Bool (Playback Channel Nat)}
    (h : toggle.replay xs = some out) :
    checkLog [music,dust] (showScene.active out.state) out.signals = none :=
  showScene.contract_replay toggle (label := "exit") valid (by decide) h

#guard match toggle.monitor [rule] [(),(),()] with
  | .ok out => out.signals.length == 12 && (checkLog [music,dust] [theme] out.signals).isNone
  | .error _ => false

private def voices (x : Track Channel Nat) : Nat := if x.channel == .music then 1 else 0
private def peakAt (xs : List (Track Channel Nat)) (log : List (Playback Channel Nat)) :=
  (Playback.peak voices xs log).toOption

#guard peakAt [] [] == some ⟨0,0⟩
#guard peakAt [music,dust] events == some ⟨0,1⟩
#guard peakAt [music,dust] events.reverse == some ⟨2,2⟩
#guard peakAt [music] [.once music,.once theme] == some ⟨1,2⟩
#guard peakAt [music] [.stop music,.once theme] == some ⟨0,1⟩
#guard peakAt [music,music] [] == none
#guard match Playback.peak voices [music] [.once theme,.stop dust] with
  | .error (.inactive 2 x) => x == dust
  | _ => false

-- Both actions return to the same scene, but only one overlaps the music.
private def musicScene : Presentation Bool Bool Channel Nat :=
  ⟨showScene.catalog,showScene.active,fun _ _ _ => []⟩

private def crossfade : Gamelib.System Bool Bool (Playback Channel Nat) where
  initial := false
  step _ overlap := some ⟨false,if overlap then [.start theme,.stop theme] else []⟩

#guard crossfade.stepPeak (musicScene.stateLoad voices false) (musicScene.stepLoad voices) [false,true] 0 ==
  .throughLimit (.valid 1) []
#guard crossfade.stepPeak (musicScene.stateLoad voices false) (musicScene.stepLoad voices) [false,true] 1 ==
  .exact (.valid 2) [true]
#guard crossfade.stepPeak (musicScene.stateLoad voices false) (musicScene.stepLoad voices) [false] 1 ==
  .exact (.valid 1) []
#guard bad.stepPeak (.valid 1) (showScene.stepLoad voices) [()] 3 == .exact .invalid [()]
#guard Playback.load voices [music] [theme] [] == .invalid
#guard Playback.load voices [music,music] [music,music] [] == .invalid
#guard Playback.load voices [music] [music] [.once theme] == .valid 2

#guard match musicScene.explainLoad crossfade voices [false,true] with
  | some (.ok snap) => snap == ⟨⟨1,2⟩,[theme,music,dust],some (.start theme)⟩
  | _ => false
#guard match showScene.explainLoad toggle voices [] with
  | some (.ok snap) => snap == ⟨⟨0,1⟩,[music,dust],none⟩
  | _ => false
#guard match showScene.explainLoad bad voices [()] with
  | some (.error issue) => issue == .mismatch [] [music]
  | _ => false
#guard match Playback.explain voices [music] [music] [.once music,.once theme] with
  | .ok snap => snap == ⟨⟨1,2⟩,[music],some (.once music)⟩
  | _ => false
#guard match Playback.explain voices [music] [music] [.once theme,.start music] with
  | .error issue => issue == .alreadyActive 2 music
  | _ => false

example {path : List Bool} {value : Playback.Load}
    (h : crossfade.StepScore (musicScene.stateLoad voices false)
      (musicScene.stepLoad voices) [true,false] value path) :
    (musicScene.explainLoad crossfade voices path).map Playback.summary = some value := by
  rw [Presentation.explainLoad_summary]
  exact ((crossfade.stepScore_iff_inspectLast _ _ _ _ _).mp h).2

private def needs : Edge Bool Unit → List Channel :=
  fun _ => [.animation,.particles,.animation]
private def press : Gamelib.System Bool Unit (Playback Channel Nat) :=
  ⟨false, fun s _ => some ⟨true, if s then [.start ⟨.particles,1⟩, .once ⟨.animation,1⟩]
    else [.once ⟨.particles,1⟩, .once ⟨.animation,2⟩]⟩⟩

#guard press.findStepIssues (showScene.playbackGaps needs) [()] 1 == .cutoff
#guard press.findStepIssues (showScene.playbackGaps needs) [()] 2 == .found [(),()]
#guard press.findStepIssues (showScene.playbackGaps needs) [] 5 == .unreachable
#guard press.inspectLast [] (showScene.playbackGaps needs) [] == some []
#guard press.inspectLast [] (showScene.playbackGaps needs) [()] == some []
#guard press.inspectLast [] (showScene.playbackGaps needs) [(),()] ==
  some [.animation,.particles]
#guard press.findStepIssues (showScene.plannedGaps needs) [()] 1 == .found [()]
#guard press.inspectLast [] (showScene.plannedGaps needs) [()] == some [.particles]

#guard press.stepReports (showScene.playbackGaps needs) [] == []
#guard press.stepReports (showScene.playbackGaps needs) [()] == []
#guard press.stepReports (showScene.playbackGaps needs) [(),(),()] ==
  [.issues 1 () [.animation,.particles], .issues 2 () [.animation,.particles]]

example {path : List Unit} (short : path.length ≤ 1)
    {out : Change Bool (Playback Channel Nat)} (run : press.replay path = some out) :
    press.stepReports (showScene.playbackGaps needs) path = [] := by
  apply press.findStepIssues_reports (showScene.playbackGaps needs)
    (actions := [()]) (limit := 2) _ (by simp) run
  rw [show press.findStepIssues (showScene.playbackGaps needs) [()] 2 =
    .found [(),()] by native_decide]
  exact Nat.lt_succ_of_le short

-- A rejected input ends the log even when later actions would be enabled.
private def pad : Gamelib.System Nat Bool Unit :=
  ⟨0,fun n ok => if ok then some ⟨n+1,[]⟩ else none⟩
private def absent (n : Nat) (_ : Bool) (_ : Change Nat Unit) :=
  if n == 1 then ["sound","sound"] else []

#guard (pad.stepReports (fun _ _ _ => [1,1,2]) [true,false,true]).map
  (Gamelib.System.StepReport.map Nat.succ) == [.issues 0 true [2,2,3],.rejected 1 false]
#guard pad.stepReports absent [false,true,true] == [.rejected 0 false]
#guard pad.stepReports absent [true,true,true,false,true] ==
  [.issues 1 true ["sound","sound"], .rejected 3 false]
#guard pad.stepReports absent (List.replicate 50000 true) ==
  [.issues 1 true ["sound","sound"]]

private def ambiguous : Catalog Nat Channel := ⟨[(1,[.animation]),(1,[.animation])]⟩
#guard ambiguous.missingChannels [.animation] [⟨.animation,1⟩] == [.animation]
#guard showScene.catalog.missingChannels [.animation] [⟨.animation,4⟩,⟨.animation,2⟩] == []

-- The second row is shadowed and the third cannot be reached from the start.
private def rows : Transitions Bool Unit := [⟨true,(),true⟩,⟨true,(),false⟩,⟨false,(),true⟩]
private def changed : Edge Bool Unit → List Channel :=
  fun e => if e.source == e.target then [] else [.particles]
#guard (showScene.missingCues rows changed).length == 2
#guard (rows.system true).findStepIssues (showScene.plannedGaps changed) [()] 1 == .unreachable
#guard (rows.system true).findStepIssues (showScene.plannedGaps needs) [()] 1 == .found [()]
#guard (Transitions.system ([] : Transitions Bool Unit) true).inspectLast []
  (showScene.plannedGaps needs) [()] == none

example {s : Bool} (r : (rows.system true).Reachable s) {out : Change Bool Unit}
    (step : (rows.system true).step s () = some out) :
    showScene.plannedGaps changed s () out = [] :=
  (rows.system true).findStepIssues_clear (showScene.plannedGaps changed)
    (actions := [()]) (limit := 1) (by native_decide) (by simp) r step

#guard showScene.issues false () ⟨true,events⟩ == []
#guard showScene.issues false () ⟨true,events.tail⟩ ==
  [.command ⟨0,some (.stop music),some (.stop dust)⟩]
#guard showScene.issues false () ⟨true,events.dropLast⟩ ==
  [.command ⟨3,some (.once ⟨.animation,2⟩),none⟩]
#guard showScene.issues false () ⟨true,events ++ [.once ⟨.animation,2⟩]⟩ ==
  [.command ⟨4,none,some (.once ⟨.animation,2⟩)⟩]
#guard bad.findStepIssues showScene.issues [()] 1 == .found [()]
#guard bad.inspectLast [] showScene.issues [()] ==
  some [.command ⟨0,some (.stop music),some (.stop dust)⟩]

private def broken : Presentation Bool Unit Channel Nat where
  catalog := ⟨[(0,[.music]),(1,[.music]),(2,[.animation]),(2,[.animation])]⟩
  active := fun s => if s then [theme,theme] else [music,dust,dust,music]
  cues := fun _ _ _ => [⟨.animation,2⟩]

-- The commands agree with the design, but the design itself violates the contract.
#guard broken.issues false () ⟨true,broken.expected false () true⟩ ==
  [.duplicate .before music, .duplicate .after theme,
   .binding .before dust .wrongChannel, .binding .before dust .wrongChannel,
   .binding .after theme .missing, .binding .after theme .missing,
   .binding .cue ⟨.animation,2⟩ .ambiguous]

private def sound : Presentation Bool Unit Channel Nat :=
  { showScene with active := fun _ => [], cues := fun _ _ _ => [music] }
#guard sound.playbackGaps (fun _ => [.music]) false () ⟨true,[.once theme]⟩ == []
#guard sound.issues false () ⟨true,[.once theme]⟩ ==
  [.command ⟨0,some (.once music),some (.once theme)⟩]

-- The same prepared checks handle both valid and invalid transitions.
private def indexed := showScene.prepare
#guard indexed.ready false () true
#guard indexed.issues false () ⟨true,events⟩ == []
#guard (indexed.contract "exit").test false () ⟨true,events⟩
#guard !(indexed.contract "exit").test false () ⟨true,events.tail⟩
#guard press.findStepIssues (indexed.playbackGaps needs) [()] 2 == .found [(),()]
#guard press.inspectLast [] (indexed.plannedGaps needs) [()] == some [.particles]
#guard (indexed.missingCues edges needs).map Prod.snd == [[.animation,.particles],[.particles]]
#guard !broken.prepare.ready false () true
#guard broken.prepare.issues false () ⟨true,events⟩ == broken.issues false () ⟨true,events⟩
#guard broken.prepare.playbackGaps needs false () ⟨true,events⟩ == [.animation,.particles]
#guard ({showScene with catalog := ⟨[]⟩} : Presentation Bool Unit Channel Nat).prepare.issues
  true () ⟨true,[]⟩ == [.binding .before theme .missing,.binding .after theme .missing]

example (p : Presentation Bool Unit Channel Nat) (label : String) :
    p.prepare.contract label = p.contract label := by
  rw [Presentation.prepare_eq]
  rfl

end GamelibTest.Lifecycle
