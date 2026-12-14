import Aquarium.Puzzle
import Aquarium.World
import Gamelib.Progress

namespace Aquarium
open Gamelib

inductive Ending where
  | together | alone
  deriving DecidableEq, Repr

inductive Choice where
  | jelly | deep | quarantine
  deriving DecidableEq, Repr

structure Bond where
  jelly : Option Bool := none
  deep : Option Bool := none
  quarantine : Option Bool := none
  deriving DecidableEq, Repr

def Bond.choose (b : Bond) (c : Choice) (help : Bool) : Bond :=
  match c with
  | .jelly => { b with jelly := b.jelly.or (some help) }
  | .deep => { b with deep := b.deep.or (some help) }
  | .quarantine => { b with quarantine := b.quarantine.or (some help) }

theorem choice_once (b : Bond) (c : Choice) (x y : Bool) :
    (b.choose c x).choose c y = b.choose c x := by
  cases b with
  | mk j d q => cases c <;> cases j <;> cases d <;> cases q <;> rfl

def Bond.trust (b : Bond) := [b.jelly,b.deep,b.quarantine].count (some true)
theorem trust_bound (b : Bond) : b.trust ≤ 3 :=
  List.count_le_length

def Bond.finish (b : Bond) (goBack : Bool) : Ending :=
  if goBack && b.trust ≥ 2 then .together else .alone

theorem together_iff (b : Bond) (goBack : Bool) :
    b.finish goBack = .together ↔ goBack = true ∧ b.trust ≥ 2 := by
  simp [Bond.finish]

/-- Each task represents successful performance of a local interaction.
    The order fixes one route through optional investigations. -/
inductive Task where
  | enter (zone : String)
  | watch (scene : String)
  | find (clue : String)
  | solve (puzzle : String) (needs : List String)
  | choose (which : Choice)
  | chase (id : String) (needs : List String)
  | activate (id : String) (needs : List String)
  | exit
  deriving Repr

def relays := ["device_filter","device_dimmer","device_pump","device_shutter"]

def route : List Task := [
  .enter "zone_lobby", .watch "scene_opening", .find "save_keychain",
  .find "clue_lobby_map", .find "clue_lobby_tank",
  .solve "puz_lobby_map" ["save_keychain","clue_lobby_map","clue_lobby_tank"],
  .watch "scene_shift", .watch "scene_name_tank", .watch "scene_first_safe",
  .enter "zone_tropical", .watch "scene_tropical_entry", .watch "scene_meet",
  .find "clue_feed_tape", .find "clue_eel_reflect", .find "clue_exit_red",
  .solve "puz_feed_chart" ["clue_feed_tape"],
  .solve "puz_daynight_label" ["clue_feed_tape","clue_eel_reflect"],
  .solve "puz_filter_coop" ["puz_feed_chart","scene_meet"],
  .activate "device_filter" ["puz_filter_coop"], .chase "chase_eel" ["device_filter"],
  .enter "zone_jelly", .watch "scene_jelly_entry", .find "clue_jelly_cycle",
  .solve "puz_light_cycle" ["clue_jelly_cycle"], .find "clue_jelly_light",
  .solve "puz_jelly_lure" ["clue_jelly_light","puz_light_cycle"], .find "clue_dark_route",
  .watch "scene_choice_jelly", .choose .jelly, .solve "puz_generator_coop" ["puz_jelly_lure"],
  .activate "device_dimmer" ["puz_generator_coop"], .chase "chase_jelly" ["device_dimmer"],
  .watch "scene_safe_jelly", .enter "zone_deep", .find "clue_benthic_drain",
  .find "clue_crab_holder", .watch "scene_label_reveal", .find "clue_glow_wrong",
  .solve "puz_biolume_label" ["clue_benthic_drain","clue_glow_wrong"],
  .solve "puz_benthic_label" ["clue_benthic_drain","clue_crab_holder"],
  .watch "scene_choice_deep", .choose .deep,
  .chase "chase_crab" ["puz_biolume_label","puz_benthic_label"],
  .solve "puz_drain_pump" ["chase_crab"], .activate "device_pump" ["puz_drain_pump"],
  .watch "scene_safe_deep", .enter "zone_quarantine", .find "clue_import_log",
  .solve "puz_import_record" ["clue_import_log"], .watch "scene_camera_truth",
  .solve "puz_isolation_label" ["puz_import_record","clue_glow_wrong"],
  .find "clue_valve_pair", .solve "puz_shutter" ["puz_isolation_label","clue_valve_pair"],
  .watch "scene_choice_quarantine", .choose .quarantine, .solve "puz_valves" ["puz_isolation_label"],
  .activate "device_shutter" ["puz_valves"], .watch "scene_safe_quarantine",
  .enter "zone_grandtank", .watch "scene_grand_entry", .find "clue_grand_route",
  .watch "scene_broadcast_names", .chase "chase_shark" relays,
  .activate "device_controller" ("chase_shark" :: relays),
  .watch "scene_control_broadcast", .watch "scene_final_label", .exit]

def Task.fact : Task → String
  | .enter x | .find x | .watch x | .solve x _ | .chase x _ | .activate x _ => x
  | .choose .jelly => "choice_jelly"
  | .choose .deep => "choice_deep"
  | .choose .quarantine => "choice_quarantine"
  | .exit => "choice_final"

def Task.needs : Task → List String
  | .solve _ xs | .activate _ xs | .chase _ xs => xs
  | .exit => ["scene_final_label","device_controller"]
  | _ => []

structure State where
  index : Nat := 0
  bond : Bond := {}
  failed : Bool := false
  ending : Option Ending := none
  deriving DecidableEq, Repr

def start : State := {}

def advance (s : State) : List State :=
  match route[s.index]? with
  | none => []
  | some task =>
    let known := (route.take s.index).map Task.fact
    let feasible := match task with
      | .enter "zone_lobby" => s.index == 0
      | .enter "zone_tropical" => World.exitUsable known "door_lob_tropical"
      | .enter "zone_jelly" => World.exitUsable known "door_tro_jelly"
      | .enter "zone_deep" => World.exitUsable known "door_jel_deep"
      | .enter "zone_quarantine" => World.exitUsable known "door_dep_quarantine"
      | .enter "zone_grandtank" => World.exitUsable known "door_qua_grand"
      | .enter _ => false
      | .exit => World.exitUsable known "door_gra_exit"
      | .solve p _ => Puzzle.solvable p
      | .chase id _ => Data.tracks.any fun t => t.chase == id && t.id.startsWith "route_" && World.validTrack t &&
          Data.anchors.any fun a => a.detail == id && t.steps.all (World.allowed (id :: known) a.zone)
      | _ => true
    if !feasible || !task.needs.all known.contains then [] else
    let n := {s with index := s.index+1}
    match task with
    | .choose c => [false,true].map fun h => {n with bond := s.bond.choose c h}
    | .exit => [false,true].map fun r => {n with ending := some (s.bond.finish r)}
    | _ => [n]

def next (s : State) : List State :=
  if s.failed then [{s with failed := false}]
  else match route[s.index]? with
  | some (.chase ..) => {s with failed := true} :: advance s
  | some (.solve ..) => s :: advance s
  | _ => advance s

def layers : Nat → List State → List State
  | 0, ss => ss
  | n+1, ss => ss ++ layers n (ss.flatMap advance).eraseDups

def checkpoints := layers route.length [start]
def states := checkpoints ++ checkpoints.filterMap fun s =>
  match route[s.index]? with
  | some (.chase ..) => some {s with failed := true}
  | _ => none

def story : Progress State :=
  ⟨states, next, (·.ending.isSome), fun s => (route.length - s.index)*2 + s.failed.toNat⟩

def SoftlockFree := story.SoftlockFree start
theorem no_softlock : SoftlockFree :=
  story.safe (story.checked (by native_decide)) (by native_decide)

/-- Keep the whole trace to check actual edges rather than trusting the enumerator. -/
def follow (preferHelp : Bool) : Nat → State → List State
  | 0, _ => []
  | n+1, s =>
    let candidates := advance s
    match (if preferHelp then candidates.getLast? else candidates.head?) with
    | none => []
    | some t => t :: follow preferHelp n t

def Reaches (e : Ending) := ∃ s, PathTo next start s ∧ s.ending = some e
def Completable := Reaches .together ∧ Reaches .alone

def checkTrace (e : Ending) (s : State) : List State → Bool
  | [] => s.ending == some e
  | t::ts => (next s).contains t && checkTrace e t ts

theorem trace_sound (e : Ending) (s : State) (xs : List State)
    (h : checkTrace e s xs = true) : ∃ t, PathTo next s t ∧ t.ending = some e := by
  induction xs generalizing s with
  | nil => exact ⟨s, .here _, by simpa [checkTrace] using h⟩
  | cons t ts ih =>
    simp [checkTrace] at h
    obtain ⟨u,p,q⟩ := ih t h.2
    exact ⟨u,.step h.1 p,q⟩

theorem game_is_completable : Completable :=
  ⟨trace_sound .together start (follow true route.length start) (by native_decide),
   trace_sound .alone start (follow false route.length start) (by native_decide)⟩

def facts := route.map Task.fact ++ ["scene_end_alone","scene_end_together"]
#guard (Data.puzzles ++ Data.scenes ++ Data.chases ++ Data.devices ++ Data.zones ++
  Data.choices).all fun x => facts.count x == 1
#guard facts.Nodup
end Aquarium
