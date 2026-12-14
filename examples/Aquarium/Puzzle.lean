import Aquarium.Data
namespace Aquarium.Puzzle
open Data

/-- Label positions are keyed by label, with the empty slot name denoting the hand. -/
abbrev Board := List (String × String)
def initial : Board := holders.filterMap fun h =>
  if h.initial.isEmpty then none else some (h.initial,h.id)

def atSlot (b : Board) (slot : String) := (b.find? (·.2 == slot)).map Prod.fst

def interact (b : Board) (slot : String) : Board :=
  match holders.find? (·.id == slot) with
  | none => b
  | some h =>
    let allowed := match atSlot b "", atSlot b slot with
      | none, some _ => true
      | some label, none => h.accepts.contains label
      | _, _ => false
    if allowed then b.map fun (id,pos) =>
      (id,if pos == slot then "" else if pos == "" then slot else pos)
    else b

theorem conserve (b : Board) (slot : String) :
    (interact b slot).map Prod.fst = b.map Prod.fst := by
  unfold interact
  split
  · rfl
  · split <;> simp [List.map_map,Function.comp_def]
    all_goals split <;> simp [List.map_map,Function.comp_def]

def run (slots : List String) := slots.foldl interact initial
def swap := run ["holder_tro_a","holder_tro_buffer","holder_tro_b","holder_tro_a",
  "holder_tro_buffer","holder_tro_b"]
def wrongGlow := run ["holder_dep_a","holder_dep_b"]
def removeGlow := ["holder_dep_b","holder_dep_buffer"].foldl interact wrongGlow

inductive Side where | left | right
  deriving DecidableEq

inductive RecordEvent where | arrival | absorption | copy
  deriving DecidableEq

inductive Answer where
  | map (east : Bool)
  | chart (b : Board)
  | dayNight (b : Board)
  | coop (jiwooHolding harinConfirm pathClear : Bool)
  | cycle (lit predictedDark : Side)
  | lure (light passage : Side) (settled : Bool)
  | glow (b : Board) (reveal : Bool)
  | drain (b : Board)
  | pump (crabEscaped : Bool)
  | log (events : List RecordEvent)
  | isolation (b : Board)
  | shutter (eel : Option Side) (closed : Side) (rightOpen : Bool)

def correct (id : String) (answer : Answer) : Bool :=
  match id,answer with
  | "puz_lobby_map", .map east => east
  | "puz_feed_chart", .chart b => b.lookup "label_feeding" == some "holder_tro_feed"
  | "puz_daynight_label", .dayNight b => b.lookup "label_diurnal" == some "holder_tro_b" &&
      b.lookup "label_nocturnal" == some "holder_tro_a"
  | "puz_filter_coop", .coop j h clear
  | "puz_generator_coop", .coop j h clear
  | "puz_valves", .coop j h clear => j && h && clear
  | "puz_light_cycle", .cycle lit dark => lit == dark
  | "puz_jelly_lure", .lure light path arrived => light != path && arrived
  | "puz_biolume_label", .glow b seen => seen && b.lookup "label_biolume" == some "holder_dep_buffer"
  | "puz_benthic_label", .drain b => b.lookup "label_benthic" == some "holder_dep_drain"
  | "puz_drain_pump", .pump escaped => escaped
  | "puz_import_record", .log events => events == [.arrival,.absorption,.copy]
  | "puz_isolation_label", .isolation b => b.lookup "label_isolation" == some "holder_qua_unknown"
  | "puz_shutter", .shutter eel closed opened => eel == some .left && closed == .left && opened
  | _,_ => false

def solutions : List (String × Answer) := [
  ("puz_lobby_map",.map true),
  ("puz_feed_chart",.chart (run ["holder_tro_feed_source","holder_tro_feed"])),
  ("puz_daynight_label",.dayNight swap),
  ("puz_filter_coop",.coop true true true),
  ("puz_light_cycle",.cycle .left .left),
  ("puz_jelly_lure",.lure .right .left true),
  ("puz_generator_coop",.coop true true true),
  ("puz_biolume_label",.glow removeGlow (wrongGlow.lookup "label_biolume" == some "holder_dep_b")),
  ("puz_benthic_label",.drain (run ["holder_dep_b_source","holder_dep_drain"])),
  ("puz_drain_pump",.pump true),
  ("puz_import_record",.log [.arrival,.absorption,.copy]),
  ("puz_isolation_label",.isolation (run ["holder_qua_buffer","holder_qua_unknown"])),
  ("puz_shutter",.shutter (some .left) .left true),
  ("puz_valves",.coop true true true)]

def solvable (id : String) := (solutions.lookup id).any (correct id)
theorem solutions_checked : puzzles.all solvable = true := by native_decide

#guard holders.all fun h => (placements.map Point.id).contains h.placement &&
  h.accepts.all labels.contains
#guard labels.all fun id => (initial.map Prod.fst).count id == 1
#guard run ["holder_tro_a","holder_tro_b"] == run ["holder_tro_a"]
#guard !correct "puz_daynight_label" (.dayNight initial)
#guard !correct "puz_filter_coop" (.coop true true false)
#guard !correct "puz_light_cycle" (.cycle .left .right)
#guard !correct "puz_jelly_lure" (.lure .left .left true)
#guard !correct "puz_biolume_label" (.glow removeGlow false)
#guard !correct "puz_drain_pump" (.pump false)
#guard !correct "puz_import_record" (.log [.arrival,.copy,.absorption])
#guard !correct "puz_shutter" (.shutter none .left true)
end Aquarium.Puzzle
