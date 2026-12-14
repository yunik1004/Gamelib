import Aquarium.Puzzle
import Gamelib.Allocation
namespace Aquarium.Inventory
open Gamelib Data Puzzle

def allowed (label : String) :=
  "" :: (holders.filter (·.accepts.contains label)).map Data.Holder.id

def boards := allocations allowed (initial.map Prod.fst)
def legal (b : Board) : Bool :=
  b.map Prod.fst == initial.map Prod.fst &&
  (b.map Prod.snd).eraseDups.length == b.length &&
  b.all fun (label,pos) => (allowed label).contains pos

def reversible (b : Board) :=
  legal b && holders.all fun h =>
    let t := interact b h.id
    legal t && interact t h.id == b

def target : Board := [("label_diurnal","holder_tro_b"),("label_nocturnal","holder_tro_a"),
  ("label_feeding","holder_tro_feed"),("label_biolume","holder_dep_buffer"),
  ("label_benthic","holder_dep_drain"),("label_isolation","holder_qua_unknown")]

def localModel (zone : String) : Progress Board :=
  let hs := holders.filter fun h => h.id.startsWith zone
  let ids := (initial.filter fun p => p.2.startsWith zone).map Prod.fst
  let configs := allocations allowed ids
  progressTo configs (fun b => hs.map fun h => interact b h.id)
    (fun b => b.all fun (label,pos) => target.lookup label == some pos)

def areas := ["holder_tro_", "holder_dep_", "holder_qua_"]

def withLocks (zone : String) :=
  let m := localModel zone
  progressTo m.states (fun b => (m.next b).filter fun t =>
    b.all fun (label,pos) => target.lookup label != some pos || t.lookup label == some pos) m.goal

theorem legal_moves : boards.length = 1656 ∧ boards.all reversible = true := by native_decide

theorem local_recovery (zone : String) (hz : zone ∈ areas) (b : Board)
    (hb : b ∈ (withLocks zone).states) :
    ∃ t, PathTo (withLocks zone).next b t ∧ (withLocks zone).goal t = true := by
  have h : areas.all (fun z => (withLocks z).faults.isEmpty) = true := by native_decide
  have ok := List.all_eq_true.mp h zone hz
  exact (withLocks zone).escape ((withLocks zone).checked (by simpa using ok)) b hb
end Aquarium.Inventory
