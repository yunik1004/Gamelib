import Gamelib.Core.Foundation.Lists
import Gamelib.Simulation.Dynamics.Signals
import Std.Data.HashMap
import Gamelib.Simulation.Standing

/-! Track changes by relationship key and rebuild the index from a scene log. -/

namespace Gamelib.Standing

variable {K C : Type} [DecidableEq K] [Hashable K] [DecidableEq C]

/-- Save rows may omit untouched keys. Each stored entry must have a legal
level and a history without repeated causes. -/
def WellFormed (rule : Standing C) (e : Entry C) : Prop :=
  rule.Valid e ∧ e.seen.Nodup

instance (r : Standing C) (e : Entry C) : Decidable (WellFormed r e) := by
  unfold WellFormed Valid
  infer_instance

theorem wellFormed_settle (r : Standing C) {e : Entry C} (ok : WellFormed r e)
    (scene : List C) : WellFormed r (r.settle e scene) := by
  refine ⟨r.valid_settle ok.1 scene, List.nodup_append.mpr ⟨?_,ok.2,?_⟩⟩
  · exact List.Nodup.sublist List.filter_sublist (eraseDups_nodup _)
  · intro a ha b hb same
    subst b
    exact ((Entry.mem_unseen e scene a).mp ha).2 hb

/-- A finite table with the rule's starting entry implicit for missing keys. -/
structure Index (rules : K → Standing C) where
  table : Std.HashMap K (Entry C)
  valid : ∀ k, WellFormed (rules k) (table[k]?.getD (rules k).start)

namespace Index
variable {rules : K → Standing C}

/-- Read the stored entry or the starting entry for an untouched key. -/
def read (s : Index rules) (k : K) := s.table[k]?.getD (rules k).start

/-- Start with no stored rows. Each key reads its own initial standing. -/
def empty (rules : K → Standing C) : Index rules :=
  ⟨∅,by intro k; simp [WellFormed,start,Valid,(rules k).bounds]⟩

private def store (m : Std.HashMap K (Entry C)) (next : K → Entry C) (keys : List K) :=
  keys.foldl (fun acc k => acc.insert k (next k)) m

omit [DecidableEq C] in
private theorem lookup_store (m : Std.HashMap K (Entry C)) (next : K → Entry C)
    (keys : List K) (k : K) :
    (store m next keys)[k]? = if k ∈ keys then some (next k) else m[k]? := by
  induction keys generalizing m with
  | nil => simp [store]
  | cons a l ih =>
    change (store (m.insert a (next a)) next l)[k]? = _
    rw [ih,Std.HashMap.getElem?_insert]
    simp
    grind

private def update (s : Index rules) (scene : List (K × C)) :=
  store s.table (resolve rules s.read scene).state (scene.map Prod.fst).eraseDups

private theorem lookup_update (s : Index rules) (scene : List (K × C)) (k : K) :
    (update s scene)[k]?.getD (rules k).start = (resolve rules s.read scene).state k := by
  simp only [update,lookup_store,List.mem_eraseDups]
  split
  · rfl
  · rename_i absent
    exact (untouched rules scene k (s := s.read) (s.valid k).1 absent).symm

/-- Resolve one scene and store every key it mentions, including keys whose
level stays unchanged after the new causes cancel. -/
def advance (s : Index rules) (scene : List (K × C)) : Index rules :=
  ⟨update s scene,by
    intro k
    rw [lookup_update]
    exact wellFormed_settle (rules k) (s.valid k) (causes scene k)⟩

theorem read_advance (s : Index rules) (scene : List (K × C)) :
    (s.advance scene).read = (resolve rules s.read scene).state :=
  funext (lookup_update s scene)

/-- Run scenes against an indexed state and emit the same reports as `Standing.system`. -/
def system (rules : K → Standing C) :
    System (Index rules) (List (K × C)) (K × Report C) :=
  ⟨empty rules,fun s scene => some ⟨s.advance scene,(resolve rules s.read scene).signals⟩⟩

theorem run_eq (s : Index rules) (scenes : List (List (K × C))) :
    (Standing.system rules).runFrom s.read scenes =
      ((system rules).runFrom s scenes).map fun c => ⟨c.state.read,c.signals⟩ := by
  have keep (xs : List (K × Report C)) : xs.filter (fun _ => true) = xs := by
    induction xs <;> simp_all
  have h := (system rules).runFrom_project (Standing.system rules) read id (fun _ => true)
    (by intro t a; simp [system,Standing.system,read_advance,keep]) s scenes
  simpa [keep] using h

/-- Fold only the state when rebuilding a checkpoint from a trusted scene log. -/
def rebuild (s : Index rules) (scenes : List (List (K × C))) : Index rules :=
  scenes.foldl advance s

theorem rebuild_eq (s : Index rules) (scenes : List (List (K × C))) :
    ((system rules).runFrom s scenes).map Change.state = some (s.rebuild scenes) := by
  induction scenes generalizing s with
  | nil => rfl
  | cons scene rest ih =>
    have step : (system rules).step s scene =
        some ⟨s.advance scene,(resolve rules s.read scene).signals⟩ := rfl
    have h := ih (s.advance scene)
    cases run : (system rules).runFrom (s.advance scene) rest with
    | none => simp [run] at h
    | some c => simpa [System.runFrom,step,run,rebuild] using (show c.state =
        (s.advance scene).rebuild rest from by simpa [run] using h)

end Index
end Gamelib.Standing
