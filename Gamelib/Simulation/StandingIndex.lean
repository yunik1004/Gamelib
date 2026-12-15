import Std.Data.HashMap
import Gamelib.Simulation.Standing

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

def read (s : Index rules) (k : K) := s.table[k]?.getD (rules k).start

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

def advance (s : Index rules) (scene : List (K × C)) : Index rules :=
  ⟨update s scene,by
    intro k
    rw [lookup_update]
    exact wellFormed_settle (rules k) (s.valid k) (causes scene k)⟩

theorem read_advance (s : Index rules) (scene : List (K × C)) :
    (s.advance scene).read = (resolve rules s.read scene).state :=
  funext (lookup_update s scene)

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

def save (s : Index rules) := s.table.toList

def Accepts (rules : K → Standing C) (rows : List (K × Entry C)) : Prop :=
  (rows.map Prod.fst).Nodup ∧ ∀ p ∈ rows, WellFormed (rules p.1) p.2

instance (rules : K → Standing C) (rows : List (K × Entry C)) :
    Decidable (Accepts rules rows) := by
  unfold Accepts
  infer_instance

omit [DecidableEq C] in
private theorem lookup_row {rows : List (K × Entry C)} (ok : Accepts rules rows)
    {k : K} {e : Entry C} (mem : (k,e) ∈ rows) :
    (Std.HashMap.ofList rows)[k]? = some e := by
  apply Std.HashMap.getElem?_ofList_of_mem (by simp : (k == k) = true) _ mem
  have h := ok.1
  simp only [List.Nodup,List.pairwise_map] at h
  simpa using h

omit [DecidableEq C] in
private theorem absent_row {rows : List (K × Entry C)} {k : K}
    (absent : k ∉ rows.map Prod.fst) : (Std.HashMap.ofList rows)[k]? = none :=
  Std.HashMap.getElem?_ofList_of_contains_eq_false (by simpa using absent)

private def build (rows : List (K × Entry C)) (ok : Accepts rules rows) : Index rules :=
  ⟨Std.HashMap.ofList rows,by
    intro k
    by_cases h : k ∈ rows.map Prod.fst
    · obtain ⟨⟨a,e⟩,mem,rfl⟩ := List.mem_map.mp h
      rw [lookup_row ok mem]
      exact ok.2 _ mem
    · rw [absent_row h]
      exact ⟨(rules k).bounds,by simp [start]⟩⟩

/-- Reject ambiguous rows, invalid levels and duplicate history IDs. -/
def load? (rules : K → Standing C) (rows : List (K × Entry C)) : Option (Index rules) :=
  if ok : Accepts rules rows then some (build rows ok) else none

theorem load_iff (rules : K → Standing C) (rows : List (K × Entry C)) :
    (load? rules rows).isSome ↔ Accepts rules rows := by
  simp [load?]

omit [DecidableEq C] in
theorem accepts_save (s : Index rules) : Accepts rules s.save := by
  constructor
  · rw [save,Std.HashMap.map_fst_toList_eq_keys]
    exact Std.HashMap.nodup_keys
  · rintro ⟨k,e⟩ mem
    have h := s.valid k
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem] at h
    exact h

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

theorem load_perm (s : Index rules) {rows : List (K × Entry C)} (p : rows.Perm s.save) :
    (load? rules rows).map read = some s.read := by
  have ok : Accepts rules rows :=
    ⟨(p.map Prod.fst).nodup_iff.mpr s.accepts_save.1,
     fun pair h => s.accepts_save.2 pair (p.mem_iff.mp h)⟩
  rw [load?,dite_eq_left ok,Option.map_some]
  congr 1
  funext k
  unfold read
  cases h : s.table[k]? with
  | some e =>
    have mem := p.mem_iff.mpr (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    simp only [build,lookup_row ok mem]
  | none =>
    have absent : k ∉ rows.map Prod.fst := by
      intro mem
      obtain ⟨⟨a,e⟩,ha,rfl⟩ := List.mem_map.mp ((p.map Prod.fst).mem_iff.mp mem)
      have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp ha
      simp_all
    simp only [build,absent_row absent]

theorem load_save (s : Index rules) :
    (load? rules s.save).map read = some s.read :=
  s.load_perm (List.Perm.refl _)

/-- Restoring a snapshot preserves every future lookup and the full ordered
sequence of change reports, regardless of the table's internal layout. -/
theorem resume_eq (s : Index rules) (scenes : List (List (K × C))) :
    ((load? rules s.save).bind fun t => (system rules).runFrom t scenes).map
        (fun c => (⟨c.state.read,c.signals⟩ : Change (K → Entry C) (K × Report C))) =
    (Standing.system rules).runFrom s.read scenes := by
  have h := s.load_save
  cases load : load? rules s.save with
  | none => simp [load] at h
  | some t =>
    simp [load] at h
    rw [Option.bind_some,← run_eq,h]

end Index
end Gamelib.Standing
