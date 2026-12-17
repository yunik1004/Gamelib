import Gamelib.Core.Foundation.Lists
import Gamelib.Simulation.Dynamics.Reachability

namespace Gamelib

/-- One relationship axis or reputation track. Each cause has a stable
signed weight. Rise and fall limit the net change per scene. -/
structure Standing (Cause : Type) where
  low : Int
  initial : Int
  high : Int
  bounds : low ≤ initial ∧ initial ≤ high := by decide
  rise : Nat := 1
  fall : Nat := 1
  weight : Cause → Int

namespace Standing

structure Entry (C : Type) where
  level : Int
  seen : List C := []
  deriving DecidableEq, Repr

structure Report (C : Type) where
  before : Int
  fresh : List C
  net : Int
  after : Int
  deriving DecidableEq, Repr

variable {C K : Type} (rule : Standing C)

def start : Entry C := ⟨rule.initial,[]⟩

def Valid (s : Entry C) : Prop := rule.low ≤ s.level ∧ s.level ≤ rule.high

def adjust (level net : Int) : Int :=
  max rule.low (min rule.high (level + max (-(rule.fall : Int)) (min rule.rise net)))

theorem limits {s : Entry C} (valid : rule.Valid s) (net : Int) :
    rule.low ≤ rule.adjust s.level net ∧ rule.adjust s.level net ≤ rule.high ∧
    s.level - rule.fall ≤ rule.adjust s.level net ∧
    rule.adjust s.level net ≤ s.level + rule.rise := by
  unfold Valid at valid
  unfold adjust
  omega

theorem increases {s : Entry C} (valid : rule.Valid s) (net : Int) :
    s.level < rule.adjust s.level net ↔
      0 < net ∧ 0 < rule.rise ∧ s.level < rule.high := by
  unfold Valid at valid
  unfold adjust
  omega

theorem decreases {s : Entry C} (valid : rule.Valid s) (net : Int) :
    rule.adjust s.level net < s.level ↔
      net < 0 ∧ 0 < rule.fall ∧ rule.low < s.level := by
  unfold Valid at valid
  unfold adjust
  omega

variable [DecidableEq C]

def Entry.unseen (s : Entry C) (scene : List C) :=
  scene.eraseDups.filter fun c => c ∉ s.seen

@[simp] theorem Entry.mem_unseen (s : Entry C) (scene : List C) (c : C) :
    c ∈ s.unseen scene ↔ c ∈ scene ∧ c ∉ s.seen := by
  simp [unseen,List.mem_eraseDups]

def report (s : Entry C) (scene : List C) : Report C :=
  let fresh := s.unseen scene
  let net := (fresh.map rule.weight).sum
  ⟨s.level,fresh,net,rule.adjust s.level net⟩

/-- Consume every new cause, including opposing or saturated contributions. -/
def settle (s : Entry C) (scene : List C) : Entry C :=
  let r := rule.report s scene
  ⟨r.after,r.fresh ++ s.seen⟩

theorem valid_settle {s : Entry C} (valid : rule.Valid s) (scene : List C) :
    rule.Valid (rule.settle s scene) :=
  let h := rule.limits valid (rule.report s scene).net
  ⟨h.1,h.2.1⟩

@[simp] theorem seen_settle (s : Entry C) (scene : List C) (c : C) :
    c ∈ (rule.settle s scene).seen ↔ c ∈ scene ∨ c ∈ s.seen := by
  simp [settle,report]
  grind

theorem already_seen {s : Entry C} (valid : rule.Valid s) {scene : List C}
    (old : ∀ c ∈ scene, c ∈ s.seen) : rule.settle s scene = s := by
  have empty : s.unseen scene = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro c; simp; exact old c)
  unfold Valid at valid
  have fixed : rule.adjust s.level 0 = s.level := by unfold adjust; omega
  simp [settle,report,empty,fixed]

theorem settle_twice {s : Entry C} (valid : rule.Valid s) (scene : List C) :
    rule.settle (rule.settle s scene) scene = rule.settle s scene :=
  rule.already_seen (rule.valid_settle valid scene) fun c h =>
    (rule.seen_settle s scene c).mpr (.inl h)

private theorem sum_perm {a b : List Int} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h g => exact h.trans g

/-- Scene order and repeated occurrences affect neither the sum nor the level. -/
theorem same_causes (s : Entry C) {a b : List C} (same : ∀ c, c ∈ a ↔ c ∈ b) :
    (rule.report s a).net = (rule.report s b).net ∧
    (rule.settle s a).level = (rule.settle s b).level := by
  have p : a.eraseDups.Perm b.eraseDups :=
    (List.perm_ext_iff_of_nodup (eraseDups_nodup a) (eraseDups_nodup b)).mpr
      (by simpa [List.mem_eraseDups] using same)
  have h := sum_perm ((p.filter (fun c => decide (c ∉ s.seen))).map rule.weight)
  exact ⟨h,congrArg (rule.adjust s.level) h⟩

variable [DecidableEq K] (rules : K → Standing C)

/-- A key can distinguish direction, participants and relationship axis. -/
def causes (scene : List (K × C)) (key : K) : List C :=
  scene.filterMap fun item => if item.1 = key then some item.2 else none

omit [DecidableEq C] in
@[simp] theorem mem_causes (scene : List (K × C)) (key : K) (c : C) :
    c ∈ causes scene key ↔ (key,c) ∈ scene := by
  simp [causes,List.mem_filterMap]

def resolve (s : K → Entry C) (scene : List (K × C)) :
    Change (K → Entry C) (K × Report C) :=
  let next := fun k => (rules k).settle (s k) (causes scene k)
  let signals := (scene.map Prod.fst).eraseDups.filterMap fun k =>
    let r := (rules k).report (s k) (causes scene k)
    if r.after = r.before then none else some (k,r)
  ⟨next,signals⟩

def system : System (K → Entry C) (List (K × C)) (K × Report C) :=
  ⟨fun k => (rules k).start,fun s scene => some (resolve rules s scene)⟩

theorem valid_reachable {s : K → Entry C} (h : (system rules).Reachable s) (k : K) :
    (rules k).Valid (s k) := by
  induction h with
  | start => exact (rules k).bounds
  | @next _ a _ _ ok ih =>
    cases ok
    exact (rules k).valid_settle ih (causes a k)

theorem untouched {s : K → Entry C} (scene : List (K × C)) (key : K)
    (valid : (rules key).Valid (s key)) (absent : key ∉ scene.map Prod.fst) :
    (resolve rules s scene).state key = s key := by
  apply (rules key).already_seen valid
  intro c hc
  exact False.elim (absent (List.mem_map.mpr ⟨(key,c),(mem_causes scene key c).mp hc,rfl⟩))

theorem signal_iff {s : K → Entry C} (scene : List (K × C)) (key : K) (r : Report C)
    (valid : (rules key).Valid (s key)) :
    (key,r) ∈ (resolve rules s scene).signals ↔
      r = (rules key).report (s key) (causes scene key) ∧
      ((resolve rules s scene).state key).level ≠ (s key).level := by
  have present : ((resolve rules s scene).state key).level ≠ (s key).level →
      key ∈ scene.map Prod.fst := by
    intro diff
    exact Classical.byContradiction fun h => diff (congrArg Entry.level (untouched rules scene key valid h))
  simp only [resolve,List.mem_filterMap,List.mem_eraseDups] at *
  change _ ↔ _ ∧ ((rules key).report (s key) (causes scene key)).after ≠ (s key).level
  unfold settle at present
  simp only [report] at *
  grind

theorem signal_keys (s : K → Entry C) (scene : List (K × C)) :
    (resolve rules s scene).signals.map Prod.fst =
      (scene.map Prod.fst).eraseDups.filter fun k =>
        ((resolve rules s scene).state k).level != (s k).level := by
  simp only [resolve,List.map_filterMap,settle]
  rw [← List.filterMap_eq_filter]
  congr 1
  funext k
  simp [Option.guard,report]
  split <;> simp_all

theorem signal_keys_nodup (s : K → Entry C) (scene : List (K × C)) :
    ((resolve rules s scene).signals.map Prod.fst).Nodup := by
  rw [signal_keys]
  exact List.Nodup.sublist List.filter_sublist (eraseDups_nodup _)

/-- The ledger records exactly the submitted key and cause pairs, including
those that produced no visible change. -/
theorem seen_run {s : K → Entry C} {scenes : List (List (K × C))}
    {out : Change (K → Entry C) (K × Report C)}
    (run : (system rules).runFrom s scenes = some out) (key : K) (c : C) :
    c ∈ (out.state key).seen ↔ (key,c) ∈ scenes.flatten ∨ c ∈ (s key).seen := by
  induction scenes generalizing s out with
  | nil =>
    simp [System.runFrom] at run
    cases run
    simp
  | cons scene rest ih =>
    cases tail : (system rules).runFrom (resolve rules s scene).state rest with
    | none => simp [System.runFrom,system] at run tail; simp_all
    | some next =>
      have first : (system rules).step s scene = some (resolve rules s scene) := rfl
      simp [System.runFrom,first,tail] at run
      cases run
      simp only [ih tail,resolve,seen_settle,mem_causes,List.flatten_cons,List.mem_append]
      grind

end Standing
end Gamelib
