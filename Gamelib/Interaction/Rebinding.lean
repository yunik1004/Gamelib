import Gamelib.Interaction.Basic
import Gamelib.Verification.Repair

namespace Gamelib.Keymap

/-- A single control shared by all listed input contexts. -/
structure Entry (C K A : Type) where
  contexts : List C
  key : K
  action : A
  deriving Repr, DecidableEq

/-- A required control slot. Declare separate slots for primary and alternate controls. -/
structure Slot (C K A : Type) where
  contexts : List C
  action : A
  choices : List K
  deriving Repr, DecidableEq

/-- Slots use zero-based positions. Weight applies only to preferences. -/
structure Request (K : Type) where
  slot : Nat
  key : K
  weight : Nat := 1
  deriving Repr, DecidableEq

variable {C K A : Type}

def rows (slots : List (Slot C K A)) : List (List (Entry C K A)) :=
  slots.map fun s => s.choices.map fun k => ⟨s.contexts,k,s.action⟩

variable [DecidableEq C] [DecidableEq K]

def owners (entries : List (Entry C K A)) (context : C) (key : K) :=
  entries.filter fun e => e.key == key && e.contexts.contains context

/-- Refuse ambiguous inputs, including two slots claiming the same key for one action. -/
def binding (entries : List (Entry C K A)) : Binding C K A where
  resolve c k := match owners entries c k with
    | [e] => some e.action
    | _ => none

def compatible (x y : Entry C K A) : Bool :=
  x.key != y.key || x.contexts.all (fun c => !y.contexts.contains c)

omit [DecidableEq C] in
def request (r : Request K) : Assignment.Restriction (Entry C K A) :=
  ⟨r.slot,fun e => e.key == r.key⟩

/-- Keep every lock and minimize the total weight of displaced preferences. -/
def rebind (slots : List (Slot C K A)) (locks prefs : List (Request K)) :=
  Assignment.repair compatible request Request.weight (rows slots) locks prefs

theorem rebind_sound (slots : List (Slot C K A)) (locks prefs : List (Request K)) :
    Assignment.RepairSpec compatible request Request.weight (rows slots) locks prefs
      (rebind slots locks prefs) :=
  Assignment.repair_sound ..

theorem owners_mem {entries : List (Entry C K A)} {e : Entry C K A} {c : C} {k : K} :
    e ∈ owners entries c k ↔ e ∈ entries ∧ e.key = k ∧ c ∈ e.contexts := by
  simp [owners]

/-- Pairwise compatibility is equivalent to unique input ownership in every context. -/
theorem compatible_iff (entries : List (Entry C K A)) :
    entries.Pairwise (fun x y => compatible x y) ↔
      ∀ c k, (owners entries c k).length ≤ 1 := by
  induction entries with
  | nil => simp [owners]
  | cons e rest ih =>
    rw [List.pairwise_cons,ih]
    constructor
    · rintro ⟨head,tail⟩ c k
      unfold owners
      rw [List.filter_cons]
      split
      · rename_i hit
        have empty : owners rest c k = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro y hy
          obtain ⟨mem,eq,ctx⟩ := owners_mem.mp hy
          have safe := head y mem
          simp [compatible] at safe
          simp at hit
          grind
        exact show (e :: owners rest c k).length ≤ 1 by simp [empty]
      · exact tail c k
    · intro unique
      constructor
      · intro y mem
        simp [compatible]
        by_cases same : e.key = y.key
        · right
          intro c ctx overlap
          have bound := unique c e.key
          have hit : y ∈ owners rest c e.key := owners_mem.mpr ⟨mem,same.symm,overlap⟩
          have eq : owners (e :: rest) c e.key = e :: owners rest c e.key := by
            simp [owners,ctx]
          rw [eq,List.length_cons] at bound
          have empty := List.length_eq_zero_iff.mp (show (owners rest c e.key).length = 0 by omega)
          simp [empty] at hit
        · exact Or.inl same
      · intro c k
        have bound := unique c k
        unfold owners at bound ⊢
        rw [List.filter_cons] at bound
        split at bound
        · rw [List.length_cons] at bound
          omega
        · exact bound

/-- Report each ambiguous context and control once, in first declaration order. -/
def conflicts (entries : List (Entry C K A)) :=
  let inputs := entries.flatMap fun e => e.contexts.map (fun c => (c,e.key))
  inputs.eraseDups.filter fun (c,k) => (owners entries c k).length > 1

theorem conflicts_iff (entries : List (Entry C K A)) (c : C) (k : K) :
    (c,k) ∈ conflicts entries ↔ (owners entries c k).length > 1 := by
  simp only [conflicts,List.mem_filter,List.mem_eraseDups,decide_eq_true_eq]
  refine ⟨And.right,fun many => ⟨?_,many⟩⟩
  obtain ⟨e,mem⟩ := List.exists_mem_of_ne_nil _ (show owners entries c k ≠ [] by
    intro eq
    simp [eq] at many)
  obtain ⟨member,key,ctx⟩ := owners_mem.mp mem
  exact List.mem_flatMap.mpr ⟨e,member,List.mem_map.mpr ⟨c,ctx,by simp [key]⟩⟩

theorem conflicts_empty_iff (entries : List (Entry C K A)) :
    conflicts entries = [] ↔ entries.Pairwise (fun x y => compatible x y) := by
  rw [compatible_iff,List.eq_nil_iff_forall_not_mem]
  simp [conflicts_iff]

theorem resolves {entries : List (Entry C K A)}
    (ok : entries.Pairwise (fun x y => compatible x y))
    {e : Entry C K A} (mem : e ∈ entries) {c : C} (ctx : c ∈ e.contexts) :
    (binding entries).resolve c e.key = some e.action := by
  have bound := (compatible_iff _).mp ok c e.key
  have hit : e ∈ owners entries c e.key := owners_mem.mpr ⟨mem,rfl,ctx⟩
  unfold binding
  cases eq : owners entries c e.key with
  | nil => simp [eq] at hit
  | cons x xs =>
    rw [eq,List.length_cons] at bound
    have empty := List.length_eq_zero_iff.mp (show xs.length = 0 by omega)
    subst xs
    simp [eq] at hit
    subst x
    simp [eq]

omit [DecidableEq C] [DecidableEq K] in
private theorem picked {slots : List (Slot C K A)} {entries : List (Entry C K A)}
    (pick : Assignment.Picks (rows slots) entries) (s : Slot C K A) (mem : s ∈ slots) :
    ∃ k ∈ s.choices, (⟨s.contexts,k,s.action⟩ : Entry C K A) ∈ entries := by
  induction slots generalizing entries with
  | nil => contradiction
  | cons x xs ih =>
    cases entries with
    | nil => contradiction
    | cons e rest =>
      obtain ⟨first,tail⟩ := pick
      rcases List.mem_cons.mp mem with rfl | inTail
      · obtain ⟨k,allowed,rfl⟩ := List.mem_map.mp first
        exact ⟨k,allowed,by simp⟩
      · obtain ⟨k,allowed,hit⟩ := ih tail inTail
        exact ⟨k,allowed,List.mem_cons_of_mem _ hit⟩

/-- Each slot contributes an entry with one of its allowed keys. -/
theorem rebind_entry {slots : List (Slot C K A)} {locks prefs missed : List (Request K)}
    {entries : List (Entry C K A)} {total : Nat}
    (hit : rebind slots locks prefs = .assigned entries missed total)
    (s : Slot C K A) (mem : s ∈ slots) :
    ∃ k ∈ s.choices, (⟨s.contexts,k,s.action⟩ : Entry C K A) ∈ entries := by
  have ok := rebind_sound slots locks prefs
  rw [hit] at ok
  exact picked ok.1.1.1 s mem

/-- Every required slot retains an allowed control that works in all its contexts. -/
theorem rebind_resolves {slots : List (Slot C K A)} {locks prefs missed : List (Request K)}
    {entries : List (Entry C K A)} {total : Nat}
    (hit : rebind slots locks prefs = .assigned entries missed total)
    (s : Slot C K A) (mem : s ∈ slots) :
    ∃ k ∈ s.choices, ∀ c ∈ s.contexts, (binding entries).resolve c k = some s.action := by
  have ok := rebind_sound slots locks prefs
  rw [hit] at ok
  obtain ⟨k,allowed,member⟩ := picked ok.1.1.1 s mem
  exact ⟨k,allowed,fun _ ctx => resolves ok.1.1.2 member ctx⟩

/-- A conflict-free assignment using only the available controls, with all locks intact. -/
def Usable (slots : List (Slot C K A)) (locks : List (Request K)) (available : List K)
    (es : List (Entry C K A)) :=
  Assignment.ValidWith compatible request (rows slots) locks es ∧
    ∀ e ∈ es, e.key ∈ available

private def spare (key : K) (es : List (Entry C K A)) : Bool :=
  !(es.map Entry.key).contains key

private def avoiding (slots : List (Slot C K A)) (locks : List (Request K))
    (available excluded : List K) :=
  Assignment.solveWith compatible request
    ((rows slots).map (List.filter fun e =>
      available.contains e.key && !excluded.contains e.key)) locks

private theorem avoiding_spec (slots : List (Slot C K A)) (locks : List (Request K))
    (available : List K) :
    Preference.SolverSpec (avoiding slots locks available) spare (Usable slots locks available) := by
  intro excluded
  let rs := (rows slots).map (List.filter fun e =>
    available.contains e.key && !excluded.contains e.key)
  have iff (es : List (Entry C K A)) :
      Assignment.ValidWith compatible request rs locks es ↔
      Preference.Satisfies spare (Usable slots locks available) excluded es := by
    simp only [rs,Assignment.ValidWith,Assignment.Valid,Assignment.picks_filter,
      Preference.Satisfies,Usable,spare,Bool.and_eq_true,List.contains_iff_mem,
      Bool.not_eq_true']
    grind
  unfold avoiding
  cases h : Assignment.solveWith compatible request rs locks with
  | some es => exact (iff es).mp (Assignment.solveWith_valid compatible request h)
  | none =>
    intro es ok
    have yes := (Assignment.solveWith_iff compatible request rs locks).mpr ⟨es,(iff es).mpr ok⟩
    simp [h] at yes

omit [DecidableEq C] in
private theorem unique_keys (keys : List K) : keys.eraseDups.Nodup := by
  suffices ∀ seen : List K, seen.Nodup →
      (List.eraseDupsBy.loop (· == ·) keys seen).Nodup from this [] (by simp)
  induction keys with
  | nil => intro seen nd; exact List.pairwise_reverse.mpr (nd.imp fun h => Ne.symm h)
  | cons k ks ih =>
    intro seen unique
    rw [List.eraseDupsBy.loop]
    cases h : seen.any (k == ·)
    · apply ih
      simp at h
      exact List.nodup_cons.mpr ⟨fun mem => h k mem rfl,unique⟩
    · exact ih seen unique

/-- Count each physical key once, in the order supplied by the caller. -/
def used (available : List K) (es : List (Entry C K A)) :=
  available.eraseDups.filter fun k => (es.map Entry.key).contains k

omit [DecidableEq C] in
theorem used_nodup (available : List K) (es : List (Entry C K A)) :
    (used available es).Nodup :=
  (unique_keys available).filter _

private def relevant (slots : List (Slot C K A)) (available : List K) :=
  available.eraseDups.filter fun k => slots.any fun s => s.choices.contains k

omit [DecidableEq C] [DecidableEq K] in
private theorem picked_key {slots : List (Slot C K A)} {es : List (Entry C K A)}
    (picks : Assignment.Picks (rows slots) es) {e : Entry C K A} (mem : e ∈ es) :
    ∃ s ∈ slots, e.key ∈ s.choices := by
  induction slots generalizing es with
  | nil => cases es <;> simp_all [Assignment.Picks,rows]
  | cons s ss ih =>
    cases es with
    | nil => contradiction
    | cons x xs =>
      simp only [rows,List.map_cons,Assignment.Picks] at picks
      rcases List.mem_cons.mp mem with rfl | tail
      · obtain ⟨k,m,rfl⟩ := List.mem_map.mp picks.1
        exact ⟨s,by simp,m⟩
      · obtain ⟨t,m,h⟩ := ih picks.2 tail
        exact ⟨t,List.mem_cons_of_mem _ m,h⟩

omit [DecidableEq C] in
private theorem missed_eq_used {slots : List (Slot C K A)} {es : List (Entry C K A)}
    (available : List K) (picks : Assignment.Picks (rows slots) es) :
    Preference.missed spare (relevant slots available) es = used available es := by
  simp only [Preference.missed,relevant,used,spare,Bool.not_not,List.filter_filter]
  apply List.filter_congr
  intro k _
  by_cases hit : k ∈ es.map Entry.key
  · obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
    simp [List.any_eq_true,picked_key picks m]
  · simp [hit]

/-- Minimize the total cost of distinct keys. Use a constant cost of one to
minimize the number of buttons across all contexts. -/
def compact (slots : List (Slot C K A)) (locks : List (Request K))
    (available : List K) (cost : K → Nat) :=
  (Preference.minimize (avoiding slots locks available) cost [] (relevant slots available)).map
    fun (es,total) => (es,used available es,total)

theorem compact_spec (slots : List (Slot C K A)) (locks : List (Request K))
    (available : List K) (cost : K → Nat) :
    match compact slots locks available cost with
    | none => ∀ es, ¬ Usable slots locks available es
    | some (es,keys,total) =>
      Usable slots locks available es ∧ keys = used available es ∧
      total = (keys.map cost).sum ∧
      ∀ other, Usable slots locks available other → total ≤ ((used available other).map cost).sum := by
  have spec := Preference.minimize_spec _ _ cost _ (avoiding_spec slots locks available)
    [] (relevant slots available)
  unfold compact
  cases h : Preference.minimize (avoiding slots locks available) cost [] (relevant slots available) <;>
    rw [h] at spec
  · exact fun es ok => spec es ⟨ok,by simp⟩
  · rename_i result
    obtain ⟨es,total⟩ := result
    obtain ⟨ok,eq,best⟩ := spec
    refine ⟨ok.1,rfl,?_,fun other feasible => ?_⟩
    · simpa only [Preference.penalty,missed_eq_used available ok.1.1.1.1] using eq
    · simpa only [Preference.penalty,missed_eq_used available feasible.1.1.1] using
        best other ⟨feasible,by simp⟩

theorem compact_resolves {slots : List (Slot C K A)} {locks : List (Request K)}
    {available keys : List K} {cost : K → Nat} {es : List (Entry C K A)} {total : Nat}
    (hit : compact slots locks available cost = some (es,keys,total))
    (s : Slot C K A) (mem : s ∈ slots) :
    ∃ k ∈ keys, k ∈ available ∧ k ∈ s.choices ∧
      ∀ c ∈ s.contexts, (binding es).resolve c k = some s.action := by
  have spec := compact_spec slots locks available cost
  rw [hit] at spec
  obtain ⟨⟨ok,allowed⟩,rfl,_⟩ := spec
  obtain ⟨k,choice,member⟩ := picked ok.1.1 s mem
  have yes : k ∈ available := allowed _ member
  refine ⟨k,?_,yes,choice,fun c ctx => resolves ok.1.2 member ctx⟩
  exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr yes,
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_,member,rfl⟩)⟩

omit [DecidableEq K] in
private theorem unit_cost (keys : List K) : (keys.map (fun _ => 1 : K → Nat)).sum = keys.length := by
  induction keys <;> simp_all [Nat.add_comm]

theorem compact_fewest {slots : List (Slot C K A)} {locks : List (Request K)}
    {available keys : List K} {es : List (Entry C K A)} {total : Nat}
    (hit : compact slots locks available (fun _ => 1) = some (es,keys,total)) :
    keys.Nodup ∧ total = keys.length ∧
    ∀ other, Usable slots locks available other → keys.length ≤ (used available other).length := by
  have spec := compact_spec slots locks available (fun _ => 1)
  rw [hit] at spec
  obtain ⟨_,rfl,eq,best⟩ := spec
  simp only [unit_cost] at eq best
  exact ⟨used_nodup ..,eq,eq ▸ best⟩

variable [DecidableEq A]

/-- Find controls for which no single allowed key works across all requested contexts. -/
def missing (slots : List (Slot C K A)) (input : Binding C K A) :=
  slots.filter fun s => !s.choices.any fun k =>
    s.contexts.all fun c => input.resolve c k == some s.action

omit [DecidableEq C] [DecidableEq K] in
theorem missing_iff (slots : List (Slot C K A)) (input : Binding C K A) (s : Slot C K A) :
    s ∈ missing slots input ↔ s ∈ slots ∧
      ∀ k ∈ s.choices, ∃ c ∈ s.contexts, input.resolve c k ≠ some s.action := by
  simp [missing,List.all_eq_true]

theorem rebind_missing {slots : List (Slot C K A)} {locks prefs missed : List (Request K)}
    {entries : List (Entry C K A)} {total : Nat}
    (hit : rebind slots locks prefs = .assigned entries missed total) :
    missing slots (binding entries) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s h
  obtain ⟨mem,failed⟩ := (missing_iff ..).mp h
  obtain ⟨k,allowed,ok⟩ := rebind_resolves hit s mem
  obtain ⟨c,ctx,bad⟩ := failed k allowed
  exact bad (ok c ctx)

end Gamelib.Keymap
