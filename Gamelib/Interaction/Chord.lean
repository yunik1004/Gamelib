import Gamelib.Interaction.Prompt
import Gamelib.Interaction.Rebinding

/-! Bind fresh presses according to which keys the player already holds.
Check for overlapping bindings without enumerating key combinations. -/

namespace Gamelib.Keymap

/-- A fresh trigger with positive and negative conditions on the keys held before it.
Keys outside both lists have no effect. -/
structure Chord (K : Type) where
  trigger : K
  required : List K := []
  forbidden : List K := []
  deriving Repr, DecidableEq

namespace Chord
variable {C K A : Type} [DecidableEq K]

/-- Pair each fresh press with the keys held immediately before it.
Equal timestamps follow source order. The press ID is its original input index. -/
def edges (events : Timeline Nat (KeyChange K)) (held : List K := []) :=
  Press.edgesWith Prod.mk events held

theorem edges_press (events : Timeline Nat (KeyChange K)) (held : List K := []) :
    (edges events held).map Prod.fst = Press.edges events held :=
  Press.map_edgesWith Prod.fst Prod.mk events held

/-- A repeated key-down cannot fire a chord. Contradictory requirements never match. -/
def accepts (x : Chord K) (input : K × List K) : Bool :=
  input.1 == x.trigger && !input.2.contains x.trigger &&
    x.required.all input.2.contains && x.forbidden.all (fun k => !input.2.contains k)

theorem accepts_iff (x : Chord K) (input : K × List K) :
    x.accepts input ↔ input.1 = x.trigger ∧ x.trigger ∉ input.2 ∧
      (∀ k ∈ x.required, k ∈ input.2) ∧ (∀ k ∈ x.forbidden, k ∉ input.2) := by
  simp [accepts,and_assoc]

/-- Try the trigger with just the keys required by either row. -/
def overlap? (x y : Chord K) : Option (K × List K) :=
  let input := (x.trigger,(x.required ++ y.required).eraseDups)
  if x.accepts input && y.accepts input then some input else none

theorem overlap?_eq_some_iff (x y : Chord K) (input : K × List K) :
    x.overlap? y = some input ↔ input = (x.trigger,(x.required ++ y.required).eraseDups) ∧
      x.accepts input ∧ y.accepts input := by
  simp [overlap?]
  grind

/-- The combined requirements give a witness whenever any held keys work. -/
theorem overlap?_isSome_iff (x y : Chord K) :
    (x.overlap? y).isSome ↔ ∃ input, x.accepts input ∧ y.accepts input := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨input,hit⟩
    exact ⟨input,((overlap?_eq_some_iff ..).mp hit).2⟩
  · rintro ⟨input,hx,hy⟩
    refine ⟨_,(overlap?_eq_some_iff ..).mpr ⟨rfl,?_⟩⟩
    simp only [accepts_iff,List.mem_eraseDups,List.mem_append] at hx hy ⊢
    grind

/-- Press the trigger with just the distinct required keys held. -/
def press (x : Chord K) : K × List K := (x.trigger,x.required.eraseDups)

theorem accepts_press_iff (x : Chord K) : x.accepts x.press ↔ ∃ input, x.accepts input := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨input,h⟩
    simp only [accepts_iff,press,List.mem_eraseDups] at h ⊢
    grind

/-- Discard impossible chords within each slot. Keep empty rows and all slot indices. -/
def rows (slots : List (Slot C (Chord K) A)) :=
  (Keymap.rows slots).map (List.filter fun e => e.key.accepts e.key.press)

variable [DecidableEq C]

/-- Keep matching rows in declaration order, including duplicates. -/
def owners (entries : List (Entry C (Chord K) A)) (context : C) (input : K × List K) :=
  entries.filter fun e => e.contexts.contains context && e.key.accepts input

/-- Resolve a fresh press only when exactly one row claims it in the current context. -/
def binding (entries : List (Entry C (Chord K) A)) : Binding C (K × List K) A where
  resolve c k := match owners entries c k with
    | [e] => some e.action
    | _ => none

theorem resolve_iff (entries : List (Entry C (Chord K) A)) (c : C) (input : K × List K) (a : A) :
    (binding entries).resolve c input = some a ↔
      ∃ e, owners entries c input = [e] ∧ e.action = a := by
  cases h : owners entries c input with
  | nil => simp [binding,h]
  | cons e rest => cases rest <;> simp [binding,h]

/-- Two slots can share a trigger if their contexts or held-key conditions are disjoint. -/
def compatible (x y : Entry C (Chord K) A) : Bool :=
  x.contexts.all (fun c => !y.contexts.contains c) || (x.key.overlap? y.key).isNone

private theorem compatible_spec (x y : Entry C (Chord K) A) :
    compatible x y ↔ ∀ c ∈ x.contexts, c ∈ y.contexts →
      ∀ input, x.key.accepts input → ¬ y.key.accepts input := by
  simp [compatible,← Option.not_isSome_iff_eq_none,overlap?_isSome_iff]
  grind

/-- Pairwise checking suffices for all contexts and all held-key combinations. -/
theorem compatible_iff (entries : List (Entry C (Chord K) A)) :
    entries.Pairwise (fun x y => compatible x y) ↔
      ∀ c input, (owners entries c input).length ≤ 1 := by
  induction entries with
  | nil => simp [owners]
  | cons e rest ih =>
    rw [List.pairwise_cons,ih]
    simp only [compatible_spec,owners,List.filter_cons]
    constructor
    · rintro ⟨safe,bound⟩ c input
      split
      · rename_i h
        simp at h
        simp [List.filter_eq_nil_iff]
        grind
      · exact bound c input
    · intro unique
      constructor
      · intro y mem c hc hc' input hx hy
        have bound := unique c input
        simp [hc,hx,List.filter_eq_nil_iff] at bound
        simp [bound y mem hc'] at hy
      · intro c input
        have bound := unique c input
        split at bound
        · rw [List.length_cons] at bound
          omega
        · exact bound

theorem resolves {entries : List (Entry C (Chord K) A)}
    (ok : entries.Pairwise (fun x y => compatible x y))
    {e : Entry C (Chord K) A} (mem : e ∈ entries) {c : C} (ctx : c ∈ e.contexts)
    {input : K × List K} (hit : e.key.accepts input) :
    (binding entries).resolve c input = some e.action := by
  have bound := (compatible_iff _).mp ok c input
  have member : e ∈ owners entries c input := List.mem_filter.mpr ⟨mem,by simp [ctx,hit]⟩
  apply (resolve_iff ..).mpr
  refine ⟨e,?_,rfl⟩
  generalize owners entries c input = xs at *
  cases xs with
  | nil => contradiction
  | cons x rest => cases rest <;> simp_all

/-- Keep exact chord locks and minimize the weight of missed preferences.
Requests compare the declared lists in order, including duplicate keys. -/
def rebind (slots : List (Slot C (Chord K) A)) (locks prefs : List (Request (Chord K))) :=
  Assignment.repair compatible request Request.weight (rows slots) locks prefs

theorem rebind_sound (slots : List (Slot C (Chord K) A)) (locks prefs : List (Request (Chord K))) :
    Assignment.RepairSpec compatible request Request.weight (rows slots) locks prefs
      (rebind slots locks prefs) :=
  Assignment.repair_sound ..

variable {slots : List (Slot C (Chord K) A)} {locks prefs missed : List (Request (Chord K))}
  {entries : List (Entry C (Chord K) A)} {total : Nat}

/-- Even repeated slots get a playable choice at their original position. -/
theorem rebind_entry (hit : rebind slots locks prefs = .assigned entries missed total)
    {i : Nat} {s : Slot C (Chord K) A} (atSlot : slots[i]? = some s) :
    ∃ k ∈ s.choices, entries[i]? = some ⟨s.contexts,k,s.action⟩ ∧ k.accepts k.press := by
  have ok := rebind_sound slots locks prefs
  rw [hit] at ok
  have pick := ok.1.1.1
  have lt : i < entries.length := by
    rw [pick.length_eq]
    simpa [rows,Keymap.rows] using List.getElem?_eq_some_iff.mp atSlot |>.choose
  obtain ⟨row,eq,mem⟩ := pick.at_index (List.getElem?_eq_getElem lt)
  simp [rows,Keymap.rows,atSlot] at eq
  subst row
  obtain ⟨choice,accepted⟩ := List.mem_filter.mp mem
  obtain ⟨k,allowed,eq⟩ := List.mem_map.mp choice
  exact ⟨k,allowed,by rw [eq,List.getElem?_eq_getElem lt],by simpa [← eq] using accepted⟩

/-- Each slot gets a playable chord. All its matching inputs resolve to the
requested action in every listed context. -/
theorem rebind_resolves (hit : rebind slots locks prefs = .assigned entries missed total)
    (s : Slot C (Chord K) A) (mem : s ∈ slots) :
    ∃ k ∈ s.choices, k.accepts k.press ∧
      ∀ c ∈ s.contexts, ∀ input, k.accepts input →
        (binding entries).resolve c input = some s.action := by
  have ok := rebind_sound slots locks prefs
  rw [hit] at ok
  obtain ⟨i,atSlot⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨k,choice,entry,accepted⟩ := rebind_entry hit atSlot
  exact ⟨k,choice,accepted,fun _ ctx _ matchesInput =>
    resolves ok.1.1.2 (List.mem_iff_getElem?.mpr ⟨i,entry⟩) ctx matchesInput⟩

end Chord
end Gamelib.Keymap
