import Gamelib.Presentation.Feedback
import Std.Data.HashMap
import Std.Data.HashSet

namespace Gamelib

inductive TextPart (V : Type) where
  | literal (text : String)
  | slot (name : V)
  deriving DecidableEq, Repr

namespace TextPart
variable {V : Type}

def slots (parts : List (TextPart V)) : List V :=
  parts.filterMap fun
    | .literal _ => none
    | .slot v => some v

def format (parts : List (TextPart V)) (value : V → String) : String :=
  String.join (parts.map fun
    | .literal text => text
    | .slot v => value v)

/-- Count each occurrence of a slot against its own value budget. -/
def extent (parts : List (TextPart V)) (measure : String → Nat) (cap : V → Nat) : Nat :=
  (parts.map fun
    | .literal text => measure text
    | .slot v => cap v).sum

/-- A subadditive metric bounds the assembled string by the sum of part budgets. -/
theorem format_le (parts : List (TextPart V)) (value : V → String) (measure : String → Nat)
    (cap : V → Nat) (empty : measure "" = 0)
    (append : ∀ x y, measure (x ++ y) ≤ measure x + measure y)
    (bounded : ∀ v ∈ slots parts, measure (value v) ≤ cap v) :
    measure (format parts value) ≤ extent parts measure cap := by
  induction parts with
  | nil => simp [format,extent,empty]
  | cons part parts ih =>
    cases part with
    | literal text =>
      change ∀ v ∈ slots parts, measure (value v) ≤ cap v at bounded
      simp only [format,List.map_cons,String.join_cons,extent,List.sum_cons]
      exact Nat.le_trans (append _ _) (Nat.add_le_add_left (ih bounded) _)
    | slot v =>
      change ∀ i ∈ v :: slots parts, measure (value i) ≤ cap i at bounded
      rw [List.forall_mem_cons] at bounded
      simp only [format,List.map_cons,String.join_cons,extent,List.sum_cons]
      exact Nat.le_trans (append _ _) (Nat.add_le_add bounded.1 (ih bounded.2))

/-- Exact slot lengths give the exact character count of the assembled label. -/
theorem format_length_eq (parts : List (TextPart V)) (value : V → String) (size : V → Nat)
    (exactSize : ∀ v ∈ slots parts, (value v).length = size v) :
    (format parts value).length = extent parts String.length size := by
  induction parts with
  | nil => rfl
  | cons part parts ih =>
    cases part with
    | literal text =>
      simp only [format,List.map_cons,String.join_cons,String.length_append,extent,List.sum_cons]
      exact congrArg (text.length + ·) (ih exactSize)
    | slot v =>
      change ∀ i ∈ v :: slots parts, (value i).length = size i at exactSize
      rw [List.forall_mem_cons] at exactSize
      simp only [format,List.map_cons,String.join_cons,String.length_append,extent,List.sum_cons]
      rw [exactSize.1]
      exact congrArg (size v + ·) (ih exactSize.2)

theorem format_length_le (parts : List (TextPart V)) (value : V → String) (cap : V → Nat)
    (bounded : ∀ v ∈ slots parts, (value v).length ≤ cap v) :
    (format parts value).length ≤ extent parts String.length cap :=
  format_le parts value String.length cap rfl (by intros; simp) bounded

theorem format_bytes_le (parts : List (TextPart V)) (value : V → String) (cap : V → Nat)
    (bounded : ∀ v ∈ slots parts, (value v).utf8ByteSize ≤ cap v) :
    (format parts value).utf8ByteSize ≤ extent parts String.utf8ByteSize cap :=
  format_le parts value String.utf8ByteSize cap rfl (by intros; simp) bounded

end TextPart

inductive TextError (V : Type) where
  | undeclared
  | missing
  | duplicate
  | parameters (expected actual : List V)
  | unbound (name : V)
  | blank
  | overflow (actual limit : Nat)
  deriving DecidableEq, Repr

inductive TranslationIssue (L K V : Type) where
  | noLocales
  | noKeys
  | repeatedLocale (locale : L)
  | repeatedKey (key : K)
  | unsampled (locale : L) (key : K)
  | sample (locale : L) (key : K) (index : Nat) (reason : TextError V)
  | entry (locale : L) (key : K) (reason : TextError V)
  deriving DecidableEq, Repr

/-- One translation per locale and message key. Repeated parameter names
specify the required number of occurrences, independent of word order. -/
structure Localization (L K V : Type) where
  locales : List L
  keys : List K
  parameters : K → List V
  entries : List ((L × K) × List (TextPart V))

structure Localizer (L K V : Type) where
  lookup : L → K → Except (TextError V) (List (TextPart V))

namespace Localization
variable {L K V : Type} [DecidableEq L] [DecidableEq K] [DecidableEq V]
  [Hashable L] [Hashable K] (t : Localization L K V)

private def group {X Y : Type} [DecidableEq X] [Hashable X]
    (entries : List (X × Y)) : Std.HashMap X (List Y) :=
  entries.foldr (fun (key,value) acc => acc.insert key (value :: acc.getD key [])) ∅

private theorem group_eq {X Y : Type} [DecidableEq X] [Hashable X]
    (entries : List (X × Y)) (key : X) :
    (group entries).getD key [] =
      entries.filterMap (fun x => if x.1 == key then some x.2 else none) := by
  induction entries with
  | nil => simp [group]
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    unfold group at *
    simp only [List.foldr_cons,List.filterMap_cons,Std.HashMap.getD_eq_getD_getElem?,
      Std.HashMap.getElem?_insert] at *
    by_cases h : k = key <;> simp [h,ih]

/-- Build the index once for repeated lookups. Retain duplicates for diagnostics. -/
def prepare : Localizer L K V :=
  let locales := Std.HashSet.ofList t.locales
  let keys := Std.HashSet.ofList t.keys
  let index := group t.entries
  ⟨fun l k =>
    if !(locales.contains l && keys.contains k) then .error .undeclared
    else match index.getD (l,k) [] with
      | [] => .error .missing
      | [parts] =>
        let names := TextPart.slots parts
        if !names.isPerm (t.parameters k) then .error (.parameters (t.parameters k) names)
        else if names.isEmpty && (TextPart.format parts (fun _ => "")).trimAscii.isEmpty then
          .error .blank
        else .ok parts
      | _ => .error .duplicate⟩

def translations (l : L) (k : K) :=
  t.entries.filterMap fun x => if x.1 == (l,k) then some x.2 else none

theorem lookup_iff (l : L) (k : K) (parts : List (TextPart V)) :
    t.prepare.lookup l k = .ok parts ↔
      l ∈ t.locales ∧ k ∈ t.keys ∧ t.translations l k = [parts] ∧
      (TextPart.slots parts).Perm (t.parameters k) ∧
      (TextPart.slots parts = [] → (TextPart.format parts (fun _ => "")).trimAscii.isEmpty = false) := by
  have index : (group t.entries).getD (l,k) [] = t.translations l k := group_eq _ _
  simp only [prepare,Std.HashSet.contains_ofList,index,← List.isPerm_iff]
  split
  · simp_all
    grind
  · rename_i ok
    simp at ok
    cases t.translations l k with
    | nil => simp
    | cons x xs =>
      cases xs with
      | cons => simp
      | nil =>
        dsimp only
        split
        · simp_all; grind
        · split <;> simp_all <;> grind

private def repeated {X : Type} [DecidableEq X] [Hashable X] (seen : Std.HashSet X) :
    List X → List X
  | [] => []
  | x::xs =>
    let rest := repeated (seen.insert x) xs
    if seen.contains x then x::rest else rest

private theorem repeated_iff {X : Type} [DecidableEq X] [Hashable X]
    (seen : Std.HashSet X) (xs : List X) :
    repeated seen xs = [] ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [repeated]
  | cons x xs ih =>
    simp [repeated]
    grind

private def errorOf {X Y : Type} : Except X Y → Option X
  | .ok _ => none
  | .error e => some e

private theorem errorOf_iff {X Y : Type} (r : Except X Y) :
    errorOf r = none ↔ ∃ x, r = .ok x := by cases r <;> simp [errorOf]

private def inspect (prepared : Localizer L K V) : List (TranslationIssue L K V) :=
  let locales := Std.HashSet.ofList t.locales
  let keys := Std.HashSet.ofList t.keys
  (if t.locales.isEmpty then [.noLocales] else []) ++
  (if t.keys.isEmpty then [.noKeys] else []) ++
  (repeated ∅ t.locales).map TranslationIssue.repeatedLocale ++
  (repeated ∅ t.keys).map TranslationIssue.repeatedKey ++
  (t.entries.filterMap fun row =>
    if locales.contains row.1.1 && keys.contains row.1.2 then none
    else some (.entry row.1.1 row.1.2 .undeclared)) ++
  (t.locales.flatMap fun l => t.keys.filterMap fun k =>
    (errorOf (prepared.lookup l k)).map (.entry l k ·))

/-- Report declaration errors, unexpected rows and every unresolved locale/key pair. -/
def issues := t.inspect t.prepare

theorem issues_iff :
    t.issues = [] ↔ t.locales ≠ [] ∧ t.keys ≠ [] ∧ t.locales.Nodup ∧ t.keys.Nodup ∧
      (∀ row ∈ t.entries, row.1.1 ∈ t.locales ∧ row.1.2 ∈ t.keys) ∧
      ∀ l ∈ t.locales, ∀ k ∈ t.keys, ∃ parts, t.prepare.lookup l k = .ok parts := by
  simp only [issues,inspect,List.append_eq_nil_iff,List.map_eq_nil_iff,repeated_iff,
    List.filterMap_eq_nil_iff,List.flatMap_eq_nil_iff,Option.map_eq_none_iff,
    errorOf_iff,Std.HashSet.contains_ofList]
  simp [and_assoc]

end Localization

namespace Localizer
variable {L K V : Type} (t : Localizer L K V)

/-- Resolve and validate the message before applying any layout constraints. -/
def substitute (l : L) (k : K) (value : V → Option String)
    : Except (TextError V) String :=
  match t.lookup l k with
  | .error e => .error e
  | .ok parts =>
    match (TextPart.slots parts).find? (fun v => (value v).isNone) with
    | some v => .error (.unbound v)
    | none =>
      let text := TextPart.format parts fun v => (value v).getD ""
      if text.trimAscii.isEmpty then .error .blank
      else .ok text

theorem substitute_iff (l : L) (k : K) (value : V → Option String)
    (text : String) :
    t.substitute l k value = .ok text ↔
      ∃ parts, t.lookup l k = .ok parts ∧
        (∀ v ∈ TextPart.slots parts, (value v).isSome) ∧
        TextPart.format parts (fun v => (value v).getD "") = text ∧
        text.trimAscii.isEmpty = false := by
  unfold substitute
  cases t.lookup l k with
  | error => simp
  | ok parts =>
    simp only [Except.ok.injEq,exists_eq_left']
    have supplied : (TextPart.slots parts).find? (fun v => (value v).isNone) = none ↔
        ∀ v ∈ TextPart.slots parts, (value v).isSome := by
      simp [List.find?_eq_none,Option.isSome_iff_ne_none]
    rw [← supplied]
    cases (TextPart.slots parts).find? (fun v => (value v).isNone) with
    | some => simp
    | none =>
      dsimp only
      split
      · simp; grind
      · simp; grind

/-- Resolve slots and measure the final string using the caller's display metric. -/
def render (l : L) (k : K) (value : V → Option String)
    (measure : String → Nat) (limit : Nat) : Except (TextError V) String :=
  match t.substitute l k value with
  | .error e => .error e
  | .ok text =>
    if textFits measure limit text then .ok text
    else .error (.overflow (measure text) limit)

theorem render_iff (l : L) (k : K) (value : V → Option String)
    (measure : String → Nat) (limit : Nat) (text : String) :
    t.render l k value measure limit = .ok text ↔
      ∃ parts, t.lookup l k = .ok parts ∧
        (∀ v ∈ TextPart.slots parts, (value v).isSome) ∧
        TextPart.format parts (fun v => (value v).getD "") = text ∧
        text.trimAscii.isEmpty = false ∧ measure text ≤ limit := by
  have eq : t.render l k value measure limit = .ok text ↔
      t.substitute l k value = .ok text ∧ measure text ≤ limit := by
    unfold render
    cases t.substitute l k value with
    | error => simp
    | ok name => split <;> simp_all [textFits] <;> grind
  rw [eq,t.substitute_iff]
  grind

end Localizer

namespace Localization
variable {L K V : Type} [DecidableEq L] [DecidableEq K] [DecidableEq V]
  [Hashable L] [Hashable K] (t : Localization L K V)

private def sampleIssues (prepared : Localizer L K V) (l : L) (k : K)
    (measure : String → Nat) (limit : Nat) (values : List (V → Option String)) :
    List (TranslationIssue L K V) :=
  if values.isEmpty then [.unsampled l k] else
    values.zipIdx.filterMap fun (value,i) =>
      (errorOf (prepared.render l k value measure limit)).map (.sample l k i ·)

omit [DecidableEq L] [DecidableEq K] [DecidableEq V] [Hashable L] [Hashable K] in
private theorem sampleIssues_iff (prepared : Localizer L K V) (l : L) (k : K)
    (measure : String → Nat) (limit : Nat) (values : List (V → Option String)) :
    sampleIssues prepared l k measure limit values = [] ↔
      values ≠ [] ∧ ∀ v ∈ values, ∃ text, prepared.render l k v measure limit = .ok text := by
  unfold sampleIssues
  split
  · simp_all
  · rename_i ne
    simp at ne
    simp only [ne,ne_eq,not_false_eq_true,true_and,List.filterMap_eq_nil_iff,
      Option.map_eq_none_iff,errorOf_iff]
    constructor
    · intro h v hv
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
      exact h (v,i) (List.mem_zipIdx_iff_getElem?.mpr hi)
    · exact fun h pair hp => h _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp))

/-- Check the table first, then require a nonempty set of rendering examples
for each locale and key. Sample indices start at zero within each pair. -/
def audit (values : L → K → List (V → Option String)) (measure : L → K → String → Nat)
    (limit : L → K → Nat) : List (TranslationIssue L K V) :=
  let prepared := t.prepare
  match t.inspect prepared with
  | [] => t.locales.flatMap fun l => t.keys.flatMap fun k =>
    sampleIssues prepared l k (measure l k) (limit l k) (values l k)
  | errors => errors

theorem audit_iff (values : L → K → List (V → Option String)) (measure : L → K → String → Nat)
    (limit : L → K → Nat) :
    t.audit values measure limit = [] ↔ t.issues = [] ∧
      ∀ l ∈ t.locales, ∀ k ∈ t.keys, values l k ≠ [] ∧
        ∀ v ∈ values l k, ∃ text, t.prepare.render l k v (measure l k) (limit l k) = .ok text := by
  unfold audit issues
  cases h : t.inspect t.prepare <;> simp [h,List.flatMap_eq_nil_iff,sampleIssues_iff]

end Localization
end Gamelib
