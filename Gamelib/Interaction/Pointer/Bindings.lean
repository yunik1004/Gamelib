import Gamelib.Interaction.Binding
import Gamelib.Verification.Reachability.Issues
import Gamelib.Interaction.Pointer.Cover

/-! Check required actions against pointer bindings and find the first failing screen. -/

namespace Gamelib.Panel

variable {I S K A E : Type} (p : Panel I S K A)

variable [DecidableEq A] [Hashable A]
variable (game : System S A E) (controls : List K)

/-- A game action has no pointer binding, or a concrete input invokes an action
that the game rejects. -/
inductive PointerMismatch (K A : Type) where
  | unbound (action : A)
  | rejected (action : A) (input : Input Unit K Point2)
  deriving Repr, DecidableEq

omit [Hashable A] in
/-- Find the first supplied input that resolves to this action on the current panel.
Pass a precomputed pointer cover to check every in-bounds position. -/
def pointerFor (inputs : List (Input Unit K Point2)) (s : S) (a : A) :=
  inputs.find? fun i => p.binding.resolve s i == some a

omit [Hashable A] in
/-- Compare a binding with one attempted game action. Use as a check for
`System.findInputIssue` with a list of game actions. -/
def pointerMismatch (inputs : List (Input Unit K Point2)) (s : S) (a : A)
    (out : Option (Change S E)) : Option (PointerMismatch K A) :=
  match p.pointerFor inputs s a, out with
  | none, some _ => some (.unbound a)
  | some i, none => some (.rejected a i)
  | _, _ => none

/-- Some supplied control resolves to the action inside the viewport. This
includes the panel's visibility, stacking and enabled checks. -/
def HasPointer (s : S) (a : A) : Prop :=
  ∃ i : Input Unit K Point2, i.control ∈ controls ∧ p.viewport.contains i.value ∧
    p.binding.resolve s i = some a

section
variable {p controls} {inputs : List (Input Unit K Point2)}
omit [Hashable A]

theorem PointerCover.pointerFor_spec (cover : p.PointerCover controls inputs)
    {s : S} {a : A} {i : Input Unit K Point2} (found : p.pointerFor inputs s a = some i) :
    i.control ∈ controls ∧ p.viewport.contains i.value ∧ p.binding.resolve s i = some a := by
  have valid := cover.1 i (List.mem_of_find?_eq_some found)
  exact ⟨valid.1,valid.2,by simpa using List.find?_some found⟩

theorem PointerCover.pointerFor_iff (cover : p.PointerCover controls inputs) (s : S) (a : A) :
    (p.pointerFor inputs s a).isSome ↔ p.HasPointer controls s a := by
  constructor
  · intro hit
    obtain ⟨i,found⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨i,cover.pointerFor_spec found⟩
  · rintro ⟨i,key,inside,hit⟩
    obtain ⟨j,mem,same⟩ := cover.2 i key inside
    cases h : p.pointerFor inputs s a with
    | some _ => rfl
    | none =>
      have miss := List.find?_eq_none.mp h j mem
      simp [same s,hit] at miss

/-- A clear check exactly matches action acceptance to the existence of a
pointer binding anywhere in the viewport for the listed controls. -/
theorem PointerCover.pointerMismatch_eq_none (cover : p.PointerCover controls inputs)
    (s : S) (a : A) (out : Option (Change S E)) :
    p.pointerMismatch inputs s a out = none ↔ (p.HasPointer controls s a ↔ out.isSome) := by
  rw [← cover.pointerFor_iff]
  unfold pointerMismatch
  cases p.pointerFor inputs s a <;> cases out <;> simp

/-- An unbound report excludes every permitted coordinate. A rejected report
identifies a concrete in-bounds input that invokes the rejected action. -/
theorem PointerCover.pointerMismatch_sound (cover : p.PointerCover controls inputs)
    (s : S) (a : A) (out : Option (Change S E)) :
    match p.pointerMismatch inputs s a out with
    | none => p.HasPointer controls s a ↔ out.isSome
    | some (.unbound b) => b = a ∧ out.isSome ∧ ¬ p.HasPointer controls s a
    | some (.rejected b i) => b = a ∧ out = none ∧ i.control ∈ controls ∧
        p.viewport.contains i.value ∧ p.binding.resolve s i = some a := by
  have has := cover.pointerFor_iff s a
  cases found : p.pointerFor inputs s a with
  | none => cases out <;> simp [pointerMismatch,found,← has]
  | some i =>
    have ok := cover.pointerFor_spec found
    cases out <;> simp [pointerMismatch,found,← has,ok]

end

section Availability
variable (required : S → List A)

/-- Every bound click is accepted. Every accepted action required on this screen
has a binding. Actions reserved for other input devices may be omitted. -/
def PointerConsistent (s : S) : Prop :=
  (∀ a, p.HasPointer controls s a → (game.step s a).isSome) ∧
  (∀ a ∈ required s, (game.step s a).isSome → p.HasPointer controls s a)

private def bindingsAt (inputs : List (Input Unit K Point2)) (s : S) :=
  inputs.filterMap fun i => (p.binding.resolve s i).map fun a => (a,i)

/-- Report a rejected binding in representative input order, then a missing
accepted action in requirement order. Unbound space is inert. -/
def firstPointerMismatch (inputs : List (Input Unit K Point2)) (s : S) :
    Option (PointerMismatch K A) :=
  let pairs := p.bindingsAt inputs s
  match pairs.find? (fun pair => (game.step s pair.1).isNone) with
  | some (a,i) => some (.rejected a i)
  | none =>
    let bound := Std.HashSet.ofList (pairs.map Prod.fst)
    ((required s).find? fun a => !bound.contains a && (game.step s a).isSome).map
      PointerMismatch.unbound

variable {p controls} {inputs : List (Input Unit K Point2)}

omit [DecidableEq A] [Hashable A] in
private theorem PointerCover.mem_bindingsAt (cover : p.PointerCover controls inputs)
    (s : S) (a : A) :
    a ∈ (p.bindingsAt inputs s).map Prod.fst ↔ p.HasPointer controls s a := by
  constructor
  · intro h
    obtain ⟨⟨b,i⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,hj,eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨c,hit,eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    exact ⟨i,(cover.1 i hj).1,(cover.1 i hj).2,hit⟩
  · rintro ⟨i,key,inside,hit⟩
    obtain ⟨j,mem,same⟩ := cover.2 i key inside
    exact List.mem_map.mpr ⟨(a,j),List.mem_filterMap.mpr ⟨j,mem,by simp [same s,hit]⟩,rfl⟩

theorem PointerCover.firstPointerMismatch_eq_none (cover : p.PointerCover controls inputs)
    (s : S) :
    p.firstPointerMismatch game required inputs s = none ↔
      p.PointerConsistent game controls required s := by
  have accepts :
      ((p.bindingsAt inputs s).find? (fun pair => (game.step s pair.1).isNone)) = none ↔
        ∀ a, p.HasPointer controls s a → (game.step s a).isSome := by
    rw [List.find?_eq_none]
    simp only [← cover.mem_bindingsAt,List.mem_map,Option.isNone_iff_eq_none,
      Option.isSome_iff_ne_none]
    grind
  unfold firstPointerMismatch PointerConsistent
  simp only
  split
  · rename_i a i found
    simp [← accepts,found]
  · rename_i empty
    rw [and_iff_right (accepts.mp empty)]
    simp [Option.isSome_iff_ne_none,List.find?_eq_none,cover.mem_bindingsAt]
    grind

/-- A rejected witness names a real binding. An unbound witness names a required
action that the game accepts but no allowed pointer input can send. -/
theorem PointerCover.firstPointerMismatch_sound (cover : p.PointerCover controls inputs)
    (s : S) {issue : PointerMismatch K A}
    (hit : p.firstPointerMismatch game required inputs s = some issue) :
    match issue with
    | .unbound a => a ∈ required s ∧ (game.step s a).isSome ∧ ¬ p.HasPointer controls s a
    | .rejected a i => game.step s a = none ∧ i.control ∈ controls ∧
        p.viewport.contains i.value ∧ p.binding.resolve s i = some a := by
  unfold firstPointerMismatch at hit
  simp only at hit
  split at hit
  · rename_i a i found
    cases hit
    have stopped : game.step s a = none := by simpa using List.find?_some found
    obtain ⟨j,mem,eq⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
    obtain ⟨b,ok,eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    exact ⟨stopped,(cover.1 i mem).1,(cover.1 i mem).2,ok⟩
  · obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    have test := List.find?_some found
    simp [cover.mem_bindingsAt] at test
    exact ⟨List.mem_of_find?_eq_some found,test.2,test.1⟩

end Availability

variable [DecidableEq I] [DecidableEq S] [Hashable S] [DecidableEq K]

section MismatchSearch
variable (required : S → List A) (inputs : List (Input Unit K Point2))

/-- Return a shortest accepted click sequence reaching an inconsistent screen.
The opening screen has depth zero. The failing binding is not a setup click. -/
def findPointerMismatch (limit : Nat) :=
  (p.binding.controller game id).findRoute inputs limit fun s =>
    (p.firstPointerMismatch game required inputs s).isSome

/-- Return the shortest accepted setup, the screen it reaches and the first
binding mismatch on that screen. Pass the same cover used for pointer search. -/
def diagnosePointerMismatch (limit : Nat) :=
  (p.binding.controller game id).findStateIssue
    (p.firstPointerMismatch game required inputs) inputs limit

omit [DecidableEq I] in
theorem diagnosePointerMismatch_route (limit : Nat) :
    (p.diagnosePointerMismatch game required inputs limit).route =
      p.findPointerMismatch game required inputs limit :=
  System.findStateIssue_route ..

omit [DecidableEq I] in
theorem diagnosePointerMismatch_found {limit : Nat} {path : List (Input Unit K Point2)}
    {s : S} {issue : PointerMismatch K A}
    (found : p.diagnosePointerMismatch game required inputs limit = .found path s issue) :
    (p.binding.controller game id).endpoint game.initial path = some s ∧
      p.firstPointerMismatch game required inputs s = some issue :=
  (p.binding.controller game id).findStateIssue_found _ inputs limit found

variable {p inputs controls}

omit [DecidableEq I] in
/-- A representative cover preserves the shortest setup length and exclusions
over every in-bounds click with a listed control. -/
theorem PointerCover.findPointerMismatch_sound (cover : p.PointerCover controls inputs)
    (limit : Nat) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧
        ¬ p.PointerConsistent game controls required out.state)
      limit (p.findPointerMismatch game required inputs limit) := by
  apply RouteResult.Spec.transfer (cover.route_sound game limit
    (fun s => (p.firstPointerMismatch game required inputs s).isSome))
  intro path
  simp [Option.isSome_iff_ne_none,cover.firstPointerMismatch_eq_none]

end MismatchSearch

end Gamelib.Panel
