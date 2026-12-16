import Gamelib.Verification.StateSet
import Std.Data.HashSet
import Gamelib.Interaction.Access

namespace Gamelib.Panel

variable {I S K A E : Type} (p : Panel I S K A)

private abbrev Click (K : Type) := Input Unit K Point2

-- An unbound widget can still intercept input. Keep it distinct from a miss.
private def response (i : Click K) (w : Widget I S K A) : Option (Option A) :=
  if w.frame.contains i.value then some (w.handle i.control i.value) else none

private def profile (i : Click K) := p.widgets.map (response i)

private theorem sameResponse {i j : Click K} (inside : p.viewport.contains i.value)
    (inside' : p.viewport.contains j.value) (same : p.profile i = p.profile j) (s : S) :
    p.top s i.value = p.top s j.value ∧ p.binding.resolve s i = p.binding.resolve s j := by
  have eq := List.map_inj_left.mp same
  have top : p.top s i.value = p.top s j.value := by
    simp only [Panel.top,inside,inside',ite_true,List.findRev?_eq_find?_reverse]
    have agree : ∀ w ∈ p.widgets.reverse,
        (w.visible s && w.frame.contains i.value) = (w.visible s && w.frame.contains j.value) := by
      intro w mem
      have e := eq w (by simpa using mem)
      unfold response at e
      split at e <;> split at e <;> simp_all
    generalize p.widgets.reverse = ws at agree ⊢
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.find?_cons,agree w (by simp),ih (fun x m => agree x (by simp [m]))]
  refine ⟨top,?_⟩
  simp only [binding,top]
  cases h : p.top s j.value with
  | none => rfl
  | some w =>
    simp only [Panel.top,inside',ite_true,List.findRev?_eq_find?_reverse] at h
    have mem := List.mem_of_find?_eq_some h
    have both := List.find?_some h
    have hit := (Bool.and_eq_true_iff.mp both).2
    have e := eq w (by simpa using mem)
    simp only [response,hit,ite_true] at e
    split at e
    · simp [Option.some.inj e]
    · contradiction

private def raw (controls : List K) : List (Click K) :=
  controls.flatMap fun k => (List.range p.viewport.height).flatMap fun y =>
    (List.range p.viewport.width).map fun x => ⟨(),k,p.viewport.offset (x,y)⟩

private theorem raw_mem (controls : List K) (i : Click K) :
    i ∈ p.raw controls ↔ i.control ∈ controls ∧ p.viewport.contains i.value := by
  obtain ⟨⟨⟩,k,x,y⟩ := i
  simp only [raw,List.mem_flatMap,List.mem_map,List.mem_range,Rect.offset,
    Input.mk.injEq,Prod.mk.injEq,Rect.contains,decide_eq_true_eq,true_and]
  constructor
  · rintro ⟨_,mem,dy,hy,dx,hx,rfl,eq⟩
    exact ⟨mem,by omega⟩
  · rintro ⟨mem,inside⟩
    exact ⟨k,mem,y-p.viewport.y,by omega,x-p.viewport.x,by omega,rfl,by omega⟩

variable [DecidableEq A] [Hashable A]

private abbrev Samples (K A : Type) [DecidableEq A] [Hashable A] :=
  Std.HashSet (List (Option (Option A))) × List (Click K)

private def collect (acc : Samples K A) (i : Click K) : Samples K A :=
  let key := p.profile i
  if key ∈ acc.1 then acc else (acc.1.insert key,i :: acc.2)

/-- Scan the viewport once per control, keeping the first input for each distinct
pattern of widget coverage and handler results. Visibility and enabled flags may
change during play. The retained inputs cover every state. -/
def pointerInputs (controls : List K) : List (Input Unit K Point2) :=
  let xs := List.range p.viewport.width
  let ys := List.range p.viewport.height
  let result := controls.foldl (fun acc k =>
    ys.foldl (fun row y => xs.foldl (fun col x =>
      p.collect col ⟨(),k,p.viewport.offset (x,y)⟩) row) acc) ((∅,[]) : Samples K A)
  result.2.reverse

private theorem pointerInputs_eq (controls : List K) :
    p.pointerInputs controls = ((p.raw controls).foldl p.collect (∅,[])).2.reverse := by
  simp only [pointerInputs,raw,List.foldl_flatMap,List.foldl_map]

private def scanRange {α : Type} (n : Nat) (step : α → Nat → α) (init : α) :=
  n.fold (fun i _ acc => step acc i) init

private theorem scanRange_eq {α : Type} (n : Nat) (step : α → Nat → α) (init : α) :
    scanRange n step init = (List.range n).foldl step init := by
  unfold scanRange
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.fold_succ,List.range_succ,ih]

private def scanViewport (controls : List K) : List (Input Unit K Point2) :=
  if p.viewport.width = 0 then [] else
  let result := controls.foldl (fun acc k =>
    scanRange p.viewport.height (fun row y => scanRange p.viewport.width (fun col x =>
      p.collect col ⟨(),k,p.viewport.offset (x,y)⟩) row) acc) ((∅,[]) : Samples K A)
  result.2.reverse

@[csimp] private theorem pointerInputs_fast : @pointerInputs = @scanViewport := by
  funext I S K A p eq hash controls
  unfold scanViewport
  split
  · rename_i empty
    rw [pointerInputs_eq]
    have noRows {α : Type} (xs : List α) :
        (xs.flatMap fun _ => ([] : List (Click K))) = [] := by
      induction xs <;> simp_all
    simp [raw,empty,noRows]
  · simp only [pointerInputs,scanRange_eq]

private theorem collect_spec (xs : List (Click K)) (acc : Samples K A) :
    let result := (xs.foldl p.collect acc).2
    result ⊆ xs ++ acc.2 ∧ acc.2 ⊆ result ∧
    ∀ i ∈ xs, p.profile i ∉ acc.1 → ∃ j ∈ result, p.profile j = p.profile i := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases old : p.profile x ∈ acc.1
    · rw [show p.collect acc x = acc by simp [collect,old]]
      obtain ⟨sub,keep,cover⟩ := ih acc
      refine ⟨fun i m => List.mem_cons_of_mem _ (sub m),keep,?_⟩
      intro i m fresh
      rcases List.mem_cons.mp m with rfl | mem
      · contradiction
      · exact cover i mem fresh
    · rw [show p.collect acc x = (acc.1.insert (p.profile x),x::acc.2) by simp [collect,old]]
      obtain ⟨sub,keep,cover⟩ := ih (acc.1.insert (p.profile x),x::acc.2)
      refine ⟨?_,fun i m => keep (List.mem_cons_of_mem _ m),?_⟩
      · intro i m
        have h := sub m
        simp at h ⊢
        grind
      intro i m fresh
      by_cases same : p.profile x = p.profile i
      · exact ⟨x,keep (by simp),same⟩
      · exact cover i ((List.mem_cons.mp m).resolve_left (by grind)) (by simp [same,fresh])

theorem pointerInputs_mem (controls : List K) {i : Input Unit K Point2}
    (mem : i ∈ p.pointerInputs controls) :
    i.control ∈ controls ∧ p.viewport.contains i.value := by
  rw [pointerInputs_eq,List.mem_reverse] at mem
  apply (p.raw_mem controls i).mp
  simpa using (p.collect_spec (p.raw controls) (∅,[])).1 mem

/-- A click representative must preserve both the hit widget and the binding
when focus restoration depends on which widget sent the action. -/
def HitCover (controls : List K) (inputs : List (Input Unit K Point2)) : Prop :=
  (∀ i ∈ inputs, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
  ∀ i : Input Unit K Point2, i.control ∈ controls → p.viewport.contains i.value →
    ∃ j ∈ inputs, ∀ s, p.hit s j.value = p.hit s i.value ∧
      p.binding.resolve s j = p.binding.resolve s i

theorem pointerInputs_hitCover (controls : List K) :
    p.HitCover controls (p.pointerInputs controls) := by
  refine ⟨fun _ => p.pointerInputs_mem controls,?_⟩
  intro i allowed inside
  obtain ⟨j,mem,eq⟩ := (p.collect_spec (p.raw controls) (∅,[])).2.2 i
    ((p.raw_mem ..).mpr ⟨allowed,inside⟩) (by simp)
  have m : j ∈ p.pointerInputs controls := by rwa [pointerInputs_eq,List.mem_reverse]
  refine ⟨j,m,fun s => ?_⟩
  obtain ⟨top,binding⟩ := p.sameResponse (p.pointerInputs_mem controls m).2 inside eq s
  exact ⟨by simp only [hit,top],binding⟩

variable (game : System S A E) (controls : List K)

/-- A set of in-bounds inputs that reproduces every viewport input on every screen. -/
def PointerCover (inputs : List (Input Unit K Point2)) : Prop :=
  (∀ i ∈ inputs, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
  ∀ i : Input Unit K Point2, i.control ∈ controls → p.viewport.contains i.value →
    ∃ j ∈ inputs, ∀ s, p.binding.resolve s j = p.binding.resolve s i

omit [DecidableEq A] [Hashable A] in
theorem HitCover.pointerCover {p : Panel I S K A} {controls : List K}
    {inputs : List (Input Unit K Point2)} (cover : p.HitCover controls inputs) :
    p.PointerCover controls inputs := by
  refine ⟨cover.1,?_⟩
  intro i key inside
  obtain ⟨j,mem,same⟩ := cover.2 i key inside
  exact ⟨j,mem,fun s => (same s).2⟩

theorem pointerInputs_cover (controls : List K) (i : Input Unit K Point2)
    (allowed : i.control ∈ controls) (inside : p.viewport.contains i.value) :
    ∃ j ∈ p.pointerInputs controls, ∀ s, p.binding.resolve s j = p.binding.resolve s i :=
  (p.pointerInputs_hitCover controls).pointerCover.2 i allowed inside

theorem pointerInputs_complete : p.PointerCover controls (p.pointerInputs controls) :=
  ⟨fun _ => p.pointerInputs_mem controls,p.pointerInputs_cover controls⟩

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

section
variable {p controls}

omit [DecidableEq A] [Hashable A] in
theorem PointerCover.inputCover {inputs : List (Input Unit K Point2)}
    (cover : p.PointerCover controls inputs) :
    (p.binding.controller game id).InputCover
      (fun i => i.control ∈ controls ∧ p.viewport.contains i.value) inputs := by
  refine ⟨cover.1,?_⟩
  rintro i ⟨key,inside⟩
  obtain ⟨j,mem,same⟩ := cover.2 i key inside
  exact ⟨j,mem,fun s => by simp [Binding.controller,same]⟩

omit [DecidableEq A] [Hashable A] in
theorem PointerCover.replay {inputs : List (Input Unit K Point2)}
    (cover : p.PointerCover controls inputs) (path : List (Input Unit K Point2))
    (allowed : ∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) :
    ∃ other, (∀ j ∈ other, j ∈ inputs) ∧ other.length = path.length ∧
      ∀ s, (p.binding.controller game id).runFrom s other =
        (p.binding.controller game id).runFrom s path :=
  (cover.inputCover game).replay path allowed

end

/-- Replace a pointer trace by a trace of the same length, preserving rejection,
the final state and all emitted events from every starting state. -/
theorem pointerInputs_replay (path : List (Input Unit K Point2))
    (allowed : ∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) :
    ∃ other, (∀ j ∈ other, j ∈ p.pointerInputs controls) ∧ other.length = path.length ∧
      ∀ s, (p.binding.controller game id).runFrom s other =
        (p.binding.controller game id).runFrom s path := by
  exact (p.pointerInputs_complete controls).replay game path allowed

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
  (probes : S → List (ActionProbe I K A S E))

/-- Search every viewport coordinate for each control. The path ends before the probe. -/
def findPointerIssue (limit : Nat) :=
  p.findActionIssue game probes (p.pointerInputs controls) limit

section
variable {p controls}

omit [Hashable A] [DecidableEq I] [DecidableEq A] in
/-- Search representative inputs for a state predicate while preserving shortest
paths and exclusions over every coordinate in the viewport. -/
theorem PointerCover.route_sound {inputs : List (Input Unit K Point2)}
    (cover : p.PointerCover controls inputs) (limit : Nat) (goal : S → Bool) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧ goal out.state)
      limit ((p.binding.controller game id).findRoute inputs limit goal) :=
  (cover.inputCover game).route_sound limit goal

omit [Hashable A] in
theorem PointerCover.sound {inputs : List (Input Unit K Point2)}
    (cover : p.PointerCover controls inputs) (limit : Nat) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧
        ∃ test ∈ probes out.state, ¬ p.ActionWorks game out.state test)
      limit (p.findActionIssue game probes inputs limit) := by
  apply RouteResult.Spec.transfer (cover.route_sound game limit
    (fun s => (p.firstActionIssue game s probes).isSome))
  intro path
  simp [Option.isSome_iff_ne_none,firstActionIssue_none_iff]

end

theorem findPointerIssue_sound (limit : Nat) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧
        ∃ test ∈ probes out.state, ¬ p.ActionWorks game out.state test)
      limit (p.findPointerIssue game controls probes limit) := by
  exact (p.pointerInputs_complete controls).sound game probes limit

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

namespace Gamelib.Panel
section ClickChecks
variable {I S K A E R : Type} (p : Panel I S K A) (game : System S A E)

/-- Response at one exact coordinate. A miss includes points outside the viewport.
A disabled or unbound top widget intercepts the click. -/
inductive ClickOutcome (I A R : Type) where
  | miss
  | disabled (widget : I)
  | unbound (widget : I)
  | rejected (widget : I) (action : A)
  | activate (widget : I) (action : A) (result : R)
  deriving Repr, DecidableEq

structure ClickMismatch (I K A R : Type) where
  input : Input Unit K Point2
  expected : ClickOutcome I A R
  actual : ClickOutcome I A R
  deriving Repr, DecidableEq

variable (observe : Change S E → R)

/-- Record the top widget and action even when several widgets or actions
produce the same game change. Select the state fields or signals to compare. -/
def clickOutcome (s : S) (i : Input Unit K Point2) : ClickOutcome I A R :=
  match p.top s i.value with
  | none => .miss
  | some w =>
    if w.enabled s then
      match w.handle i.control i.value with
      | none => .unbound w.id
      | some a =>
        match game.step s a with
        | none => .rejected w.id a
        | some out => .activate w.id a (observe out)
    else .disabled w.id

/-- The hit test and binding agree with the reported widget and action.
Only an accepted click contributes a change to the controller replay. -/
theorem clickOutcome_sound (s : S) (i : Input Unit K Point2) :
    let step := (p.binding.controller game id).step s i
    match p.clickOutcome game observe s i with
    | .miss => p.top s i.value = none ∧ step = none
    | .disabled w => (p.top s i.value).map Widget.id = some w ∧
        p.hit s i.value = none ∧ step = none
    | .unbound w => p.hit s i.value = some w ∧ p.binding.resolve s i = none ∧ step = none
    | .rejected w a => p.hit s i.value = some w ∧ p.binding.resolve s i = some a ∧
        game.step s a = none ∧ step = none
    | .activate w a r => p.hit s i.value = some w ∧ p.binding.resolve s i = some a ∧
        ∃ out, game.step s a = some out ∧ step = some out ∧ observe out = r := by
  cases top : p.top s i.value with
  | none => simp [clickOutcome,Binding.controller,binding,top]
  | some w =>
    cases enabled : w.enabled s with
    | false => simp [clickOutcome,Binding.controller,binding,hit,top,enabled,guard,failure]
    | true =>
      cases handle : w.handle i.control i.value with
      | none => simp [clickOutcome,Binding.controller,binding,hit,top,enabled,guard,handle]
      | some a =>
        cases step : game.step s a <;>
          simp [clickOutcome,Binding.controller,binding,hit,top,enabled,guard,handle,step]

variable [DecidableEq I] [DecidableEq A] [DecidableEq R]
  (expected : S → List (Input Unit K Point2 × ClickOutcome I A R))

/-- Test the listed coordinates independently on the same screen, in list order. -/
def firstClickMismatch (s : S) : Option (ClickMismatch I K A R) :=
  (expected s).findSome? fun (i,want) =>
    let actual := p.clickOutcome game observe s i
    if actual = want then none else some ⟨i,want,actual⟩

theorem firstClickMismatch_eq_none (s : S) :
    p.firstClickMismatch game observe expected s = none ↔
      ∀ i want, (i,want) ∈ expected s → p.clickOutcome game observe s i = want := by
  simp [firstClickMismatch,List.findSome?_eq_none_iff,Prod.forall]

theorem firstClickMismatch_spec {s : S} {issue : ClickMismatch I K A R}
    (found : p.firstClickMismatch game observe expected s = some issue) :
    issue.actual = p.clickOutcome game observe s issue.input ∧
    issue.actual ≠ issue.expected ∧
    ∃ prior rest, expected s = prior ++ (issue.input,issue.expected) :: rest ∧
      ∀ i want, (i,want) ∈ prior → p.clickOutcome game observe s i = want := by
  obtain ⟨prior,⟨i,want⟩,rest,eq,fail,passed⟩ := List.findSome?_eq_some_iff.mp found
  simp at fail
  obtain ⟨ne,rfl⟩ := fail
  exact ⟨rfl,ne,prior,rest,eq,by simpa [Prod.forall] using passed⟩

variable [DecidableEq S] [Hashable S] [DecidableEq K] (inputs : List (Input Unit K Point2))

/-- Find a shortest accepted setup reaching a screen with a wrong click response.
The opening screen has depth zero. Probe coordinates need not occur in the setup inputs. -/
def diagnoseClickMismatch (limit : Nat) :=
  (p.binding.controller game id).findStateIssue
    (p.firstClickMismatch game observe expected) inputs limit

theorem diagnoseClickMismatch_found {limit : Nat} {path : List (Input Unit K Point2)}
    {s : S} {issue : ClickMismatch I K A R}
    (found : p.diagnoseClickMismatch game observe expected inputs limit = .found path s issue) :
    (p.binding.controller game id).endpoint game.initial path = some s ∧
      p.firstClickMismatch game observe expected s = some issue :=
  (p.binding.controller game id).findStateIssue_found _ inputs limit found

variable {p inputs} {controls : List K}

/-- A cover preserves shortest setups and exclusions over all viewport coordinates.
Only the destination checks listed in the requirements contribute failures. -/
theorem PointerCover.diagnoseClickMismatch_sound (cover : p.PointerCover controls inputs)
    (limit : Nat) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧
        ∃ i want, (i,want) ∈ expected out.state ∧ p.clickOutcome game observe out.state i ≠ want)
      limit (p.diagnoseClickMismatch game observe expected inputs limit).route := by
  rw [diagnoseClickMismatch,System.findStateIssue_route]
  apply RouteResult.Spec.transfer (cover.route_sound game limit
    (fun s => (p.firstClickMismatch game observe expected s).isSome))
  intro path
  simp [Option.isSome_iff_ne_none,firstClickMismatch_eq_none]

/-- Every listed check passes after any allowed setup within the certified bound,
including setups that use coordinates omitted by the representative cover. -/
theorem PointerCover.diagnoseClickMismatch_clear (cover : p.PointerCover controls inputs)
    {limit : Nat} {path : List (Input Unit K Point2)}
    (bound : (p.diagnoseClickMismatch game observe expected inputs limit).route.ExcludesThrough
      limit path.length)
    (allowed : ∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value)
    {out : Change S E} (run : (p.binding.controller game id).replay path = some out)
    {i : Input Unit K Point2} {want : ClickOutcome I A R} (listed : (i,want) ∈ expected out.state) :
    p.clickOutcome game observe out.state i = want := by
  apply Classical.byContradiction
  intro bad
  exact (cover.diagnoseClickMismatch_sound game observe expected limit).excludes bound
    (Nat.le_refl _) ⟨allowed,out,run,i,want,listed,bad⟩

end ClickChecks

end Gamelib.Panel

namespace Gamelib

/-- Regions use absolute coordinates. The first containing region decides the
action, even if it returns none. The fallback handles the rest of the frame. -/
structure RegionWidget (I S K A : Type) where
  id : I
  frame : Rect
  visible : S → Bool := fun _ => true
  enabled : S → Bool := fun _ => true
  regions : List (Rect × (K → Option A)) := []
  fallback : K → Option A := fun _ => none

structure RegionPanel (I S K A : Type) where
  viewport : Rect
  widgets : List (RegionWidget I S K A)

variable {I S K A E : Type}

def RegionWidget.toWidget (w : RegionWidget I S K A) : Widget I S K A where
  id := w.id
  frame := w.frame
  visible := w.visible
  enabled := w.enabled
  handle k pt :=
    match w.regions.find? (fun r => r.1.contains pt) with
    | some r => r.2 k
    | none => w.fallback k

namespace RegionPanel

variable (layout : RegionPanel I S K A)

def panel : Panel I S K A := ⟨layout.viewport,layout.widgets.map RegionWidget.toWidget⟩

private def edges :=
  layout.widgets.flatMap fun w => w.frame :: w.regions.map Prod.fst

private theorem profile_eq {pt q : Point2} (key : K)
    (same : ∀ r ∈ layout.edges, r.contains q = r.contains pt) :
    layout.panel.profile ⟨(),key,q⟩ = layout.panel.profile ⟨(),key,pt⟩ := by
  apply List.map_inj_left.mpr
  intro w mem
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp mem
  have frame := same v.frame (List.mem_flatMap.mpr ⟨v,m,by simp⟩)
  have agree : ∀ r ∈ v.regions, r.1.contains q = r.1.contains pt := fun r h =>
    same r.1 (List.mem_flatMap.mpr ⟨v,m,List.mem_cons_of_mem _ (List.mem_map_of_mem h)⟩)
  have eq : v.regions.find? (fun r => r.1.contains q) =
      v.regions.find? (fun r => r.1.contains pt) := by
    generalize v.regions = rs at agree ⊢
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.find?_cons,agree r (by simp),ih (fun x h => agree x (by simp [h]))]
  simp only [Panel.response,RegionWidget.toWidget,frame,eq]
  cases v.regions.find? (fun r => r.1.contains pt) <;> rfl

section
variable [DecidableEq I] [DecidableEq A] (s : S) (id : I) (key : K) (expected : A) (size : Point2)

private def hits (pt : Point2) :=
  (layout.panel.diagnose s ⟨id,key,pt,expected⟩).isNone

/-- The viewport, widget frames and handler regions partition pointer responses. -/
def inputRegions : List Rect := layout.viewport :: layout.edges

private theorem hits_stable :
    Rect.RegionTest layout.inputRegions (layout.hits s id key expected) := by
  intro a b same
  have view := same layout.viewport (by simp [inputRegions])
  have profile := layout.profile_eq key (pt := b) (q := a)
    (fun r mem => same r (List.mem_cons_of_mem _ mem))
  apply Bool.eq_iff_iff.mpr
  simp only [hits,Option.isNone_iff_eq_none,Panel.diagnose_iff]
  cases ha : layout.viewport.contains a with
  | false =>
    have hb := view.symm.trans ha
    simp [Panel.top,panel,ha,hb]
  | true =>
    obtain ⟨top,eq⟩ := layout.panel.sameResponse
      (i := ⟨(),key,a⟩) (j := ⟨(),key,b⟩) ha (view.symm.trans ha) profile s
    rw [top,eq]

theorem diagnose_stable :
    Rect.RegionTest layout.inputRegions (fun pt =>
      (layout.panel.diagnose s ⟨id,key,pt,expected⟩).isNone) :=
  layout.hits_stable s id key expected

/-- Representative points inside a proposed target, including portions outside
the viewport. Samples follow increasing y, then increasing x. -/
def areaSamples (area : Rect) : List Point2 :=
  area.samplePoints layout.inputRegions

omit [DecidableEq I] [DecidableEq A] in
theorem areaSamples_inside {area : Rect} {pt : Point2} (mem : pt ∈ layout.areaSamples area) :
    area.contains pt := Rect.samplePoints_inside mem

theorem areaSamples_cover (area : Rect) {pt : Point2} (inside : area.contains pt) :
    ∃ q ∈ layout.areaSamples area, q.1 ≤ pt.1 ∧ q.2 ≤ pt.2 ∧
      ((layout.panel.diagnose s ⟨id,key,q,expected⟩).isNone =
        (layout.panel.diagnose s ⟨id,key,pt,expected⟩).isNone) := by
  obtain ⟨q,mem,x,y,same⟩ := area.samplePoints_cover layout.inputRegions inside
  exact ⟨q,mem,x,y,layout.hits_stable s id key expected q pt same⟩

/-- Search for an action area using only frame and region boundaries. -/
def actionArea : Option Rect := do
  let frame ← layout.panel.activeFrame s id
  frame.findRegionPatch layout.inputRegions size (layout.hits s id key expected)

theorem actionArea_spec :
    match layout.actionArea s id key expected size with
    | some area => layout.panel.ActionArea s id key expected size area
    | none => ∀ area, ¬ layout.panel.ActionArea s id key expected size area := by
  unfold actionArea Panel.activeFrame
  cases valid : layout.panel.valid with
  | false => simp [guard,failure,Panel.ActionArea,valid]
  | true =>
    cases h : layout.panel.widgets.find? fun w => w.id == id with
    | none => simp [guard,failure,Panel.ActionArea,valid,h]
    | some w =>
      by_cases live : w.visible s ∧ w.enabled s
      · have spec := w.frame.findRegionPatch_spec _ size _ (layout.hits_stable s id key expected)
        simp [guard,failure,live.1,live.2]
        cases found : w.frame.findRegionPatch layout.inputRegions size
            (layout.hits s id key expected) <;> rw [found] at spec <;>
          simpa [Panel.ActionArea,valid,h,live.1,live.2,Rect.Patch,hits,Panel.diagnose_iff] using spec
      · simp [guard,failure,Panel.ActionArea,valid,h,live]
        exact fun _ v e => (live ⟨v,e⟩).elim

theorem actionArea_iff :
    (layout.actionArea s id key expected size).isSome ↔
      ∃ area, layout.panel.ActionArea s id key expected size area := by
  have spec := layout.actionArea_spec s id key expected size
  cases h : layout.actionArea s id key expected size <;> rw [h] at spec
  · exact iff_of_false (by simp) (fun ⟨a,ok⟩ => spec a ok)
  · exact iff_of_true rfl ⟨_,spec⟩

/-- Largest multiple of the base dimensions, reusing sampled responses across scales. -/
def largestActionArea : Option (Nat × Rect) :=
  (layout.panel.activeFrame s id).bind fun frame =>
    frame.largestRegionPatch layout.inputRegions size (layout.hits s id key expected)

theorem largestActionArea_spec :
    Rect.LargestSpec size (layout.panel.ActionArea s id key expected)
      (layout.largestActionArea s id key expected size) :=
  layout.panel.largestOnFrame_spec s id key expected size _ (fun frame =>
    frame.largestRegionPatch_spec _ size _ (layout.hits_stable s id key expected))

/-- Check a probe against the game step and a boundary-based area search. -/
def actionWorks (game : System S A E) (q : ActionProbe I K A S E) : Bool :=
  (layout.actionArea s q.widget q.control q.expected q.size).isSome &&
    (game.step s q.expected).any q.accepts

theorem actionWorks_iff (game : System S A E) (q : ActionProbe I K A S E) :
    layout.actionWorks s game q ↔ layout.panel.ActionWorks game s q := by
  unfold actionWorks Panel.ActionWorks
  rw [Bool.and_eq_true,actionArea_iff]
  cases game.step s q.expected <;> simp

end

variable [DecidableEq A] [Hashable A] (game : System S A E) (controls : List K)

private def candidates : List (Input Unit K Point2) :=
  let pts := layout.viewport.samplePoints layout.edges
  controls.flatMap fun k => pts.map fun pt => ⟨(),k,pt⟩

/-- Sample only at frame and region boundaries. The number of samples is
independent of screen resolution for a fixed number of rectangles. -/
def pointerInputs : List (Input Unit K Point2) :=
  ((layout.candidates controls).foldl layout.panel.collect (∅,[])).2.reverse

private def scanLayout : List (Input Unit K Point2) :=
  if controls.isEmpty then [] else
  let axes := layout.viewport.sampleAxes layout.edges
  let panel := layout.panel
  let result := controls.foldl (fun acc k =>
    axes.foldl (fun row pt => panel.collect row ⟨(),k,pt⟩) acc) ((∅,[]) : Panel.Samples K A)
  result.2.reverse

@[csimp] private theorem pointerInputs_fast : @pointerInputs = @scanLayout := by
  funext I S K A layout eq hash controls
  cases controls with
  | nil => rfl
  | cons k ks =>
    simp only [pointerInputs,candidates,scanLayout,List.isEmpty_cons,Bool.false_eq_true,
      ↓reduceIte,Rect.foldl_sampleAxes,List.foldl_flatMap,List.foldl_map]

theorem pointerInputs_hitCover : layout.panel.HitCover controls (layout.pointerInputs controls) := by
  have spec := layout.panel.collect_spec (layout.candidates controls) (∅,[])
  have subset : layout.pointerInputs controls ⊆ layout.candidates controls := by
    intro i h
    simp only [pointerInputs,List.mem_reverse] at h
    simpa using spec.1 h
  have valid : ∀ i ∈ layout.pointerInputs controls,
      i.control ∈ controls ∧ layout.viewport.contains i.value := by
    intro i h
    obtain ⟨k,mem,points⟩ := List.mem_flatMap.mp (subset h)
    obtain ⟨pt,hit,rfl⟩ := List.mem_map.mp points
    exact ⟨mem,Rect.samplePoints_inside hit⟩
  refine ⟨valid,?_⟩
  rintro ⟨⟨⟩,k,pt⟩ allowed inside
  obtain ⟨q,mem,_,_,same⟩ := layout.viewport.samplePoints_cover layout.edges inside
  have candidate : (⟨(),k,q⟩ : Input Unit K Point2) ∈ layout.candidates controls :=
    List.mem_flatMap.mpr ⟨k,allowed,List.mem_map.mpr ⟨q,mem,rfl⟩⟩
  obtain ⟨j,hit,eq⟩ := spec.2.2 _ candidate (by simp)
  have kept : j ∈ layout.pointerInputs controls := List.mem_reverse.mpr hit
  refine ⟨j,kept,fun s => ?_⟩
  obtain ⟨top,binding⟩ := layout.panel.sameResponse (valid j kept).2 inside
    (eq.trans (layout.profile_eq k same)) s
  exact ⟨by simp only [Panel.hit,top],binding⟩

theorem pointerInputs_complete : layout.panel.PointerCover controls (layout.pointerInputs controls) :=
  (layout.pointerInputs_hitCover controls).pointerCover

variable [DecidableEq I] [DecidableEq S] [Hashable S] [DecidableEq K]
  (probes : S → List (ActionProbe I K A S E))

/-- Find a shortest pointer replay to any focus candidate without enough
exposed area. Invalid layouts and zero dimensions return no search result. -/
def findPointerGap (size : Point2) (limit : Nat) :
    Option (RouteResult (Input Unit K Point2)) := do
  let test ← layout.panel.pointerGapTest size
  return (layout.panel.binding.controller game id).findRoute
    (layout.pointerInputs controls) limit fun s => (test s).isSome

theorem findPointerGap_sound (size : Point2) (limit : Nat) :
    match layout.findPointerGap game controls size limit with
    | none => ¬ (layout.panel.valid ∧ 0 < size.1 ∧ 0 < size.2)
    | some result =>
      layout.panel.valid ∧ 0 < size.1 ∧ 0 < size.2 ∧
      RouteResult.Spec (fun path =>
        (∀ i ∈ path, i.control ∈ controls ∧ layout.viewport.contains i.value) ∧
        ∃ out, (layout.panel.binding.controller game id).replay path = some out ∧
          ∃ widget ∈ layout.panel.focusOrder out.state, ∀ r,
            ¬ layout.viewport.Patch size
              (fun pt => decide (layout.panel.hit out.state pt = some widget)) r)
        limit result := by
  unfold findPointerGap
  cases ready : layout.panel.pointerGapTest size with
  | none => exact (layout.panel.pointerGapTest_none_iff size).mp ready
  | some test =>
    have valid : layout.panel.valid ∧ 0 < size.1 ∧ 0 < size.2 := by
      apply Decidable.byContradiction
      intro invalid
      have := (layout.panel.pointerGapTest_none_iff size).mpr invalid
      simp [ready] at this
    refine ⟨valid.1,valid.2.1,valid.2.2,?_⟩
    apply RouteResult.Spec.transfer ((layout.pointerInputs_complete controls).route_sound
      game limit (fun s => (test s).isSome))
    intro path
    simp only [layout.panel.pointerGapTest_iff size ready]
    rfl

/-- Find a shortest failing replay across all viewport positions. -/
def findPointerIssue (limit : Nat) :=
  (layout.panel.binding.controller game id).findRoute (layout.pointerInputs controls) limit
    (fun s => !(probes s).all (layout.actionWorks s game))

theorem findPointerIssue_sound (limit : Nat) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ layout.viewport.contains i.value) ∧
      ∃ out, (layout.panel.binding.controller game id).replay path = some out ∧
        ∃ test ∈ probes out.state, ¬ layout.panel.ActionWorks game out.state test)
      limit (layout.findPointerIssue game controls probes limit) := by
  have goal : (fun s => !(probes s).all (layout.actionWorks s game)) =
      (fun s => (layout.panel.firstActionIssue game s probes).isSome) := by
    funext s
    apply Bool.eq_iff_iff.mpr
    simp [Option.isSome_iff_ne_none,Panel.firstActionIssue_none_iff,actionWorks_iff,
      ← Bool.not_eq_true]
  unfold findPointerIssue
  rw [goal]
  exact (layout.pointerInputs_complete controls).sound game probes limit

end RegionPanel

/-- One required pointer response in a particular screen state. -/
structure PointerTarget (I S K A : Type) where
  layout : RegionPanel I S K A
  state : S
  widget : I
  control : K
  expected : A

namespace PointerTarget

variable {I S K A : Type} [DecidableEq I] [DecidableEq A]
    (first : PointerTarget I S K A) (others : List (PointerTarget I S K A))
    (bounds : Rect) (size : Point2)

private def regions (t : PointerTarget I S K A) := t.layout.inputRegions

private def accepts (t : PointerTarget I S K A) : Point2 → Bool :=
  if t.layout.panel.valid then t.layout.hits t.state t.widget t.control t.expected
  else fun _ => false

private def sharedTest : Point2 → Bool :=
  let tests := (first :: others).map accepts
  fun p => tests.all (· p)

private theorem sharedTest_iff (pt : Point2) :
    first.sharedTest others pt ↔ ∀ t ∈ first :: others, t.layout.panel.valid ∧
      (t.layout.panel.top t.state pt).map Widget.id = some t.widget ∧
      t.layout.panel.binding.resolve t.state ⟨(),t.control,pt⟩ = some t.expected := by
  simp only [sharedTest,List.all_map,List.all_eq_true,Function.comp_apply]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  cases h : t.layout.panel.valid <;> simp [accepts,h,RegionPanel.hits,Panel.diagnose_iff]

private theorem shared_stable :
    Rect.RegionTest ((first :: others).flatMap regions) (first.sharedTest others) := by
  intro p q same
  apply Bool.eq_iff_iff.mpr
  simp only [sharedTest,List.all_map,List.all_eq_true,Function.comp_apply]
  have eq : ∀ t ∈ first :: others, t.accepts p = t.accepts q := by
    intro t mem
    unfold accepts
    split
    · exact t.layout.hits_stable t.state t.widget t.control t.expected p q
        fun r hr => same r (List.mem_flatMap.mpr ⟨t,mem,hr⟩)
    · rfl
  exact forall_congr' fun t => forall_congr' fun ht => by rw [eq t ht]

/-- Every pixel must reach each target's widget and dispatch its requested action. -/
def SharedArea (area : Rect) : Prop :=
  area.width = size.1 ∧ area.height = size.2 ∧ bounds.fits area ∧
    ∀ pt, area.contains pt → ∀ t ∈ first :: others, t.layout.panel.valid ∧
      (t.layout.panel.top t.state pt).map Widget.id = some t.widget ∧
      t.layout.panel.binding.resolve t.state ⟨(),t.control,pt⟩ = some t.expected

private theorem shared_eq :
    (fun s => bounds.Patch s (first.sharedTest others)) = first.SharedArea others bounds := by
  funext s area
  simp only [Rect.Patch,SharedArea,sharedTest_iff]

/-- Find one fixed input rectangle that works across all supplied layouts and states. -/
def sharedArea : Option Rect :=
  bounds.findRegionPatch ((first :: others).flatMap regions) size (first.sharedTest others)

theorem sharedArea_spec :
    match first.sharedArea others bounds size with
    | some area => first.SharedArea others bounds size area
    | none => ∀ area, ¬ first.SharedArea others bounds size area := by
  rw [← first.shared_eq others bounds]
  exact bounds.findRegionPatch_spec _ size _ (first.shared_stable others)

/-- Maximize a shared target in positive integer multiples of the given size. -/
def largestSharedArea : Option (Nat × Rect) :=
  bounds.largestRegionPatch ((first :: others).flatMap regions) size (first.sharedTest others)

theorem largestSharedArea_spec :
    Rect.LargestSpec size (first.SharedArea others bounds)
      (first.largestSharedArea others bounds size) := by
  rw [← first.shared_eq others bounds]
  exact bounds.largestRegionPatch_spec _ size _ (first.shared_stable others)

end PointerTarget

namespace RegionPanel

variable {I S K A E : Type} (layout : RegionPanel I S K A) (game : System S A E)
    (controls : List K)

/-- Reach a screen using any in-viewport coordinates, including the empty replay. -/
def PointerReached (bound : Option Nat) (s : S) : Prop :=
  ∃ path : List (Input Unit K Point2),
    (∀ i ∈ path, i.control ∈ controls ∧ layout.viewport.contains i.value) ∧
    (∀ n, bound = some n → path.length ≤ n) ∧
    (layout.panel.binding.controller game id).endpoint game.initial path = some s

variable [DecidableEq A] [Hashable A]

theorem pointerReached_iff (bound : Option Nat) (s : S) :
    layout.PointerReached game controls bound s ↔
      (layout.panel.binding.controller game id).ReachedBy (layout.pointerInputs controls) bound s := by
  have cover := layout.pointerInputs_complete controls
  constructor
  · rintro ⟨path,allowed,short,run⟩
    obtain ⟨other,mem,len,same⟩ := cover.replay game path allowed
    refine ⟨other,mem,fun n h => len ▸ short n h,?_⟩
    change (layout.panel.binding.controller game id).endpoint game.initial other = _
    rwa [System.endpoint_eq,same,← System.endpoint_eq]
  · rintro ⟨path,mem,short,run⟩
    exact ⟨path,fun i h => cover.1 i (mem i h),short,run⟩

variable [DecidableEq I] (widget : I) (key : K) (expected : A)

omit [Hashable A] in
/-- One rectangle dispatches the requested action after every allowed successful replay. -/
def ReachableArea (bound : Option Nat) (size : Point2) (area : Rect) : Prop :=
  area.width = size.1 ∧ area.height = size.2 ∧ layout.viewport.fits area ∧
    ∀ pt, area.contains pt → ∀ s, layout.PointerReached game controls bound s →
      layout.panel.valid ∧ (layout.panel.top s pt).map Widget.id = some widget ∧
      layout.panel.binding.resolve s ⟨(),key,pt⟩ = some expected

private def allHits (states : List S) : Point2 → Bool :=
  if layout.panel.valid then fun p => states.all fun s => layout.hits s widget key expected p
  else fun _ => false

omit [Hashable A] in
private theorem allHits_stable (states : List S) :
    Rect.RegionTest layout.inputRegions (layout.allHits widget key expected states) := by
  intro p q same
  unfold allHits
  split
  · exact congrArg (List.all states) (funext fun s => layout.hits_stable s widget key expected p q same)
  · rfl

variable [DecidableEq S] [Hashable S] (size : Point2) (limit : Nat)

/-- Find the largest fixed target usable after pointer play. Controls restrict the
replays. The target key itself need not be one of those controls. -/
def largestReachableArea : StateReport (Option (Nat × Rect)) :=
  let controller := layout.panel.binding.controller game id
  (controller.checkedStates (layout.pointerInputs controls) limit).map fun states =>
    layout.viewport.largestRegionPatch layout.inputRegions size
      (layout.allHits widget key expected states)

theorem largestReachableArea_spec :
    StateReport.Spec limit (fun bound =>
      Rect.LargestSpec size (layout.ReachableArea game controls widget key expected bound))
      (layout.largestReachableArea game controls widget key expected size limit) := by
  unfold largestReachableArea
  apply StateReport.Spec.map ((layout.panel.binding.controller game id).checkedStates_sound
    (layout.pointerInputs controls) limit)
  intro bound states cert
  have mem : ∀ s, s ∈ states ↔ layout.PointerReached game controls bound s :=
    fun s => (cert s).trans (layout.pointerReached_iff game controls bound s).symm
  have start : layout.PointerReached game controls bound game.initial :=
    ⟨[],by simp,by simp,rfl⟩
  have eq : layout.ReachableArea game controls widget key expected bound =
      (fun dims => layout.viewport.Patch dims (layout.allHits widget key expected states)) := by
    funext dims area
    cases h : layout.panel.valid with
    | true =>
      simp [ReachableArea,Rect.Patch,allHits,h,hits,Panel.diagnose_iff,mem]
    | false =>
      have impossible : ¬ (∀ s, ¬layout.PointerReached game controls bound s) := fun h => h _ start
      simp [ReachableArea,Rect.Patch,allHits,h,impossible]
  rw [eq]
  exact layout.viewport.largestRegionPatch_spec _ size _ (layout.allHits_stable widget key expected states)

end RegionPanel
end Gamelib
