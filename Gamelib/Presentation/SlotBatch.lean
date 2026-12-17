import Gamelib.Core.IndexedSearch
import Gamelib.Presentation.Feedback.CatalogIndex
import Gamelib.Presentation.SlotRef

/-! Bind a list of asset IDs and channels using one catalog index. -/

namespace Gamelib.Catalog

variable {I C : Type} [DecidableEq I] [DecidableEq C] (catalog : Catalog I C)

/-- A channel chosen at runtime and an asset certified for that channel. -/
structure BoundSlot where
  channel : C
  ref : SlotRef catalog channel

variable {catalog} in
def BoundSlot.request (slot : BoundSlot catalog) := (slot.ref.id,slot.channel)

/-- Zero-based position and original request of a rejected binding. -/
structure SlotError (I C : Type) where
  index : Nat
  id : I
  channel : C
  reason : BindingIssue
  deriving Repr, DecidableEq

private def bindRow (lookup : I → C → Option BindingIssue) (eq : lookup = catalog.issue)
    (row : (I × C) × Nat) : Except (SlotError I C) (BoundSlot catalog) :=
  match h : lookup row.1.1 row.1.2 with
  | none => .ok ⟨row.1.2,⟨row.1.1,by rw [← eq,h]⟩⟩
  | some why => .error ⟨row.2,row.1.1,row.1.2,why⟩

-- Number requests as they are visited so a failure never traverses the remaining list.
private def bindRows {X Y E : Type} (f : X × Nat → Except E Y) :
    List X → Nat → List Y → Except E (List Y)
  | [], _, acc => .ok acc.reverse
  | x :: xs, n, acc =>
    match f (x,n) with
    | .error e => .error e
    | .ok y => bindRows f xs (n+1) (y :: acc)

private theorem bindRows_eq {X Y E : Type} (f : X × Nat → Except E Y) (xs : List X)
    (n : Nat) (acc : List Y) :
    bindRows f xs n acc = List.mapM.loop f (xs.zipIdx n) acc := by
  induction xs generalizing n acc with
  | nil => rfl
  | cons x xs ih =>
    rw [bindRows,List.zipIdx_cons,List.mapM.loop]
    cases f (x,n) with
    | error => rfl
    | ok y => exact ih (n+1) (y :: acc)

variable [Ord I] [Std.TransOrd I] [Std.LawfulEqOrd I]

/-- Bind (asset ID, channel) requests in order. Index the catalog once and
stop at the first error. Repeated requests produce separate references. -/
def bindSlots (requests : List (I × C)) : Except (SlotError I C) (List (BoundSlot catalog)) :=
  if requests.isEmpty then .ok [] else
    bindRows (catalog.bindRow catalog.prepare.issue catalog.prepare_eq) requests 0 []

private theorem bindSlots_eq (requests : List (I × C)) :
    catalog.bindSlots requests = requests.zipIdx.mapM (catalog.bindRow catalog.issue rfl) := by
  have aux (lookup : I → C → Option BindingIssue) (eq : lookup = catalog.issue) :
      catalog.bindRow lookup eq = catalog.bindRow catalog.issue rfl := by subst lookup; rfl
  unfold bindSlots
  rw [aux,bindRows_eq]
  split
  · have : requests = [] := List.isEmpty_iff.mp ‹_›
    subst requests
    rfl
  · rfl

theorem bindSlots_ok_iff (requests : List (I × C)) (slots : List (BoundSlot catalog)) :
    catalog.bindSlots requests = .ok slots ↔ slots.map BoundSlot.request = requests := by
  rw [bindSlots_eq]
  suffices ∀ n, (requests.zipIdx n).mapM (catalog.bindRow catalog.issue rfl) = .ok slots ↔
      slots.map BoundSlot.request = requests from this 0
  induction requests generalizing slots with
  | nil => intro n; cases slots <;> simp [pure,Except.pure]
  | cons req rest ih =>
    obtain ⟨key,ch⟩ := req
    intro n
    rw [List.zipIdx_cons,List.mapM_cons]
    rw [bindRow]
    split
    · rename_i ok
      cases slots with
      | nil =>
        cases (rest.zipIdx (n+1)).mapM (catalog.bindRow catalog.issue rfl) <;>
          simp [bind,Except.bind,pure,Except.pure]
      | cons slot slots =>
        obtain ⟨c,⟨k,h⟩⟩ := slot
        rw [List.map_cons,List.cons.injEq,← ih slots (n+1)]
        by_cases same : ch = c
        · subst c
          cases (rest.zipIdx (n+1)).mapM (catalog.bindRow catalog.issue rfl) <;>
            simp [bind,Except.bind,pure,Except.pure,BoundSlot.request,eq_comm]
        · cases (rest.zipIdx (n+1)).mapM (catalog.bindRow catalog.issue rfl) <;>
            simp [bind,Except.bind,pure,Except.pure,BoundSlot.request,same,Ne.symm same]
    · rename_i bad
      cases slots with
      | nil => simp [bind,Except.bind]
      | cons slot slots =>
        obtain ⟨c,⟨k,h⟩⟩ := slot
        simp [bind,Except.bind,BoundSlot.request]
        grind

theorem bindSlots_error_iff (requests : List (I × C)) (err : SlotError I C) :
    catalog.bindSlots requests = .error err ↔
      (requests.zipIdx.findSome? fun ((id,ch),i) =>
        (catalog.issue id ch).map (SlotError.mk i id ch)) = some err := by
  rw [bindSlots_eq]
  generalize requests.zipIdx = rows
  induction rows with
  | nil => simp [pure,Except.pure]
  | cons row rest ih =>
    obtain ⟨⟨id,ch⟩,i⟩ := row
    rw [List.mapM_cons,List.findSome?_cons]
    rw [bindRow]
    split
    · rename_i good
      change catalog.issue id ch = none at good
      simp only [good,Option.map_none]
      rw [← ih]
      cases rest.mapM (catalog.bindRow catalog.issue rfl) <;> simp [bind,Except.bind,pure,Except.pure]
    · rename_i bad
      change catalog.issue id ch = some _ at bad
      simp [bad,bind,Except.bind]

/-- The error points to the original request. All earlier requests were valid. -/
theorem bindSlots_error_at {requests : List (I × C)} {err : SlotError I C}
    (failed : catalog.bindSlots requests = .error err) :
    requests[err.index]? = some (err.id,err.channel) ∧
    catalog.issue err.id err.channel = some err.reason ∧
    ∀ j < err.index, ∀ key ch, requests[j]? = some (key,ch) → catalog.issue key ch = none := by
  rw [bindSlots_error_iff,List.findSome?_eq_some_iff] at failed
  obtain ⟨before,⟨⟨key,ch⟩,i⟩,after,split,hit,prior⟩ := failed
  obtain ⟨reason,issue,rfl⟩ := Option.map_eq_some_iff.mp hit
  have row : requests.zipIdx[before.length]? = some ((key,ch),i) := by
    rw [split,List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [List.getElem?_zipIdx] at row
  simp only [Nat.zero_add,Option.map_eq_some_iff,Prod.mk.injEq] at row
  obtain ⟨_,found,rfl,rfl⟩ := row
  refine ⟨found,issue,?_⟩
  intro j lt k c eq
  have mem : before[j]? = some ((k,c),j) := by
    rw [← List.getElem?_append_left (l₂ := ((key,ch),before.length) :: after) lt,← split]
    simp [eq]
  simpa using prior _ (List.mem_of_getElem? mem)

/-- Report every rejected request using a previously prepared catalog.
Indices start at zero and include successful requests. -/
def Prepared.slotErrors (index : Prepared I C) (requests : List (I × C)) :
    List (SlotError I C) :=
  filterMapIndexed (fun (id,ch) i =>
    (index.issue id ch).map (SlotError.mk i id ch)) 0 requests

/-- Collect every binding error in request order. Each repeated request gets
its own position. Use `bindSlots` to stop at the first error and obtain typed
references on success. -/
def slotErrors (requests : List (I × C)) : List (SlotError I C) :=
  if requests.isEmpty then [] else catalog.prepare.slotErrors requests

omit [DecidableEq I] [Std.TransOrd I] [Std.LawfulEqOrd I] in
theorem prepare_slotErrors (requests : List (I × C)) :
    catalog.prepare.slotErrors requests = catalog.slotErrors requests := by
  cases requests <;> rfl

theorem slotErrors_eq (requests : List (I × C)) :
    catalog.slotErrors requests = requests.zipIdx.filterMap fun ((id,ch),i) =>
      (catalog.issue id ch).map (SlotError.mk i id ch) := by
  rw [← prepare_slotErrors,Prepared.slotErrors,filterMapIndexed_eq,catalog.prepare_eq]

theorem mem_slotErrors (requests : List (I × C)) (err : SlotError I C) :
    err ∈ catalog.slotErrors requests ↔
      requests[err.index]? = some (err.id,err.channel) ∧
      catalog.issue err.id err.channel = some err.reason := by
  rw [slotErrors_eq,List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨id,ch⟩,i⟩,row,hit⟩
    obtain ⟨why,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨List.mem_zipIdx_iff_getElem?.mp row,found⟩
  · obtain ⟨i,id,ch,reason⟩ := err
    rintro ⟨row,hit⟩
    exact ⟨((id,ch),i),List.mem_zipIdx_iff_getElem?.mpr row,Option.map_eq_some_iff.mpr
      ⟨reason,hit,rfl⟩⟩

theorem slotErrors_ordered (requests : List (I × C)) :
    (catalog.slotErrors requests).Pairwise (fun a b => a.index < b.index) := by
  have order : requests.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
    rw [← List.pairwise_map (f := Prod.snd),List.zipIdx_map_snd]
    exact List.pairwise_lt_range' ..
  rw [slotErrors_eq]
  apply order.filterMap
  rintro ⟨⟨id,ch⟩,i⟩ ⟨⟨id',ch'⟩,j⟩ lt a ha b hb
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hb
  exact lt

theorem bindSlots_error_iff_head (requests : List (I × C)) (err : SlotError I C) :
    catalog.bindSlots requests = .error err ↔ (catalog.slotErrors requests).head? = some err := by
  rw [bindSlots_error_iff,slotErrors_eq,List.head?_filterMap]

theorem slotErrors_eq_nil_iff (requests : List (I × C)) :
    catalog.slotErrors requests = [] ↔ ∃ slots, catalog.bindSlots requests = .ok slots := by
  rw [← List.head?_eq_none_iff]
  cases h : catalog.bindSlots requests with
  | error err => simp [(catalog.bindSlots_error_iff_head requests err).mp h]
  | ok refs =>
    simp only [Except.ok.injEq,exists_eq',iff_true]
    cases e : (catalog.slotErrors requests).head? with
    | none => rfl
    | some err =>
      have failed := (catalog.bindSlots_error_iff_head _ err).mpr e
      simp [h] at failed

end Gamelib.Catalog
