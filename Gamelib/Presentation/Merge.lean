import Gamelib.Presentation.Assembly.Audit

namespace Gamelib

/-- A part conflict means different additions under one ID or deletion against an edit. -/
inductive MergeConflict (I S : Type) where
  | part (id : I)
  | intent (id : I)
  | content (id : I)
  | slot (parent : I) (slot : S)
  deriving Repr, DecidableEq

inductive MergeIssue (I S R : Type) where
  | invalidBase (errors : List (AssetIssue I S))
  | invalidLeft (errors : List (AssetIssue I S))
  | invalidRight (errors : List (AssetIssue I S))
  | conflicts (entries : List (MergeConflict I S))
  | rejected (errors : List (MountIssue I S R))
  deriving Repr, DecidableEq

namespace Assembly

variable {I S D R α : Type} [DecidableEq I] [DecidableEq S] [DecidableEq D]

/-- Select a field when both edits agree or at least one side left it alone.
For optional fields, some none denotes an agreed deletion. -/
def mergeField [DecidableEq α] (base left right : α) : Option α :=
  if left = base then some right
  else if right = base ∨ left = right then some left
  else none

theorem mergeField_iff [DecidableEq α] (base left right value : α) :
    mergeField base left right = some value ↔
      (left = base ∧ value = right) ∨ (right = base ∧ value = left) ∨
      (left = right ∧ value = left) := by
  unfold mergeField
  grind

private def orderKeys [DecidableEq α] (base left right : List α) : List α :=
  (if left = base then right ++ left else left ++ right).eraseDups

private def conflict (field : Option α) (key : MergeConflict I S) :=
  if field.isNone then [key] else []

variable (resolveContent : I → D → D → D → Option D)

/-- Only a disagreement between two edits reaches the project resolver. -/
def mergeContent (id : I) (base left right : D) : Option D :=
  mergeField base left right <|> resolveContent id base left right

omit [DecidableEq I] in
theorem mergeContent_preserves (id : I) {base left right value : D}
    (ok : mergeField base left right = some value) :
    mergeContent resolveContent id base left right = some value := by
  simp [mergeContent,ok]

private def mergeExisting (id : I) (b l r : Part I S D) :
    List (MergeConflict I S) × Option (Part I S D) :=
  let intent := mergeField b.asset.intent l.asset.intent r.asset.intent
  let content := mergeContent resolveContent id b.asset.content l.asset.content r.asset.content
  let slots := orderKeys (b.children.map Mount.slot) (l.children.map Mount.slot)
    (r.children.map Mount.slot)
  let atSlot := fun (p : Part I S D) s => (p.children.find? (·.slot == s)).map Mount.child
  let links := slots.map fun s => (s,mergeField (atSlot b s) (atSlot l s) (atSlot r s))
  let errors := conflict intent (.intent id) ++ conflict content (.content id) ++
    links.flatMap fun (s,v) => conflict v (.slot id s)
  let children := links.filterMap fun (s,v) => v.join.map (Mount.mk s)
  (errors,do return ⟨⟨id,← intent,← content⟩,children⟩)

variable (base left right : Assembly I S D)

private def mergeAt (id : I) : List (MergeConflict I S) × Option (Part I S D) :=
  let b := base.findPart id
  let l := left.findPart id
  let r := right.findPart id
  match mergeField b l r with
  | some part => ([],part)
  | none =>
    match b,l,r with
    | some p,some q,some t => mergeExisting resolveContent id p q t
    | _,_,_ => ([.part id],none)

private def combine : List (MergeConflict I S) × Assembly I S D :=
  if left = base then ([],right)
  else if right = base ∨ left = right then ([],left)
  else
    let ids := orderKeys (base.map (·.asset.id)) (left.map (·.asset.id)) (right.map (·.asset.id))
    let edits := ids.map (base.mergeAt resolveContent left right)
    (edits.flatMap Prod.fst,edits.filterMap Prod.snd)

/-- The resolver receives the ID and the base, left and right contents when
both sides changed the same content differently. Returning none keeps the conflict.
The structural and mount checks run independently of the resolver. -/
def mergeChangesWith (resolveContent : I → D → D → D → Option D)
    (test : R → Asset I D → Bool) (specs : List (MountSpec I S R)) :
    Except (MergeIssue I S R) (Assembly I S D) :=
  match base.issues with
  | e :: es => .error (.invalidBase (e :: es))
  | [] => match left.issues with
    | e :: es => .error (.invalidLeft (e :: es))
    | [] => match right.issues with
      | e :: es => .error (.invalidRight (e :: es))
      | [] =>
        let (errors,result) := base.combine resolveContent left right
        match errors with
        | e :: es => .error (.conflicts (e :: es))
        | [] => match result.audit test specs with
          | e :: es => .error (.rejected (e :: es))
          | [] => .ok result

/-- Combine independent changes by ID, then by intent, content and mount slot.
When both sides change key order, keep left order and append right-only keys.
All three inputs must be structurally valid. Only the result must meet the specs. -/
def mergeChanges (test : R → Asset I D → Bool) (specs : List (MountSpec I S R)) :
    Except (MergeIssue I S R) (Assembly I S D) :=
  base.mergeChangesWith left right (fun _ _ _ _ => none) test specs

variable (resolveContent : I → D → D → D → Option D)
variable (test : R → Asset I D → Bool) (specs : List (MountSpec I S R))

private theorem merge_iff (result : Assembly I S D) :
    base.mergeChangesWith left right resolveContent test specs = .ok result ↔
      base.issues = [] ∧ left.issues = [] ∧ right.issues = [] ∧
      base.combine resolveContent left right = ([],result) ∧ result.audit test specs = [] := by
  unfold mergeChangesWith
  cases base.issues <;> simp
  cases left.issues <;> simp
  cases right.issues <;> simp
  cases h : base.combine resolveContent left right with | mk errors out =>
  cases errors <;> simp
  cases ha : out.audit test specs <;> simp <;> grind

theorem mergeChangesWith_sound {result : Assembly I S D}
    (ok : base.mergeChangesWith left right resolveContent test specs = .ok result) :
    base.issues = [] ∧ left.issues = [] ∧ right.issues = [] ∧
      result.issues = [] ∧ ∀ s ∈ specs, result.Meets test s := by
  obtain ⟨b,l,r,_,passes⟩ := (base.merge_iff left right resolveContent test specs result).mp ok
  exact ⟨b,l,r,(result.audit_iff test specs).mp passes⟩

/-- An unchanged side or two identical edits reproduce the edited list exactly. -/
theorem mergeChangesWith_agree (clean : base.issues = []) (passes : left.audit test specs = []) :
    base.mergeChangesWith base left resolveContent test specs = .ok left ∧
    base.mergeChangesWith left base resolveContent test specs = .ok left ∧
    base.mergeChangesWith left left resolveContent test specs = .ok left := by
  have valid := ((left.audit_iff test specs).mp passes).1
  by_cases h : left = base
  · subst left
    simp [merge_iff,clean,passes,combine]
  · simp [merge_iff,clean,valid,passes,combine,h]

theorem mergeChanges_sound {result : Assembly I S D}
    (ok : base.mergeChanges left right test specs = .ok result) :
    base.issues = [] ∧ left.issues = [] ∧ right.issues = [] ∧
      result.issues = [] ∧ ∀ s ∈ specs, result.Meets test s := by
  exact base.mergeChangesWith_sound left right (fun _ _ _ _ => none) test specs ok

/-- An unchanged side or two identical edits reproduce the edited list exactly. -/
theorem mergeChanges_agree (clean : base.issues = []) (passes : left.audit test specs = []) :
    base.mergeChanges base left test specs = .ok left ∧
    base.mergeChanges left base test specs = .ok left ∧
    base.mergeChanges left left test specs = .ok left := by
  exact base.mergeChangesWith_agree left (fun _ _ _ _ => none) test specs clean passes

end Assembly

namespace Visual

variable {G M C : Type} [DecidableEq G] [DecidableEq M] [DecidableEq C]
    (base left right : Visual G M C)

/-- Merge geometry, material and color independently. A conflict in any field rejects the result. -/
def mergeFields? : Option (Visual G M C) := do
  return ⟨← Assembly.mergeField base.geometry left.geometry right.geometry,
    ← Assembly.mergeField base.material left.material right.material,
    ← Assembly.mergeField base.color left.color right.color⟩

theorem mergeFields_iff (value : Visual G M C) :
    base.mergeFields? left right = some value ↔
      Assembly.mergeField base.geometry left.geometry right.geometry = some value.geometry ∧
      Assembly.mergeField base.material left.material right.material = some value.material ∧
      Assembly.mergeField base.color left.color right.color = some value.color := by
  cases value
  simp [mergeFields?,Option.bind_eq_some_iff]
  grind

end Visual

namespace Audio

variable {C B G : Type} [DecidableEq C] [DecidableEq B] [DecidableEq G]
    (base left right : Audio C B G)

/-- Merge clip, bus and gain independently. A conflict in any field rejects the result. -/
def mergeFields? : Option (Audio C B G) := do
  return ⟨← Assembly.mergeField base.clip left.clip right.clip,
    ← Assembly.mergeField base.bus left.bus right.bus,
    ← Assembly.mergeField base.gain left.gain right.gain⟩

theorem mergeFields_iff (value : Audio C B G) :
    base.mergeFields? left right = some value ↔
      Assembly.mergeField base.clip left.clip right.clip = some value.clip ∧
      Assembly.mergeField base.bus left.bus right.bus = some value.bus ∧
      Assembly.mergeField base.gain left.gain right.gain = some value.gain := by
  cases value
  simp [mergeFields?,Option.bind_eq_some_iff]
  grind

end Audio

end Gamelib
