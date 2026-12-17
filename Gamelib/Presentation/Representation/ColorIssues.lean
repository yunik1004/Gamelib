import Gamelib.Core.IndexedSearch
import Gamelib.Presentation.Representation.Color

/-! Locate failed visual requirements and show the byte edits for each color rule. -/

namespace Gamelib.RGB

/-- One component of an RGB code. -/
inductive Channel where
  | red | green | blue
  deriving DecidableEq, Repr

def Channel.read (channel : Channel) (color : RGB) : UInt8 :=
  match channel with
  | .red => color.red
  | .green => color.green
  | .blue => color.blue

/-- Replace one channel's current byte with the suggested byte. -/
structure ChannelEdit where
  channel : Channel
  actual : UInt8
  replacement : UInt8
  deriving DecidableEq, Repr

/-- List only changed bytes in red, green, blue order. -/
def editsTo (actual target : RGB) : List ChannelEdit :=
  [Channel.red,.green,.blue].filterMap fun ch =>
    if ch.read actual = ch.read target then none
    else some ⟨ch,ch.read actual,ch.read target⟩

theorem mem_editsTo (actual target : RGB) (ch : Channel) (x y : UInt8) :
    ⟨ch,x,y⟩ ∈ actual.editsTo target ↔ ch.read actual = x ∧ ch.read target = y ∧ x ≠ y := by
  rw [editsTo,List.mem_filterMap]
  constructor
  · rintro ⟨c,_,eq⟩
    split at eq
    · contradiction
    · cases eq
      exact ⟨rfl,rfl,by assumption⟩
  · rintro ⟨rfl,rfl,ne⟩
    exact ⟨ch,by cases ch <;> simp,by simp [ne]⟩

end Gamelib.RGB

namespace Gamelib.VisualRule

/-- The declared value and the requirement that rejected it. -/
inductive Issue (I G M : Type) where
  | id (actual expected : I)
  | geometry (actual expected : G)
  | material (actual expected : M)
  | color (actual expected : RGB)
  | palette (actual : RGB) (allowed : List RGB)
  deriving DecidableEq, Repr

variable {I G M : Type}

/-- Show the edits for this rule alone. For palettes use the first nearest
swatch by squared RGB distance. Empty palettes and other fields give none.
Use `repairColor?` to satisfy the full list of rules. -/
def Issue.channelEdits? : Issue I G M → Option (List RGB.ChannelEdit)
  | .color actual expected => some (actual.editsTo expected)
  | .palette actual allowed => (actual.nearest? allowed).map actual.editsTo
  | _ => none

variable [DecidableEq I] [DecidableEq G] [DecidableEq M]
  (rule : VisualRule I G M RGB) (rules : List (VisualRule I G M RGB))
  (asset : Asset I (Visual G M RGB))

/-- Explain why a single rule rejected the asset. -/
def issue? : Option (Issue I G M) :=
  if rule.accepts asset then none else some <| match rule with
    | .id i => .id asset.id i
    | .geometry g => .geometry asset.content.geometry g
    | .material m => .material asset.content.material m
    | .color c => .color asset.content.color c
    | .palette cs => .palette asset.content.color cs

theorem issue?_eq_none_iff : rule.issue? asset = none ↔ rule.accepts asset := by
  simp [issue?]

/-- For a rejected rule, the edits reach a closest compliant color. If there
are no edits to suggest, no change of color alone can satisfy that rule. -/
theorem channelEdits?_spec {issue : Issue I G M} (found : rule.issue? asset = some issue) :
    let actual := asset.content.color
    match issue.channelEdits? with
    | none => ∀ c, rule.accepts (asset.recolor c) = false
    | some edits => ∃ c, edits = actual.editsTo c ∧ rule.accepts (asset.recolor c) ∧
        ∀ d, rule.accepts (asset.recolor d) → actual.distanceSq c ≤ actual.distanceSq d := by
  unfold issue? at found
  split at found
  · contradiction
  rename_i rejected
  cases found
  cases rule with
  | color c =>
    exact ⟨c,rfl,by simp [accepts,Asset.recolor],by simp [accepts,Asset.recolor]⟩
  | palette cs =>
    have spec := asset.content.color.nearest?_spec cs
    cases hit : asset.content.color.nearest? cs with
    | none =>
      rw [hit] at spec
      simp [Issue.channelEdits?,accepts,Asset.recolor,spec,RGB.nearest?]
    | some c =>
      rw [hit] at spec
      simp only [Issue.channelEdits?,hit,Option.map_some]
      exact ⟨c,rfl,by simpa [accepts,Asset.recolor] using spec.1,
        by simpa [accepts,Asset.recolor] using spec.2⟩
  | _ => exact fun _ => Bool.eq_false_iff.mpr rejected

/-- Keep every failure in input order, including duplicate rules. Indices start at zero. -/
def issues : List (Nat × Issue I G M) :=
  rules.zipIdx.filterMap fun (r,i) => (r.issue? asset).map (i,·)

private def collectIssues :=
  filterMapIndexed (fun r i => (r.issue? asset).map (i,·)) 0 rules

@[csimp] private theorem issues_fast : @issues = @collectIssues := by
  funext I G M _ _ _ rules asset
  rw [collectIssues,filterMapIndexed_eq]
  rfl

theorem mem_issues (i : Nat) (issue : Issue I G M) :
    (i,issue) ∈ issues rules asset ↔
      ∃ r, rules[i]? = some r ∧ r.issue? asset = some issue := by
  simp only [issues,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  apply exists_congr
  intro r
  cases r.issue? asset <;> simp <;> grind

theorem issues_eq_nil_iff : issues rules asset = [] ↔ rules.all (·.accepts asset) := by
  simp only [issues,List.filterMap_eq_nil_iff,Prod.forall,List.mem_zipIdx_iff_getElem?,
    Option.map_eq_none_iff,issue?_eq_none_iff,List.all_eq_true]
  simp only [List.mem_iff_getElem?]
  grind

end Gamelib.VisualRule
