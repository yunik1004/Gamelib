import Gamelib.Core.Grouping.FirstConflict
import Gamelib.Verification.Dialogue
import Gamelib.Presentation.Localization

namespace Gamelib.Dialogue

/-- The page line has no action. Each visible reply carries its input ID. -/
structure TextRow (A K : Type) where
  action : Option A
  key : K
  deriving DecidableEq, Repr

/-- Bind values and display budgets to the state before the player responds. -/
structure TextPlan (N S A L K V : Type) where
  catalog : Localizer L K V
  locales : List L
  value : N × S → L → TextRow A K → V → Option String
  measure : N × S → L → TextRow A K → String → Nat
  limit : N × S → L → TextRow A K → Nat

inductive TextIssue (A L K V : Type) where
  | menu (reason : Problem A)
  | noLocales
  | display (locale : L) (row : TextRow A K) (reason : TextError V)
  deriving DecidableEq, Repr

variable {N S A P K R E L V : Type}

def TextPlan.render (plan : TextPlan N S A L K V) (s : N × S) (l : L) (row : TextRow A K) :=
  plan.catalog.render l row.key (plan.value s l row) (plan.measure s l row) (plan.limit s l row)

namespace Script
variable (d : Script N S A P K R E)

/-- Display order includes the prompt even when the page ends the dialogue. -/
def visibleText (s : N × S) : List (TextRow A K) :=
  ⟨none,(d.line s.1).2⟩ :: (d.choices s).map fun (a,k) => ⟨some a,k⟩

variable [DecidableEq A] (actions : List A) (plan : TextPlan N S A L K V)

private def rowIssue? (s : N × S) (l : L) (row : TextRow A K) : Option (TextIssue A L K V) :=
  match plan.render s l row with
  | .ok _ => none
  | .error reason => some (.display l row reason)

/-- Diagnose the menu first, then inspect locales and visible rows in order. -/
def textIssue? (s : N × S) : Option (TextIssue A L K V) :=
  match d.problem? actions s with
  | some reason => some (.menu reason)
  | none =>
    if plan.locales.isEmpty then some .noLocales
    else plan.locales.findSome? fun l => (d.visibleText s).findSome? (rowIssue? plan s l)

theorem textIssue_none (s : N × S) :
    d.textIssue? actions plan s = none ↔
      d.problem? actions s = none ∧ plan.locales ≠ [] ∧
      ∀ l ∈ plan.locales, ∀ row ∈ d.visibleText s, ∃ text, plan.render s l row = .ok text := by
  have ok (l) (row) : rowIssue? plan s l row = none ↔ ∃ text, plan.render s l row = .ok text := by
    unfold rowIssue?
    cases plan.render s l row <;> simp
  cases h : d.problem? actions s with
  | some reason => simp [textIssue?,h]
  | none =>
    by_cases empty : plan.locales = [] <;>
      simp [textIssue?,h,empty,List.findSome?_eq_none_iff,ok]

/-- A reported display error reproduces on a requested locale and visible row. -/
theorem textIssue_display {s : N × S} {l : L} {row : TextRow A K} {reason : TextError V}
    (bad : d.textIssue? actions plan s = some (.display l row reason)) :
    l ∈ plan.locales ∧ row ∈ d.visibleText s ∧ plan.render s l row = .error reason := by
  unfold textIssue? at bad
  split at bad
  · cases bad
  split at bad
  · cases bad
  obtain ⟨ls,x,rs,locales,found,_⟩ := List.findSome?_eq_some_iff.mp bad
  obtain ⟨before,y,after,rows,hit,_⟩ := List.findSome?_eq_some_iff.mp found
  unfold rowIssue? at hit
  cases render : plan.render s x y with
  | ok text => simp [render] at hit
  | error err =>
    simp [render] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    exact ⟨by simp [locales],by simp [rows],render⟩

variable [BEq N] [Hashable N] [BEq S] [Hashable S]

/-- Find a shortest playable path to a menu or display error. -/
def auditText (limit : Nat) : RouteResult (Input A) :=
  d.system.findRoute (inputs actions) limit fun s => (d.textIssue? actions plan s).isSome

variable [LawfulBEq N] [LawfulBEq S]

theorem auditText_spec (limit : Nat) :
    RouteResult.Spec (fun path => ∃ out, d.system.replay path = some out ∧
      (d.textIssue? actions plan out.state).isSome) limit (d.auditText actions plan limit) := by
  apply d.auditWhere_spec actions limit
  intro s bad
  cases h : d.problem? actions s <;> simp [textIssue?,h] at *

/-- A complete search checks the substituted text on every playable visit. -/
theorem auditText_render {limit : Nat} (clear : d.auditText actions plan limit = .unreachable)
    {path : List (Input A)} {out : Change (N × S) E} (run : d.system.replay path = some out)
    {l : L} (locale : l ∈ plan.locales) {row : TextRow A K} (shown : row ∈ d.visibleText out.state) :
    ∃ text, plan.render out.state l row = .ok text ∧ text.trimAscii.isEmpty = false ∧
      plan.measure out.state l row text ≤ plan.limit out.state l row := by
  have spec := d.auditText_spec actions plan limit
  rw [clear] at spec
  have clean : d.textIssue? actions plan out.state = none := by
    cases h : d.textIssue? actions plan out.state with
    | none => rfl
    | some issue => exact (spec path ⟨out,run,by simp [h]⟩).elim
  obtain ⟨text,ok⟩ := ((d.textIssue_none actions plan _).mp clean).2.2 l locale row shown
  obtain ⟨_,_,_,_,fits⟩ := (plan.catalog.render_iff _ _ _ _ _ _).mp ok
  exact ⟨text,ok,fits⟩

end Script

structure ReplyLabel (A K : Type) where
  action : A
  key : K
  text : String
  deriving DecidableEq, Repr

inductive LabelIssue (A L K V : Type) where
  | text (issue : TextIssue A L K V)
  | conflict (locale : L) (first second : ReplyLabel A K)
  deriving DecidableEq, Repr

namespace Script
variable (d : Script N S A P K R E) (actions : List A) (plan : TextPlan N S A L K V)

/-- Successful reply renders in menu order. The prompt has no input. -/
def replyLabels (s : N × S) (l : L) : List (ReplyLabel A K) :=
  (d.choices s).filterMap fun (a,k) =>
    (plan.render s l ⟨some a,k⟩).toOption.map fun text => ⟨a,k,text⟩

theorem mem_replyLabels (s : N × S) (l : L) (row : ReplyLabel A K) :
    row ∈ d.replyLabels plan s l ↔ (row.action,row.key) ∈ d.choices s ∧
      plan.render s l ⟨some row.action,row.key⟩ = .ok row.text := by
  obtain ⟨a,k,text⟩ := row
  simp only [replyLabels,List.mem_filterMap,Prod.exists,Option.map_eq_some_iff,
    ReplyLabel.mk.injEq]
  constructor
  · rintro ⟨a1,k1,mem,_,ok,rfl,rfl,rfl⟩
    exact ⟨mem,by cases h : plan.render s l ⟨some a1,k1⟩ <;> simp_all [Except.toOption]⟩
  · rintro ⟨mem,ok⟩
    exact ⟨a,k,mem,text,by simp [ok,Except.toOption],rfl,rfl,rfl⟩

variable [DecidableEq A] (normalize : L → String → String)

/-- Check all text before comparing visible replies within each locale.
The diagnostic preserves both original strings. -/
def labelIssue? (s : N × S) : Option (LabelIssue A L K V) :=
  match d.textIssue? actions plan s with
  | some issue => some (.text issue)
  | none => plan.locales.findSome? fun l =>
    (keyConflictIndexed? (fun row => normalize l row.text) ReplyLabel.action
      (d.replyLabels plan s l)).map fun (x,y) => .conflict l x y

theorem labelIssue_none (s : N × S) :
    d.labelIssue? actions plan normalize s = none ↔
      d.textIssue? actions plan s = none ∧
      ∀ l ∈ plan.locales, ∀ x ∈ d.replyLabels plan s l, ∀ y ∈ d.replyLabels plan s l,
        normalize l x.text = normalize l y.text → x.action = y.action := by
  cases h : d.textIssue? actions plan s <;>
    simp [labelIssue?,h,List.findSome?_eq_none_iff,keyConflictIndexed_none]

/-- A conflict requires a successful text check. The first locale with an
ambiguous reply wins, then the first disagreement in menu order. -/
theorem labelIssue_conflict_iff (s : N × S) (l : L) (x y : ReplyLabel A K) :
    d.labelIssue? actions plan normalize s = some (.conflict l x y) ↔
      d.textIssue? actions plan s = none ∧
      (∃ before after, plan.locales = before ++ l :: after ∧
        ∀ k ∈ before, ∀ a ∈ d.replyLabels plan s k, ∀ b ∈ d.replyLabels plan s k,
          normalize k a.text = normalize k b.text → a.action = b.action) ∧
      KeyConflicts.First (fun row => normalize l row.text) ReplyLabel.action
        (d.replyLabels plan s l) x y := by
  unfold labelIssue?
  cases text : d.textIssue? actions plan s with
  | some => simp
  | none =>
    simp only [List.findSome?_eq_some_iff,Option.map_eq_none_iff,keyConflictIndexed_none,
      true_and,← keyConflictIndexed?_eq_some_iff]
    constructor
    · rintro ⟨before,k,after,ls,bad,prior⟩
      obtain ⟨⟨a,b⟩,same,eq⟩ := Option.map_eq_some_iff.mp bad
      cases eq
      exact ⟨⟨before,after,ls,prior⟩,same⟩
    · rintro ⟨⟨before,after,ls,prior⟩,bad⟩
      exact ⟨before,l,after,ls,Option.map_eq_some_iff.mpr ⟨(x,y),bad,rfl⟩,prior⟩

theorem labelIssue_conflict {s : N × S} {l : L} {x y : ReplyLabel A K}
    (hit : d.labelIssue? actions plan normalize s = some (.conflict l x y)) :
    l ∈ plan.locales ∧ x ∈ d.replyLabels plan s l ∧ y ∈ d.replyLabels plan s l ∧
      normalize l x.text = normalize l y.text ∧ x.action ≠ y.action := by
  obtain ⟨_,⟨before,after,ls,_⟩,first⟩ :=
    (d.labelIssue_conflict_iff actions plan normalize s l x y).mp hit
  exact ⟨by simp [ls],keyConflictIndexed_some _ _
    ((keyConflictIndexed?_eq_some_iff _ _ _ _ _).mpr first)⟩

variable [BEq N] [Hashable N] [BEq S] [Hashable S]

/-- Find the shortest path to a menu error, failed render or ambiguous label. -/
def auditLabels (limit : Nat) : RouteResult (Input A) :=
  d.system.findRoute (inputs actions) limit fun s => (d.labelIssue? actions plan normalize s).isSome

variable [LawfulBEq N] [LawfulBEq S]

theorem auditLabels_spec (limit : Nat) :
    RouteResult.Spec (fun path => ∃ out, d.system.replay path = some out ∧
      (d.labelIssue? actions plan normalize out.state).isSome)
      limit (d.auditLabels actions plan normalize limit) := by
  apply d.auditWhere_spec actions limit
  intro s bad
  cases h : d.problem? actions s <;> simp [labelIssue?,textIssue?,h] at *

theorem auditLabels_clear {limit : Nat}
    (clear : d.auditLabels actions plan normalize limit = .unreachable)
    {path : List (Input A)} {out : Change (N × S) E} (run : d.system.replay path = some out) :
    d.labelIssue? actions plan normalize out.state = none := by
  have spec := d.auditLabels_spec actions plan normalize limit
  rw [clear] at spec
  cases h : d.labelIssue? actions plan normalize out.state with
  | some issue => exact (spec path ⟨out,run,by simp [h]⟩).elim
  | none => rfl

/-- Every visible reply has a label in each requested locale. -/
theorem auditLabels_visible {limit : Nat}
    (clear : d.auditLabels actions plan normalize limit = .unreachable)
    {path : List (Input A)} {out : Change (N × S) E} (run : d.system.replay path = some out)
    {l : L} (locale : l ∈ plan.locales) {a : A} {k : K}
    (visible : (a,k) ∈ d.choices out.state) :
    ∃ text, ReplyLabel.mk a k text ∈ d.replyLabels plan out.state l := by
  have clean := d.auditLabels_clear actions plan normalize clear run
  have ok := ((d.labelIssue_none actions plan normalize _).mp clean).1
  have shown : TextRow.mk (some a) k ∈ d.visibleText out.state :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a,k),visible,rfl⟩)
  obtain ⟨text,hit⟩ := ((d.textIssue_none actions plan _).mp ok).2.2 l locale _ shown
  exact ⟨text,(d.mem_replyLabels plan _ _ _).mpr ⟨visible,hit⟩⟩

theorem auditLabels_unique {limit : Nat}
    (clear : d.auditLabels actions plan normalize limit = .unreachable)
    {path : List (Input A)} {out : Change (N × S) E} (run : d.system.replay path = some out)
    {l : L} (locale : l ∈ plan.locales)
    {x y : ReplyLabel A K} (left : x ∈ d.replyLabels plan out.state l)
    (right : y ∈ d.replyLabels plan out.state l)
    (same : normalize l x.text = normalize l y.text) : x.action = y.action := by
  have clean := d.auditLabels_clear actions plan normalize clear run
  exact ((d.labelIssue_none actions plan normalize _).mp clean).2 l locale x left y right same

end Script
end Gamelib.Dialogue
