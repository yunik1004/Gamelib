import Gamelib.Verification.Mounts
import Gamelib.Verification.Ledger
import Gamelib.Verification.ReplayAudit

namespace Gamelib

/-- Move one attachment and its descendants to a vacant slot. -/
structure Relocation (I K : Type) where
  source : MountPath I K
  target : MountPath I K
  deriving Repr, DecidableEq

inductive RelocationIssue (I K T : Type) where
  | root (index : Nat) (place : MountPath I K)
  | missing (index : Nat) (place : MountPath I K)
  | occupied (index : Nat) (place : MountPath I K)
  | recursive (index : Nat) (move : Relocation I K)
  | nonempty (index : Nat) (place : MountPath I K)
  | wrongItem (index : Nat) (place : MountPath I K) (expected actual : T)
  | inventory (error : LedgerIssue (MountPath I K × T))
  deriving Repr, DecidableEq

namespace Relocation
variable {I K T : Type} [DecidableEq I] [DecidableEq K] (m : Relocation I K)

/-- Replace the source prefix and retain the relative path of each child. -/
def rebase (q : MountPath I K) : MountPath I K :=
  if m.source.root = q.root ∧ m.source.path <+: q.path then
    ⟨m.target.root,m.target.path ++ q.path.drop m.source.path.length⟩
  else q

theorem rebase_child (tail : List K) :
    m.rebase ⟨m.source.root,m.source.path ++ tail⟩ =
      ⟨m.target.root,m.target.path ++ tail⟩ := by
  simp [rebase,List.prefix_append]

theorem rebase_other (q : MountPath I K)
    (outside : ¬(m.source.root = q.root ∧ m.source.path <+: q.path)) :
    m.rebase q = q := by simp [rebase,outside]

/-- Check each move against the result of the preceding move. The fixed
roster supplies the only available top-level parents. -/
def applyMove (roots : List I) (index : Nat) (items : List (MountPath I K × T)) :
    Except (RelocationIssue I K T) (List (MountPath I K × T)) :=
  let parent : MountPath I K := ⟨m.target.root,m.target.path.dropLast⟩
  let present := fun q => items.any (fun x => x.1 == q)
  if m.source.path.isEmpty then .error (.root index m.source)
  else if m.target.path.isEmpty then .error (.root index m.target)
  else if !present m.source then .error (.missing index m.source)
  else if m.source == m.target then .ok items
  else if m.source.root == m.target.root && m.source.path.isPrefixOf m.target.path then
    .error (.recursive index m)
  else if !(if parent.path.isEmpty then roots.contains parent.root else present parent) then
    .error (.missing index parent)
  else if present m.target then .error (.occupied index m.target)
  else .ok (items.map fun x => (m.rebase x.1,x.2))

def run (roots : List I) (items : List (MountPath I K × T)) :
    List (Relocation I K) → Nat → Except (RelocationIssue I K T) (List (MountPath I K × T))
  | [], _ => .ok items
  | move :: rest, index => do
    let next ← move.applyMove roots index items
    run roots next rest (index+1)

theorem applyMove_items {roots : List I} {index : Nat} {before after : List (MountPath I K × T)}
    (ok : m.applyMove roots index before = .ok after) :
    after.map Prod.snd = before.map Prod.snd := by
  unfold applyMove at ok
  dsimp only at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok
  all_goals simp [Function.comp_def]

theorem run_items {roots : List I} {index : Nat} {before after : List (MountPath I K × T)}
    {moves : List (Relocation I K)} (ok : run roots before moves index = .ok after) :
    after.map Prod.snd = before.map Prod.snd := by
  induction moves generalizing index before with
  | nil => simp [run] at ok; simp [ok]
  | cons move rest ih =>
    rw [run] at ok
    cases h : move.applyMove roots index before with
    | error => rw [h] at ok; contradiction
    | ok next =>
      rw [h] at ok
      have tail : run roots next rest (index+1) = .ok after := ok
      exact (ih tail).trans (move.applyMove_items h)

variable [DecidableEq T] (roots : List I) (before after : List (MountPath I K × T))
  (moves : List (Relocation I K))

private def compareResult (result : Except (RelocationIssue I K T) (List (MountPath I K × T))) :
    Option (RelocationIssue I K T) :=
  match result with
  | .error issue => some issue
  | .ok expected => (Exchange.discrepancy? expected after []).map .inventory

private theorem compareResult_iff (result : Except (RelocationIssue I K T) (List (MountPath I K × T))) :
    compareResult after result = none ↔
      ∃ expected, result = .ok expected ∧ expected.Perm after := by
  unfold compareResult
  cases result with
  | error => simp
  | ok expected =>
    simp only [Option.map_eq_none_iff,Exchange.discrepancy_none,Exchange.run,Option.some.injEq,
      Except.ok.injEq,List.perm_iff_count]
    constructor
    · intro eq
      exact ⟨expected,rfl,fun a => congrFun eq a⟩
    · rintro ⟨_,rfl,eq⟩
      exact funext eq

def check : Option (RelocationIssue I K T) :=
  compareResult after (run roots before moves 0)

theorem check_iff :
    check roots before after moves = none ↔
      ∃ expected, run roots before moves 0 = .ok expected ∧ expected.Perm after :=
  compareResult_iff _ _

theorem check_preserves_items (clear : check roots before after moves = none) :
    (before.map Prod.snd).Perm (after.map Prod.snd) := by
  obtain ⟨expected,ok,perm⟩ := (check_iff _ _ _ _).mp clear
  rw [← run_items ok]
  exact perm.map _

end Relocation

namespace MountPlan
variable {S A E I K D R C T : Type} [DecidableEq I] [DecidableEq K] [DecidableEq T]
  (p : MountPlan S A E I K D R C) (roots : List I) (identify : Asset I D → T)
  (moves : E → List (Relocation I K))

/-- Include containers and all descendants, even when only one kind of item moves. -/
def placements :=
  (p.placementLedger (fun _ => roots) (some ∘ identify) (fun _ => [])).items

/-- Verify pure moves against the previous snapshot. The initial placement
comes from the model. Use mount rules for any required starting positions. -/
def relocationAudit :=
  (p.requireRoots (fun _ => roots)).replayAudit.combine
    {step := fun s _ out => Relocation.check roots (p.placements roots identify s)
      (p.placements roots identify out.state) (out.signals.flatMap moves)}

theorem relocationAudit_valid (game : System S A E) :
    (p.relocationAudit roots identify moves).Valid game ↔
      (p.requireRoots (fun _ => roots)).replayAudit.Valid game ∧
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∃ expected, Relocation.run roots (p.placements roots identify s)
          (out.signals.flatMap moves) 0 = .ok expected ∧
          expected.Perm (p.placements roots identify out.state) := by
  rw [relocationAudit,ReplayAudit.combine_valid]
  simp only [ReplayAudit.Valid,Relocation.check_iff,true_and]

/-- Every reachable snapshot has the same multiset of attachment keys. -/
theorem relocation_preserves_items (game : System S A E)
    (valid : (p.relocationAudit roots identify moves).Valid game)
    {s : S} (reachable : game.Reachable s) :
    ((p.placements roots identify game.initial).map Prod.snd).Perm
      ((p.placements roots identify s).map Prod.snd) := by
  have checks := ((p.relocationAudit_valid roots identify moves game).mp valid).2
  induction reachable with
  | start => exact List.Perm.refl _
  | next prev step ih =>
    obtain ⟨expected,ok,perm⟩ := checks _ prev _ _ step
    exact ih.trans (Relocation.check_preserves_items _ _ _ _
      ((Relocation.check_iff _ _ _ _).mpr ⟨expected,ok,perm⟩))

end MountPlan
end Gamelib

namespace Gamelib

/-- One ordered edit to a complete list of attachments. -/
inductive PlacementEdit (I K T : Type) where
  | move (change : Relocation I K)
  | grant (place : MountPath I K) (item : T)
  | consume (place : MountPath I K) (item : T)
  deriving Repr, DecidableEq

namespace PlacementEdit
variable {I K T : Type}

def granted : PlacementEdit I K T → Option T
  | .grant _ k => some k
  | _ => none

def consumed : PlacementEdit I K T → Option T
  | .consume _ k => some k
  | _ => none

variable [DecidableEq I] [DecidableEq K] [DecidableEq T]
  (roots : List I) (items : List (MountPath I K × T))

/-- Grant into a vacant slot. Consume only the named item at a leaf.
Move or consume a container's contents before consuming the container. -/
def applyEdit (index : Nat) : PlacementEdit I K T →
    Except (RelocationIssue I K T) (List (MountPath I K × T))
  | .move m => m.applyMove roots index items
  | .grant q k =>
    let parent : MountPath I K := ⟨q.root,q.path.dropLast⟩
    let present := fun p => items.any (fun x => x.1 == p)
    if q.path.isEmpty then .error (.root index q)
    else if !(if parent.path.isEmpty then roots.contains parent.root else present parent) then
      .error (.missing index parent)
    else if present q then .error (.occupied index q)
    else .ok ((q,k) :: items)
  | .consume q k =>
    if q.path.isEmpty then .error (.root index q)
    else if (q,k) ∈ items then
      if items.any (fun x => x.1.root == q.root && q.path.isPrefixOf x.1.path && x.1 != q) then
        .error (.nonempty index q)
      else .ok (items.erase (q,k))
    else match items.find? (fun x => x.1 == q) with
      | none => .error (.missing index q)
      | some (_,actual) => .error (.wrongItem index q k actual)

def run (roots : List I) (items : List (MountPath I K × T)) : List (PlacementEdit I K T) → Nat →
    Except (RelocationIssue I K T) (List (MountPath I K × T))
  | [], _ => .ok items
  | edit :: rest, index => do
    let next ← applyEdit roots items index edit
    run roots next rest (index+1)

variable {roots items} {after : List (MountPath I K × T)} {index : Nat}

private theorem one_balance {edit : PlacementEdit I K T}
    (ok : applyEdit roots items index edit = .ok after) (k : T) :
    (after.map Prod.snd).count k + (edit.consumed.toList.count k) =
      (items.map Prod.snd).count k + (edit.granted.toList.count k) := by
  cases edit with
  | move m => simp [consumed,granted,m.applyMove_items (by exact ok :
      m.applyMove roots index items = .ok after)]
  | grant q t =>
    rw [applyEdit] at ok
    dsimp only at ok
    repeat' first | contradiction | split at ok
    all_goals cases ok; simp [consumed,granted,List.count_cons]
  | consume q t =>
    rw [applyEdit] at ok
    split at ok
    · contradiction
    split at ok
    · rename_i mem
      split at ok
      · contradiction
      cases ok
      have eq := ((List.perm_cons_erase mem).map Prod.snd).count_eq k
      simpa [consumed,granted,List.count_cons] using eq.symm
    · split at ok <;> contradiction

theorem run_balance {edits : List (PlacementEdit I K T)}
    (ok : run roots items edits index = .ok after) (k : T) :
    (after.map Prod.snd).count k + (edits.filterMap consumed).count k =
      (items.map Prod.snd).count k + (edits.filterMap granted).count k := by
  induction edits generalizing index items with
  | nil => simp [run] at ok; simp [ok]
  | cons e rest ih =>
    rw [run] at ok
    cases h : applyEdit roots items index e with
    | error => rw [h] at ok; contradiction
    | ok next =>
      rw [h] at ok
      have tail := ih (index := index+1) (items := next) ok
      have one := one_balance h k
      cases e <;> simp [List.filterMap_cons,granted,consumed,List.count_cons] at one ⊢ <;> omega

theorem run_moves (roots : List I) (items : List (MountPath I K × T))
    (moves : List (Relocation I K)) (index : Nat) :
    run roots items (moves.map move) index = Relocation.run roots items moves index := by
  induction moves generalizing index items with
  | nil => rfl
  | cons m tail ih =>
    rw [List.map_cons,run,Relocation.run,applyEdit]
    cases m.applyMove roots index items with
    | error => rfl
    | ok next => exact ih next (index+1)

variable (roots items after) (edits : List (PlacementEdit I K T))

def check : Option (RelocationIssue I K T) :=
  Relocation.compareResult after (run roots items edits 0)

theorem check_iff :
    check roots items after edits = none ↔
      ∃ expected, run roots items edits 0 = .ok expected ∧ expected.Perm after :=
  Relocation.compareResult_iff _ _

theorem check_balance (clear : check roots items after edits = none) (k : T) :
    (after.map Prod.snd).count k + (edits.filterMap consumed).count k =
      (items.map Prod.snd).count k + (edits.filterMap granted).count k := by
  obtain ⟨expected,ok,perm⟩ := (check_iff _ _ _ _).mp clear
  rw [← (perm.map Prod.snd).count_eq k]
  exact run_balance ok k

end PlacementEdit

namespace MountPlan
variable {S A E I K D R C T : Type} [DecidableEq I] [DecidableEq K] [DecidableEq T]
  (p : MountPlan S A E I K D R C) (roots : List I) (identify : Asset I D → T)
  (edits : E → List (PlacementEdit I K T))

/-- Reconcile moves, grants and costs in signal order against each snapshot. -/
def editAudit :=
  (p.requireRoots (fun _ => roots)).replayAudit.combine
    {step := fun s _ out => PlacementEdit.check roots (p.placements roots identify s)
      (p.placements roots identify out.state) (out.signals.flatMap edits)}

private theorem replay_counts {X : Type} (game : System S A E) (stock : S → Nat)
    (events : E → List X) (spent gained : X → Option T) (k : T)
    (balanced : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
      stock out.state + ((out.signals.flatMap events).filterMap spent).count k =
      stock s + ((out.signals.flatMap events).filterMap gained).count k)
    {path : List A} {out : Change S E} (run : game.replay path = some out) :
    stock out.state + ((out.signals.flatMap events).filterMap spent).count k =
    stock game.initial + ((out.signals.flatMap events).filterMap gained).count k := by
  have aux (s : S) (seen : game.Reachable s) (xs : List A) (c : Change S E)
      (hit : game.runFrom s xs = some c) :
      stock c.state + ((c.signals.flatMap events).filterMap spent).count k =
      stock s + ((c.signals.flatMap events).filterMap gained).count k := by
    induction xs generalizing s c with
    | nil => simp [System.runFrom] at hit; subst c; rfl
    | cons a rest ih =>
      cases step : game.step s a with
      | none => simp [System.runFrom,step] at hit
      | some next =>
        cases tail : game.runFrom next.state rest with
        | none => simp [System.runFrom,step,tail] at hit
        | some last =>
          simp [System.runFrom,step,tail] at hit
          subst c
          have first := balanced _ seen _ _ step
          have later := ih _ (.next seen step) _ tail
          simp only [List.flatMap_append,List.filterMap_append,List.count_append]
          omega
  exact aux _ .start path out run

theorem edit_balance (game : System S A E)
    (valid : (p.editAudit roots identify edits).Valid game)
    {path : List A} {out : Change S E} (run : game.replay path = some out) (k : T) :
    ((p.placements roots identify out.state).map Prod.snd).count k +
      ((out.signals.flatMap edits).filterMap PlacementEdit.consumed).count k =
    ((p.placements roots identify game.initial).map Prod.snd).count k +
      ((out.signals.flatMap edits).filterMap PlacementEdit.granted).count k := by
  have clear := ((ReplayAudit.combine_valid _ _ game).mp valid).2.2
  apply replay_counts game (fun s => ((p.placements roots identify s).map Prod.snd).count k)
    edits PlacementEdit.consumed PlacementEdit.granted k _ run
  intro s seen a next step
  exact PlacementEdit.check_balance _ _ _ _ (clear s seen a next step) k

end MountPlan
end Gamelib

namespace Gamelib

/-- Owners enter and leave empty. Record equipment changes in the same stream. -/
inductive RosterEdit (I K T : Type) where
  | join (owner : I)
  | leave (owner : I)
  | equipment (edit : PlacementEdit I K T)
  deriving Repr, DecidableEq

inductive RosterIssue (I K T : Type) where
  | alreadyPresent (index : Nat) (owner : I)
  | absent (index : Nat) (owner : I)
  | stillEquipped (index : Nat) (place : MountPath I K)
  | equipment (issue : RelocationIssue I K T)
  | membership (issue : LedgerIssue I)
  deriving Repr, DecidableEq

namespace RosterEdit
variable {I K T : Type}

def granted : RosterEdit I K T → Option T
  | .equipment edit => edit.granted
  | _ => none

def consumed : RosterEdit I K T → Option T
  | .equipment edit => edit.consumed
  | _ => none

variable [DecidableEq I] [DecidableEq K] [DecidableEq T]

/-- Start with distinct owners and complete placements. Indices count all
edits in the input, including joins and departures. -/
def run (owners : List I) (items : List (MountPath I K × T)) :
    List (RosterEdit I K T) → Nat →
    Except (RosterIssue I K T) (List I × List (MountPath I K × T))
  | [], _ => .ok (owners,items)
  | .join i :: rest, n =>
    if i ∈ owners then .error (.alreadyPresent n i)
    else run (i :: owners) items rest (n+1)
  | .leave i :: rest, n =>
    if i ∉ owners then .error (.absent n i)
    else match items.find? (fun x => x.1.root == i) with
      | some (q,_) => .error (.stillEquipped n q)
      | none => run (owners.erase i) items rest (n+1)
  | .equipment e :: rest, n =>
    match PlacementEdit.applyEdit owners items n e with
    | .error issue => .error (.equipment issue)
    | .ok next => run owners next rest (n+1)

theorem run_balance {owners final : List I} {items after : List (MountPath I K × T)}
    {edits : List (RosterEdit I K T)} {index : Nat}
    (ok : run owners items edits index = .ok (final,after)) (k : T) :
    (after.map Prod.snd).count k + (edits.filterMap consumed).count k =
      (items.map Prod.snd).count k + (edits.filterMap granted).count k := by
  induction edits generalizing owners items index with
  | nil => simp [run] at ok; simp [ok.2]
  | cons e rest ih =>
    cases e with
    | join i =>
      rw [run] at ok
      split at ok
      · contradiction
      simpa [List.filterMap_cons,consumed,granted] using ih ok
    | leave i =>
      rw [run] at ok
      split at ok
      · contradiction
      split at ok
      · contradiction
      simpa [List.filterMap_cons,consumed,granted] using ih ok
    | equipment edit =>
      rw [run] at ok
      split at ok
      · contradiction
      rename_i next h
      have tail := ih ok
      have one := PlacementEdit.one_balance h k
      cases edit <;> simp [List.filterMap_cons,granted,consumed,PlacementEdit.granted,
        PlacementEdit.consumed,List.count_cons] at one ⊢ <;> omega

def joined : RosterEdit I K T → Option I
  | .join i => some i
  | _ => none

def departed : RosterEdit I K T → Option I
  | .leave i => some i
  | _ => none

theorem run_members {owners final : List I} {items after : List (MountPath I K × T)}
    {edits : List (RosterEdit I K T)} {index : Nat}
    (ok : run owners items edits index = .ok (final,after)) (i : I) :
    final.count i + (edits.filterMap departed).count i =
      owners.count i + (edits.filterMap joined).count i := by
  induction edits generalizing owners items index with
  | nil => simp [run] at ok; simp [ok.1]
  | cons e rest ih =>
    cases e with
    | join j =>
      rw [run] at ok
      split at ok
      · contradiction
      have tail := ih ok
      simp [List.filterMap_cons,joined,departed,List.count_cons] at tail ⊢
      omega
    | leave j =>
      rw [run] at ok
      split at ok
      · contradiction
      rename_i present
      have eq := (List.perm_cons_erase (Decidable.of_not_not present)).count_eq i
      split at ok
      · contradiction
      have tail := ih ok
      simp [List.filterMap_cons,joined,departed,List.count_cons] at eq ⊢
      omega
    | equipment edit =>
      rw [run] at ok
      split at ok
      · contradiction
      simpa [List.filterMap_cons,joined,departed] using ih ok

variable (owners final : List I) (items after : List (MountPath I K × T))
  (edits : List (RosterEdit I K T))

/-- Compare both membership and equipment, ignoring order and duplicate roster IDs. -/
def check : Option (RosterIssue I K T) :=
  match run owners.eraseDups items edits 0 with
  | .error issue => some issue
  | .ok (expected,placements) =>
    match Exchange.discrepancy? expected final.eraseDups [] with
    | some issue => some (.membership issue)
    | none => (Relocation.compareResult after (.ok placements)).map .equipment

theorem check_iff :
    check owners final items after edits = none ↔
      ∃ expected placements, run owners.eraseDups items edits 0 = .ok (expected,placements) ∧
        expected.Perm final.eraseDups ∧ placements.Perm after := by
  unfold check
  cases run owners.eraseDups items edits 0 with
  | error => simp
  | ok pair =>
    obtain ⟨expected,placements⟩ := pair
    have eq (xs ys : List I) : Exchange.discrepancy? xs ys [] = none ↔ xs.Perm ys := by
      rw [Exchange.discrepancy_none,Exchange.run,Option.some.injEq,List.perm_iff_count]
      exact funext_iff
    cases h : Exchange.discrepancy? expected final.eraseDups [] <;>
      simp [← eq,h,Relocation.compareResult_iff,and_assoc]

theorem check_balance (clear : check owners final items after edits = none) (k : T) :
    (after.map Prod.snd).count k + (edits.filterMap consumed).count k =
      (items.map Prod.snd).count k + (edits.filterMap granted).count k := by
  obtain ⟨_,_,ok,_,perm⟩ := (check_iff _ _ _ _ _).mp clear
  rw [← (perm.map Prod.snd).count_eq k]
  exact run_balance ok k

end RosterEdit

namespace MountPlan
variable {S A E I K D R C T : Type} [DecidableEq I] [DecidableEq K] [DecidableEq T]
  (p : MountPlan S A E I K D R C) (owners : S → List I) (identify : Asset I D → T)
  (edits : E → List (RosterEdit I K T))

/-- Check membership and equipment together. Require all active owners
in each snapshot, including owners with no attachments. -/
def rosterAudit :=
  (p.requireRoots owners).replayAudit.combine
    {step := fun s _ out => RosterEdit.check (owners s) (owners out.state)
      (p.placements (owners s) identify s) (p.placements (owners out.state) identify out.state)
      (out.signals.flatMap edits)}

theorem roster_balance (game : System S A E)
    (valid : (p.rosterAudit owners identify edits).Valid game)
    {path : List A} {out : Change S E} (run : game.replay path = some out) (k : T) :
    ((p.placements (owners out.state) identify out.state).map Prod.snd).count k +
      ((out.signals.flatMap edits).filterMap RosterEdit.consumed).count k =
    ((p.placements (owners game.initial) identify game.initial).map Prod.snd).count k +
      ((out.signals.flatMap edits).filterMap RosterEdit.granted).count k := by
  have clear := ((ReplayAudit.combine_valid _ _ game).mp valid).2.2
  apply replay_counts game (fun s => ((p.placements (owners s) identify s).map Prod.snd).count k)
    edits RosterEdit.consumed RosterEdit.granted k _ run
  intro s seen a next step
  exact RosterEdit.check_balance _ _ _ _ _ (clear s seen a next step) k

/-- A character's final membership plus departures equals their initial
membership plus joins, even when all their equipment lists are empty. -/
theorem roster_members (game : System S A E)
    (valid : (p.rosterAudit owners identify edits).Valid game)
    {path : List A} {out : Change S E} (run : game.replay path = some out) (i : I) :
    (owners out.state).eraseDups.count i +
      ((out.signals.flatMap edits).filterMap RosterEdit.departed).count i =
    (owners game.initial).eraseDups.count i +
      ((out.signals.flatMap edits).filterMap RosterEdit.joined).count i := by
  have clear := ((ReplayAudit.combine_valid _ _ game).mp valid).2.2
  apply replay_counts game (fun s => (owners s).eraseDups.count i)
    edits RosterEdit.departed RosterEdit.joined i _ run
  intro s seen a next step
  obtain ⟨_,_,ok,perm,_⟩ := (RosterEdit.check_iff _ _ _ _ _).mp (clear s seen a next step)
  rw [← perm.count_eq i]
  exact RosterEdit.run_members ok i

end MountPlan
end Gamelib

namespace Gamelib

/-- Paths are relative to one owner. Include containers and their contents. -/
abbrev Loadout (K T : Type) := List (List K × T)

namespace Loadout
variable {I K T : Type} (kit : Loadout K T)

def placements (owner : I) : List (MountPath I K × T) :=
  kit.map fun (path,item) => (⟨owner,path⟩,item)

/-- Parents precede descendants. Preserve the supplied order at equal depths. -/
def ordered : Loadout K T := kit.mergeSort fun a b => a.1.length ≤ b.1.length

theorem ordered_perm : kit.ordered.Perm kit := List.mergeSort_perm _ _

theorem ordered_depth :
    kit.ordered.Pairwise (fun a b => a.1.length ≤ b.1.length) := by
  simpa only [decide_eq_true_eq,ordered] using
    List.pairwise_mergeSort (le := fun a b : List K × T => a.1.length ≤ b.1.length)
      (by simp; intros; omega) (by simp; intros; omega) kit

end Loadout

namespace RosterEdit
variable {I K T : Type} (owner : I) (kit : Loadout K T)

private def grants : List (RosterEdit I K T) :=
  (kit.placements owner).map fun (q,k) => .equipment (.grant q k)

private def costs : List (RosterEdit I K T) :=
  (kit.placements owner).map fun (q,k) => .equipment (.consume q k)

/-- Expand one arrival into a join followed by parent-first grants. -/
def joinWith : List (RosterEdit I K T) :=
  .join owner :: grants owner kit.ordered

/-- Expand one departure into child-first consumption followed by a leave. -/
def leaveWith : List (RosterEdit I K T) :=
  costs owner kit.ordered.reverse ++ [.leave owner]

variable [DecidableEq I] [DecidableEq K] [DecidableEq T]
  {owners final : List I} {items after : List (MountPath I K × T)} {n : Nat}

private theorem run_grants
    (ok : run owners items (grants owner kit) n = .ok (final,after)) :
    final = owners ∧ after.Perm (kit.placements owner ++ items) := by
  induction kit generalizing items n with
  | nil => simp [grants,Loadout.placements,run] at ok; simp [ok.1,ok.2,Loadout.placements]
  | cons x xs ih =>
    obtain ⟨path,k⟩ := x
    let q : MountPath I K := ⟨owner,path⟩
    change run owners items (.equipment (.grant q k) :: grants owner xs) n = _ at ok
    rw [run,PlacementEdit.applyEdit] at ok
    split at ok
    · contradiction
    rename_i next step
    have eq : next = (q,k)::items := by
      dsimp only at step
      repeat' first | contradiction | split at step
      all_goals exact (Except.ok.inj step).symm
    subst next
    obtain ⟨same,perm⟩ := ih ok
    exact ⟨same,perm.trans List.perm_middle⟩

private theorem run_costs
    (ok : run owners items (costs owner kit ++ [.leave owner]) n = .ok (final,after)) :
    final = owners.erase owner ∧ items.Perm (kit.placements owner ++ after) ∧
      after.filter (fun x => x.1.root == owner) = [] := by
  induction kit generalizing items n with
  | nil =>
    change run owners items [.leave owner] n = _ at ok
    rw [run] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    rename_i absent
    simp [run] at ok
    refine ⟨ok.1.symm,by simp [ok.2,Loadout.placements],?_⟩
    rw [← ok.2]
    exact List.filter_eq_nil_iff.mpr (List.find?_eq_none.mp absent)
  | cons x xs ih =>
    obtain ⟨path,k⟩ := x
    let q : MountPath I K := ⟨owner,path⟩
    change run owners items (.equipment (.consume q k) :: (costs owner xs ++ [.leave owner])) n =
      _ at ok
    rw [run,PlacementEdit.applyEdit] at ok
    split at ok
    · contradiction
    rename_i next step
    split at step
    · contradiction
    split at step
    · rename_i mem
      split at step
      · contradiction
      cases step
      obtain ⟨same,perm,empty⟩ := ih ok
      exact ⟨same,(List.perm_cons_erase mem).trans (.cons _ perm),empty⟩
    · split at step <;> contradiction

theorem run_joinWith
    (ok : run owners items (joinWith owner kit) n = .ok (final,after)) :
    final = owner :: owners ∧ after.Perm (kit.placements owner ++ items) := by
  rw [joinWith,run] at ok
  split at ok
  · contradiction
  obtain ⟨same,perm⟩ := run_grants owner kit.ordered ok
  exact ⟨same,perm.trans ((kit.ordered_perm.map _).append_right items)⟩

theorem run_leaveWith
    (ok : run owners items (leaveWith owner kit) n = .ok (final,after)) :
    final = owners.erase owner ∧ items.Perm (kit.placements owner ++ after) ∧
      after.filter (fun x => x.1.root == owner) = [] := by
  obtain ⟨same,perm,empty⟩ := run_costs owner kit.ordered.reverse ok
  have reorder := (List.reverse_perm kit.ordered).trans kit.ordered_perm
  exact ⟨same,perm.trans ((reorder.map _).append_right after),empty⟩

/-- A successful departure accounts for every previously equipped item
of the leaving owner, with its full path and multiplicity. -/
theorem leaveWith_exact
    (ok : run owners items (leaveWith owner kit) n = .ok (final,after)) :
    (items.filter (fun x => x.1.root == owner)).Perm (kit.placements owner) := by
  obtain ⟨_,perm,empty⟩ := run_leaveWith owner kit ok
  have keep : (kit.placements owner).filter (fun x => x.1.root == owner) =
      kit.placements owner := by
    apply List.filter_eq_self.mpr
    intro x mem
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp mem
    simp
  simpa only [List.filter_append,empty,keep,List.append_nil] using
    perm.filter (fun x => x.1.root == owner)

end RosterEdit
end Gamelib
