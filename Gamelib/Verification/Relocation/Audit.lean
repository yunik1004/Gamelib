import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Mounts.Ledger
import Gamelib.Verification.Ledger
import Gamelib.Verification.ReplayAudit.Inspect
import Gamelib.Verification.Relocation.Path
import Gamelib.Verification.Relocation.Moves
import Gamelib.Verification.Relocation.Placement
import Gamelib.Verification.Relocation.Roster

namespace Gamelib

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
  refine game.runFrom_induct (fun s _ c =>
    stock c.state + ((c.signals.flatMap events).filterMap spent).count k =
    stock s + ((c.signals.flatMap events).filterMap gained).count k)
    (fun _ _ => rfl) ?_ .start run
  intro s seen a next step rest last _ ih
  have first := balanced _ seen _ _ step
  simp only [List.flatMap_append,List.filterMap_append,List.count_append]
  omega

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
  exact RosterEdit.check_members _ _ _ _ _ (clear s seen a next step) i

end MountPlan
end Gamelib
