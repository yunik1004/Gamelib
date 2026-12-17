import Gamelib.Presentation.Assembly.Slots
import Gamelib.Verification.Reachability.Issues

/-! Find the shortest accepted input sequence that leaves an attachment slot
out of sync with game state. Keep the requirement with its diagnostic. -/

namespace Gamelib

namespace Assembly
variable {I K D T : Type} [DecidableEq I] [DecidableEq K] [DecidableEq T]

variable {S A E : Type} [DecidableEq S] [Hashable S] [DecidableEq A]
  (parts : S → Assembly I K D) (indexes : S → Index I K D) (project : Asset I D → T)
  (requirements : S → List (SlotExpectation I K T)) (game : System S A E)

-- Inline the provider so a direct (fun s => (parts s).index) builds the table
-- before checking requirements instead of rebuilding it for each part lookup.
/-- Search using a prepared assembly for each state. Reuse an index across states
that share the same parts and links. -/
@[inline] def Index.findSlotIssue (actions : List A) (limit : Nat) :=
  game.findStateIssue (fun s => (indexes s).firstSlotFailure? project (requirements s)) actions limit

/-- Search from the initial state through the inclusive input limit. At a shortest
failing state, report the first failed expectation in declaration order. Check
assembly structure separately for duplicate slots, cycles and unrelated errors. -/
def findSlotIssue (actions : List A) (limit : Nat) :=
  game.findStateIssue (fun s => (parts s).firstSlotFailure? project (requirements s)) actions limit

/-- Using the index for the same assembly preserves the entire report, including
the chosen path when several shortest paths fail. -/
@[simp] theorem index_findSlotIssue [Hashable I] [Hashable K] (actions : List A) (limit : Nat) :
    Index.findSlotIssue (fun s => (parts s).index) project requirements game actions limit =
      findSlotIssue parts project requirements game actions limit := by
  simp only [Index.findSlotIssue,index_firstSlotFailure?,findSlotIssue]

theorem findSlotIssue_sound (actions : List A) (limit : Nat) :
    game.RouteSpec actions limit (fun s => (parts s).slotIssues project (requirements s) != [])
      (findSlotIssue parts project requirements game actions limit).route := by
  have spec := game.findStateIssue_sound
    (fun s => (parts s).firstSlotFailure? project (requirements s)) actions limit
  have head (xs : List (SlotIssue I K T)) : xs.head?.isSome = (xs != []) := by
    cases xs <;> simp
  simpa only [findSlotIssue,firstSlotFailure?_isSome,firstSlotIssue?_eq,head] using spec

theorem findSlotIssue_found {actions : List A} {limit : Nat} {path : List A} {s : S}
    {req : SlotExpectation I K T} {issue : SlotIssue I K T}
    (hit : findSlotIssue parts project requirements game actions limit = .found path s (req,issue)) :
    game.endpoint game.initial path = some s ∧
      (parts s).firstSlotIssue? project (requirements s) = some issue ∧
      (requirements s)[issue.index]? = some req := by
  obtain ⟨run,why⟩ := game.findStateIssue_found
    (fun s => (parts s).firstSlotFailure? project (requirements s)) actions limit hit
  exact ⟨run,firstSlotFailure?_eq_some .. |>.mp why⟩

/-- With all accepted inputs covered, exhaustive exclusion proves that every
reachable slot read succeeds and matches its expected value, including absence. -/
theorem slots_of_unreachable {actions : List A} {limit : Nat}
    (clear : findSlotIssue parts project requirements game actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions) :
    ∀ s, game.Reachable s → ∀ req ∈ requirements s,
      ∃ asset, (parts s).readSlot req.parent req.slot = .ok asset ∧ asset.map project = req.expected := by
  intro s reach
  have route := game.findStateIssue_route
    (fun s => (parts s).firstSlotFailure? project (requirements s)) actions limit
  unfold findSlotIssue at clear
  rw [clear,RouteReport.route] at route
  have ok := game.findRoute_unreachable route.symm covers reach
  apply (parts s).firstSlotIssue?_eq_none_iff project (requirements s) |>.mp
  simpa [firstSlotFailure?_isSome] using ok

end Assembly
end Gamelib
