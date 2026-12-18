import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.Memo
import Gamelib.Simulation.Dialogue
import Gamelib.Verification.Reachability.Search

/-! Check what a speaker can say on each branch, including visible reply labels. -/

namespace Gamelib.Dialogue

/-- The script state tracks memory, so the same page may be safe on one
branch and inconsistent on another. False requirements express ignorance. -/
structure Knowledge (S P K F : Type) where
  knows : S → P → F → Bool
  requires : P → K → List (F × Bool)

structure Conflict (P K F : Type) where
  speaker : P
  key : K
  fact : F
  expected : Bool
  deriving Repr, DecidableEq

namespace Script
variable {N S A P K R E F : Type} (d : Script N S A P K R E)

/-- Check the line, then visible labels in script order. Hidden replies
make no claim. The first discrepancy gives the speaker, key and fact. -/
def conflict? (memory : Knowledge S P K F) (s : N × S) : Option (Conflict P K F) :=
  let (p,k) := d.line s.1
  let inspect := fun key => (memory.requires p key).findSome? fun (f,expected) =>
    if memory.knows s.2 p f == expected then none else some ⟨p,key,f,expected⟩
  (inspect k).orElse fun _ => (d.choices s).findSome? (fun row => inspect row.2)

private def candidates (s : N × S) : List (Input A) :=
  .advance :: (d.choices s).map fun row => .choose row.1

variable [DecidableEq A] [BEq N] [Hashable N] [BEq S] [Hashable S]

/-- Search by page and state, using the visible choices at each page.
The inclusive depth limit counts inputs from the opening page. -/
def auditKnowledge (memory : Knowledge S P K F) (limit : Nat) :=
  d.system.findRouteBy d.candidates limit fun s => (d.conflict? memory s).isSome

theorem auditKnowledge_spec [LawfulBEq N] [LawfulBEq S]
    (memory : Knowledge S P K F) (limit : Nat) :
    RouteResult.Spec (fun path => ∃ out, d.system.replay path = some out ∧
      (d.conflict? memory out.state).isSome = true) limit (d.auditKnowledge memory limit) := by
  unfold auditKnowledge
  apply System.findRouteBy_sound_of_coverage _ rfl
  intro s _ a c h
  cases a with
  | advance => simp [candidates]
  | choose a =>
    have len := (d.choose_iff s a).mp (Option.isSome_iff_exists.mpr ⟨c,h⟩)
    obtain ⟨row,m⟩ := List.exists_mem_of_ne_nil
      ((d.choices s).filter fun row => decide (row.1 = a)) (by intro e; simp [e] at len)
    obtain ⟨mem,eq⟩ := List.mem_filter.mp m
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨row,mem,congrArg Input.choose (of_decide_eq_true eq)⟩)

variable [Hashable A]

private def menu (s : N × S) : List (A × K × Change (N × S) E) :=
  match d.page s.1 with
  | .menu _ _ rows => rows.filterMap (·.offer s.2)
  | _ => []

-- Build one table before entering the loop over actions. Preserve ambiguous
-- keys so that only a single visible reply permits a transition.
@[noinline] private def dispatch (s : N × S) :
    Memoized (Input A) (Option (Change (N × S) E)) :=
  let table := groupValuesByKey Prod.fst id (d.menu s)
  ⟨fun input => match input with
    | .advance => d.step s .advance
    | .choose a => match table.getD a [] with
      | [row] => some row.2.2
      | _ => none⟩

omit [BEq N] [Hashable N] [BEq S] [Hashable S] in
private theorem dispatch_eq (s : N × S) : (d.dispatch s).run = d.step s := by
  funext input
  cases input with
  | advance => rfl
  | choose a =>
    simp only [dispatch,groupValuesByKey_lookup,List.map_id]
    rfl


-- Match the certified search exactly, moving dispatch outside the inner loop.
private def search (recordDepth : Bool) (limit : Nat) (goal : N × S → Bool) :
    System.Internal.SearchResult (N × S) (Input A) := Id.run do
  let mut paths : Std.HashMap (N × S) (List (Input A)) := ∅
  paths := paths.insert d.system.initial []
  let mut levels : Std.HashMap (N × S) Nat := ∅
  if recordDepth then levels := levels.insert d.system.initial 0
  if goal d.system.initial then return ⟨⟨paths,false⟩,some [],levels⟩
  let mut layer := #[d.system.initial]
  for depth in [:limit+1] do
    let mut next := #[]
    for s in layer do
      let path := paths.getD s []
      let table := d.dispatch s
      for a in d.candidates s do
        if let some change := table.run a then
          unless paths.contains change.state do
            if depth == limit then return ⟨⟨paths,false⟩,none,levels⟩
            if goal change.state then return ⟨⟨paths,false⟩,some (a::path).reverse,levels⟩
            if recordDepth then levels := levels.insert change.state (depth+1)
            paths := paths.insert change.state (a::path)
            next := next.push change.state
    if next.isEmpty then break
    layer := next
  return ⟨⟨paths,true⟩,none,levels⟩


private theorem search_eq (limit : Nat) (goal : N × S → Bool) :
    d.search true limit goal = System.Internal.search d.system true d.candidates limit goal := by
  have eq : @search.match_1.{1} N S E = @System.Internal.search.match_1.{1} (N × S) E := by
    funext motive x yes no; cases x <;> rfl
  simp only [search,System.Internal.search,dispatch_eq,system,eq]

private def excludes (goal : N × S → Bool) (bound : Option Nat)
    (depth : Std.HashMap (N × S) Nat) : Bool :=
  depth[d.system.initial]? == some 0 &&
  depth.toList.all fun (s,n) =>
    !bound.all (n < ·) || (!goal s && (!bound.all (n+1 < ·) ||
      let table := d.dispatch s
      (d.candidates s).all fun a =>
        (table.run a).all fun out => depth[out.state]?.any (· ≤ n+1)))

private theorem excludes_eq (goal : N × S → Bool) (bound : Option Nat)
    (depth : Std.HashMap (N × S) Nat) :
    d.excludes goal bound depth = d.system.excludesBy d.candidates goal bound depth := by
  simp only [excludes,System.excludesBy,dispatch_eq,system]

private def check (limit : Nat) (goal : N × S → Bool)
    (depth : Std.HashMap (N × S) Nat) : RouteResult (Input A) → Bool
  | .found path =>
    path.length ≤ limit && (d.system.endpointBy d.candidates d.system.initial path).any goal &&
      d.excludes goal (some path.length) depth
  | .unreachable => d.excludes goal none depth
  | .cutoff => d.excludes goal (some (limit+1)) depth
  | .invalidCertificate => false

private theorem check_eq (limit : Nat) (goal : N × S → Bool)
    (depth : Std.HashMap (N × S) Nat) (candidate : RouteResult (Input A)) :
    d.check limit goal depth candidate =
      d.system.checkRouteBy d.candidates limit goal depth candidate := by
  cases candidate <;> simp only [check,System.checkRouteBy,excludes_eq]

/-- Index visible replies once per page and state in each search and certificate
pass. A key with multiple visible replies still rejects the choice. -/
def auditKnowledgeIndexed (memory : Knowledge S P K F) (limit : Nat) :=
  let goal := fun s => (d.conflict? memory s).isSome
  let result := d.search true limit goal
  let candidate := match result.path with
    | some path => RouteResult.found path
    | none => if result.reached.complete then .unreachable else .cutoff
  if d.check limit goal result.depth candidate then candidate else .invalidCertificate

@[simp] theorem auditKnowledgeIndexed_eq (memory : Knowledge S P K F) (limit : Nat) :
    d.auditKnowledgeIndexed memory limit = d.auditKnowledge memory limit := by
  simp only [auditKnowledgeIndexed,auditKnowledge,System.findRouteBy,check_eq,search_eq]
  cases (System.Internal.search d.system true d.candidates limit (fun s => (d.conflict? memory s).isSome)).path <;> rfl

end Script
end Gamelib.Dialogue
