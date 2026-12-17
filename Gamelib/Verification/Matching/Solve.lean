import Gamelib.Verification.Matching.Basic
import Std.Data.HashSet

/-! Find a count-constrained assignment and check the resulting owners or capacity certificate. -/

namespace Gamelib

namespace Matching
variable (m : Matching)

private abbrev Path := List (Nat × Nat)

/-- Search alternating edges. On failure return both sides of the exhausted
region so the caller can check the capacity inequality. -/
private def augment (edges : Array (List Nat)) (root : Nat) (free : Nat → Bool)
    (occupants : Nat → List Nat) : Except (List Nat × List Nat) Path := Id.run do
  let mut queue : Array (Nat × Path) := #[(root,[])]
  let mut left := (∅ : Std.HashSet Nat).insert root
  let mut right : Std.HashSet Nat := ∅
  for i in [:edges.size] do
    let some (u,path) := queue[i]? | break
    for v in edges[u]?.getD [] do
      if right.contains v then continue
      right := right.insert v
      let longer := (u,v)::path
      if free v then return .ok longer
      for next in occupants v do
        if left.contains next then continue
        left := left.insert next
        queue := queue.push (next,longer)
  return .error (left.toList.mergeSort,right.toList.mergeSort)

private def reverseEdges (edges : Array (List Nat)) (size : Nat) : Array (List Nat) := Id.run do
  let mut rev := Array.replicate size []
  for i in [:edges.size] do
    for b in edges[i]?.getD [] do
      rev := rev.modify b (i :: ·)
  return rev.map List.reverse

private def candidate : MatchResult := Id.run do
  let edges := m.choices.toArray
  let bounds := m.bounds.toArray
  let items := reverseEdges edges bounds.size
  let mut owners : Array (Option Nat) := Array.replicate edges.size none
  -- Fill minima first, moving existing assignments along alternating paths.
  for hb : b in [:bounds.size] do
    -- An alternating path can change an item's owner but never leaves it
    -- unowned. Skip the occupied prefix once per bin, including duplicate edges.
    let mut remaining := items[b]?.getD []
    for _ in [:bounds[b].first] do
      remaining := remaining.dropWhile fun i => owners[i]?.join.isSome
      if let i :: rest := remaining then
        owners := owners.setIfInBounds i (some b)
        remaining := rest
        continue
      match augment items b (fun i => owners[i]?.join.isNone)
          (fun i => owners[i]?.join.toList) with
      | .error (bins,_) => return .shortage bins
      | .ok path =>
        for (bin,i) in path do owners := owners.setIfInBounds i (some bin)
  -- Each intermediate bin exchanges one item. Only the final bin grows.
  let mut used := reverseEdges (owners.map Option.toList) bounds.size
  let mut counts := used.map List.length
  for i in [:edges.size] do
    if owners[i]?.join.isSome then continue
    let free := fun b => counts[b]?.getD 0 < (bounds[b]?.map Interval.last).getD 0
    -- Breadth-first search takes the first free neighbor before any exchange.
    -- Avoid queuing every occupant of a full bin when a later choice is free.
    let path? := match (edges[i]?.getD []).find? (fun b => decide (free b)) with
      | some b => Except.ok [(i,b)]
      | none => augment edges i (fun b => decide (free b)) (fun b => used[b]?.getD [])
    match path? with
    | .error (_,bins) => return .overload bins
    | .ok path =>
      for (j,bin) in path do
        if let some old := owners[j]?.join then
          used := used.modify old (·.erase j)
          counts := counts.modify old (· - 1)
        owners := owners.setIfInBounds j (some bin)
        used := used.modify bin (j :: ·)
        counts := counts.modify bin (· + 1)
  return .assigned (owners.toList.filterMap id)

/-- Return an assignment or a capacity certificate. An out-of-range choice gives
`.invalidInput`. If the candidate fails verification, return `.invalidCertificate`. -/
def solve : MatchResult :=
  if !m.valid then .invalidInput else
    match m.candidate with
    | .assigned xs => if m.accepts xs then .assigned xs else .invalidCertificate
    | .shortage bs => if m.shortage bs then .shortage bs else .invalidCertificate
    | .overload bs => if m.overload bs then .overload bs else .invalidCertificate
    | _ => .invalidCertificate

/-- The guarantee supplied by `solve`. An invalid certificate carries no claim.
Use `checkResult` to validate a result supplied by a caller. -/
def ResultSpec : MatchResult → Prop
  | .assigned xs => m.accepts xs
  | .shortage bs => m.shortage bs
  | .overload bs => m.overload bs
  | .invalidInput => m.valid = false
  | .invalidCertificate => True

/-- Check a supplied result without searching for an assignment. Accept any valid
owner list or capacity witness, regardless of the solver's choice. Only `.invalidInput`
can pass for malformed choices. An invalid certificate always fails. -/
def checkResult : MatchResult → Bool
  | .assigned xs => m.accepts xs
  | .shortage bs => m.valid && m.shortage bs
  | .overload bs => m.valid && m.overload bs
  | .invalidInput => !m.valid
  | .invalidCertificate => false

/-- A checked result satisfies `ResultSpec`, excludes certificate failure and
reports any out-of-range choice as `.invalidInput`. -/
theorem checkResult_iff (r : MatchResult) :
    m.checkResult r ↔ m.ResultSpec r ∧ r ≠ .invalidCertificate ∧
      (r = .invalidInput ∨ m.valid) := by
  cases r <;> simp [checkResult, ResultSpec, accepts, and_comm, and_assoc, and_left_comm]

/-- Either kind of checked capacity witness rules out every assignment. -/
theorem checkResult_impossible {bins : List Nat}
    (h : m.checkResult (.shortage bins) ∨ m.checkResult (.overload bins))
    (owners : List Nat) : m.accepts owners = false := by
  apply m.impossible (bins := bins)
  simp only [checkResult, Bool.and_eq_true] at h
  exact h.imp And.right And.right

/-- The solver's only unchecked outcome is its explicit certificate failure. -/
theorem checkResult_solve : m.checkResult m.solve ↔ m.solve ≠ .invalidCertificate := by
  unfold solve
  split
  · simp_all [checkResult]
  split <;> (try split) <;> simp_all [checkResult]

theorem solve_spec : m.ResultSpec m.solve := by
  by_cases h : m.solve = .invalidCertificate
  · simp [h, ResultSpec]
  exact ((m.checkResult_iff m.solve).mp (m.checkResult_solve.mpr h)).1

theorem solve_sound {owners : List Nat} (h : m.solve = .assigned owners) :
    m.accepts owners := by
  have ok := m.solve_spec
  rwa [h,ResultSpec] at ok

theorem solve_impossible {bins : List Nat}
    (h : m.solve = .shortage bins ∨ m.solve = .overload bins) (owners : List Nat) :
    m.accepts owners = false := by
  have ok := m.solve_spec
  apply m.impossible (bins := bins)
  rcases h with h | h
  · left
    rwa [h,ResultSpec] at ok
  · right
    rwa [h,ResultSpec] at ok

end Matching
end Gamelib
