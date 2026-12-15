import Std.Data.HashSet
import Gamelib.Verification.Reachability

namespace Gamelib

/-- A result for all reachable states or for those reached within the input limit. -/
inductive StateReport (α : Type) where
  | exact (value : α)
  | throughLimit (value : α)
  | invalidCertificate
  deriving Repr, DecidableEq

namespace StateReport
variable {α β : Type}

def map (f : α → β) : StateReport α → StateReport β
  | .exact x => .exact (f x)
  | .throughLimit x => .throughLimit (f x)
  | .invalidCertificate => .invalidCertificate

def Spec (limit : Nat) (valid : Option Nat → α → Prop) : StateReport α → Prop
  | .exact x => valid none x
  | .throughLimit x => valid (some limit) x
  | .invalidCertificate => True

theorem Spec.map {limit : Nat} {p : Option Nat → α → Prop} {q : Option Nat → β → Prop}
    {r : StateReport α} (ok : Spec limit p r) (f : α → β)
    (step : ∀ bound x, p bound x → q bound (f x)) : Spec limit q (r.map f) := by
  cases r with
  | exact x => exact step none x ok
  | throughLimit x => exact step (some limit) x ok
  | invalidCertificate => trivial

end StateReport

/-- A local inconsistency in a proposed table of shortest input counts. -/
inductive DepthIssue (S A : Type) where
  | initial (state : S) (actual : Option Nat)
  | outside (state : S) (depth : Nat)
  | unsupported (state : S) (depth : Nat)
  | successor (source : S) (depth : Nat) (action : A) (target : S) (actual : Option Nat)
  deriving Repr, DecidableEq

namespace System
variable {S A E : Type} (game : System S A E) (actions : List A)

/-- A missing bound admits every finite path over the listed actions. -/
def ReachedBy (bound : Option Nat) (s : S) : Prop :=
  ∃ path, (∀ a ∈ path, a ∈ actions) ∧ (∀ n, bound = some n → path.length ≤ n) ∧
    game.endpoint game.initial path = some s

/-- Each row gives a shortest input count, and every path in range has a row. -/
def DepthSpec (bound : Option Nat) (rows : List (S × Nat)) : Prop :=
  (∀ s d, (s,d) ∈ rows → (∀ n, bound = some n → d ≤ n) ∧
    ∃ path, (∀ a ∈ path, a ∈ actions) ∧ path.length = d ∧
      game.endpoint game.initial path = some s) ∧
  ∀ path : List A, (∀ a ∈ path, a ∈ actions) → (∀ n, bound = some n → path.length ≤ n) →
    ∀ s, game.endpoint game.initial path = some s →
      ∃ d, (s,d) ∈ rows ∧ d ≤ path.length ∧ ∀ k, (s,k) ∈ rows → k = d

/-- A recorded depth bounds every successful input sequence to that state,
including paths longer than the search limit. -/
theorem DepthSpec.minimal {game : System S A E} {actions : List A}
    {bound : Option Nat} {rows : List (S × Nat)} (cert : game.DepthSpec actions bound rows)
    {s : S} {d : Nat} (row : (s,d) ∈ rows) {path : List A}
    (allowed : ∀ a ∈ path, a ∈ actions) (run : game.endpoint game.initial path = some s) :
    d ≤ path.length := by
  by_cases short : path.length < d
  · have within := fun n h => Nat.le_trans (Nat.le_of_lt short) ((cert.1 s d row).1 n h)
    obtain ⟨_,_,le,unique⟩ := cert.2 path allowed within s run
    exact (unique d row) ▸ le
  · exact Nat.le_of_not_lt short

variable [DecidableEq S] [Hashable S]

private def nextLevel (depth : Std.HashMap S Nat) (row : S × Nat) :=
  actions.filterMap fun a => do
    let out ← game.step row.1 a
    guard (depth[out.state]? == some (row.2 + 1))
    return out.state

private def supported (depth : Std.HashMap S Nat) (rows : List (S × Nat))
    (start : Std.HashSet S) :=
  rows.foldl (fun seen row => seen.insertMany (game.nextLevel actions depth row)) start

private theorem supported_mem (depth : Std.HashMap S Nat) (rows : List (S × Nat))
    (start : Std.HashSet S) (s : S) :
    s ∈ game.supported actions depth rows start ↔
      s ∈ start ∨ ∃ row ∈ rows, s ∈ game.nextLevel actions depth row := by
  induction rows generalizing start with
  | nil => simp [supported]
  | cons r rs ih =>
    rw [supported,List.foldl_cons,← supported,ih,Std.HashSet.mem_insertMany_list]
    simp [or_assoc]

/-- Check a candidate distance table. Every state except the initial one needs
an incoming edge from the preceding level. Successor checks rule out omissions. -/
def checkDepths (bound : Option Nat) (depth : Std.HashMap S Nat) : Bool :=
  game.excludes actions (fun _ => false) (bound.map (· + 1)) depth &&
    let seen := game.supported actions depth depth.toList {game.initial}
    depth.toList.all fun (s,d) => bound.all (d ≤ ·) && seen.contains s

private def edgeIssue (depth : Std.HashMap S Nat) (s : S) (d : Nat) (a : A) :
    Option (DepthIssue S A) := do
  let out ← game.step s a
  let actual := depth[out.state]?
  if actual.any (· ≤ d+1) then none else some (.successor s d a out.state actual)

private theorem edgeIssue_none (depth : Std.HashMap S Nat) (s : S) (d : Nat) (a : A) :
    game.edgeIssue depth s d a = none ↔
      (game.step s a).all fun out => depth[out.state]?.any (· ≤ d+1) := by
  unfold edgeIssue
  cases game.step s a with
  | none => simp
  | some out =>
    cases h : depth[out.state]?.any (· ≤ d+1) <;> simp [h]

/-- All local errors in a distance table. The initial error comes first, followed
by state rows in hash map order and outgoing edges in action order. -/
def depthIssues (bound : Option Nat) (depth : Std.HashMap S Nat) : List (DepthIssue S A) :=
  let seen := game.supported actions depth depth.toList {game.initial}
  let initial := if depth[game.initial]? == some 0 then []
    else [DepthIssue.initial game.initial depth[game.initial]?]
  initial ++ depth.toList.flatMap fun (s,d) =>
    (if bound.all (d ≤ ·) then [] else [.outside s d]) ++
    (if seen.contains s then [] else [.unsupported s d]) ++
    (if bound.all (d < ·) then actions.filterMap (game.edgeIssue depth s d) else [])

theorem depthIssues_nil_iff (bound : Option Nat) (depth : Std.HashMap S Nat) :
    game.depthIssues actions bound depth = [] ↔ game.checkDepths actions bound depth := by
  cases bound <;>
    simp [depthIssues,checkDepths,excludes,excludesBy,List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff,
      edgeIssue_none,List.all_eq_true,Option.all] <;> grind

theorem checkDepths_sound {bound : Option Nat} {depth : Std.HashMap S Nat}
    (ok : game.checkDepths actions bound depth) : game.DepthSpec actions bound depth.toList := by
  obtain ⟨closed,rows⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro s d
    induction d using Nat.strongRecOn generalizing s with
    | ind d ih =>
      intro row
      have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp row
      obtain ⟨short,seen⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows _ row)
      refine ⟨fun n h => by simpa [h] using short,?_⟩
      change s ∈ game.supported actions depth depth.toList {game.initial} at seen
      rw [supported_mem] at seen
      rcases seen with init | ⟨⟨t,k⟩,prev,edge⟩
      · have eq : s = game.initial := by symm; simpa using init
        have zero := beq_iff_eq.mp (Bool.and_eq_true_iff.mp closed).1
        rw [eq,zero] at hit
        exact ⟨[],by simp,Option.some.inj hit,congrArg some eq.symm⟩
      · obtain ⟨a,allowed,step⟩ := List.mem_filterMap.mp edge
        cases run : game.step t a with
        | none => simp [run] at step
        | some out =>
          simp [run,guard,Option.bind_eq_some_iff,failure] at step
          obtain ⟨level,rfl⟩ := step
          rw [hit] at level
          have len := Option.some.inj level
          obtain ⟨_,path,mem,size,ends⟩ := ih k (by omega) t prev
          refine ⟨path ++ [a],?_,by simp [size,len],?_⟩
          · simp only [List.mem_append,List.mem_singleton]; grind
          · simp [endpoint_append,ends,endpoint,run]
  · intro path allowed short s run
    obtain ⟨d,hit,le⟩ := game.excludes_depth closed allowed (by
      intro b h
      obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.lt_succ_of_le (short n hn)) run
    refine ⟨d,Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit,le,?_⟩
    intro k row
    exact Option.some.inj ((Std.HashMap.mem_toList_iff_getElem?_eq_some.mp row).symm.trans hit)

private theorem support_of_spec {bound : Option Nat} {depth : Std.HashMap S Nat}
    (cert : game.DepthSpec actions bound depth.toList) (s : S) (d : Nat)
    (row : (s,d) ∈ depth.toList) :
    s ∈ game.supported actions depth depth.toList {game.initial} := by
  rw [supported_mem]
  obtain ⟨within,path,allowed,len,run⟩ := cert.1 s d row
  rcases List.eq_nil_or_concat path with rfl | ⟨earlier,a,rfl⟩
  · left
    simpa [endpoint] using run
  · right
    rw [List.concat_eq_append] at allowed len run
    rw [endpoint_append] at run
    cases hp : game.endpoint game.initial earlier with
    | none => simp [hp] at run
    | some t =>
      cases ha : game.step t a with
      | none => simp [hp,endpoint,ha] at run
      | some out =>
        simp [hp,endpoint,ha] at run
        subst s
        simp only [List.length_append,List.length_cons,List.length_nil] at len
        have legal : ∀ x ∈ earlier, x ∈ actions := fun x h => allowed x (by simp [h])
        have last := allowed a (by simp)
        obtain ⟨k,prev,le,_⟩ := cert.2 earlier legal (fun n h => by
          have := within n h
          omega) t hp
        obtain ⟨_,xs,mem,size,ends⟩ := cert.1 t k prev
        have allowed' : ∀ x ∈ xs ++ [a], x ∈ actions := by
          simp only [List.mem_append,List.mem_singleton]
          grind
        have final : game.endpoint game.initial (xs ++ [a]) = some out.state := by
          simp [endpoint_append,ends,endpoint,ha]
        have min := cert.minimal row allowed' final
        simp [size] at min
        have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp row
        have eq : d = k+1 := by omega
        refine ⟨(t,k),prev,List.mem_filterMap.mpr ⟨a,last,?_⟩⟩
        simp [ha,hit,eq,guard]

theorem checkDepths_iff (bound : Option Nat) (depth : Std.HashMap S Nat) :
    game.checkDepths actions bound depth ↔ game.DepthSpec actions bound depth.toList := by
  refine ⟨game.checkDepths_sound actions,fun cert => ?_⟩
  obtain ⟨d,zero,le,_⟩ := cert.2 [] (by simp) (by simp) game.initial rfl
  have start := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp zero
  simp at le
  subst d
  apply Bool.and_eq_true_iff.mpr
  constructor
  · refine Bool.and_eq_true_iff.mpr ⟨by simp [start],List.all_eq_true.mpr ?_⟩
    rintro ⟨s,k⟩ row
    have edges : (∀ n, bound = some n → k < n) →
        ∀ a ∈ actions, (game.step s a).all (fun out => depth[out.state]?.any (· ≤ k+1)) := by
      intro inside a mem
      cases step : game.step s a with
      | none => rfl
      | some out =>
        obtain ⟨_,xs,legal,len,run⟩ := cert.1 s k row
        have legal' : ∀ x ∈ xs ++ [a], x ∈ actions := by
          simp only [List.mem_append,List.mem_singleton]
          grind
        have fin : game.endpoint game.initial (xs ++ [a]) = some out.state := by
          simp [endpoint_append,run,endpoint,step]
        obtain ⟨j,other,hj,_⟩ := cert.2 _ legal' (fun n h => by
          simpa [len] using Nat.succ_le_of_lt (inside n h)) out.state fin
        have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp other
        simp [hit,Option.all,Option.any,show j ≤ k+1 by simpa [len] using hj]
    cases bound <;> simp [Option.all,List.all_eq_true] at edges ⊢ <;> grind
  · apply List.all_eq_true.mpr
    rintro ⟨s,k⟩ row
    exact Bool.and_eq_true_iff.mpr
      ⟨(Option.all_eq_true _ _).mpr fun n h => decide_eq_true ((cert.1 s k row).1 n h),
        Std.HashSet.contains_iff_mem.mpr (game.support_of_spec actions cert s k row)⟩

/-- Minimum successful input counts. Row order is unspecified. -/
def checkedDepths (limit : Nat) : StateReport (List (S × Nat)) :=
  let (r,depth) := game.exploreDepths actions limit
  if r.complete then
    if game.checkDepths actions none depth then .exact depth.toList else .invalidCertificate
  else
    if game.checkDepths actions (some limit) depth then .throughLimit depth.toList
    else .invalidCertificate

theorem checkedDepths_sound (limit : Nat) :
    StateReport.Spec limit (game.DepthSpec actions) (game.checkedDepths actions limit) := by
  unfold checkedDepths
  dsimp only
  split <;> split
  · exact game.checkDepths_sound actions (by assumption)
  · trivial
  · exact game.checkDepths_sound actions (by assumption)
  · trivial

/-- Check state membership and coverage through the requested depth.
The order of the returned states is unspecified. -/
def checkedStates (limit : Nat) : StateReport (List S) :=
  (game.checkedDepths actions limit).map (List.map Prod.fst)

theorem checkedStates_sound (limit : Nat) :
    StateReport.Spec limit (fun bound states =>
      ∀ s, s ∈ states ↔ game.ReachedBy actions bound s) (game.checkedStates actions limit) := by
  apply StateReport.Spec.map (game.checkedDepths_sound actions limit)
  intro bound rows cert s
  constructor
  · intro mem
    obtain ⟨⟨_,d⟩,row,rfl⟩ := List.mem_map.mp mem
    obtain ⟨short,path,allowed,len,run⟩ := cert.1 _ d row
    exact ⟨path,allowed,fun n h => by rw [len]; exact short n h,run⟩
  · rintro ⟨path,allowed,short,run⟩
    obtain ⟨d,row,_⟩ := cert.2 path allowed short s run
    exact List.mem_map.mpr ⟨(s,d),row,rfl⟩

end System
end Gamelib
