import Gamelib.Verification.Reachability.Exclusion
import Std.Data.HashSet

/-! Check a supplied table of shortest distances without running a search. -/

namespace Gamelib

/-- A local inconsistency in a proposed table of shortest input counts. -/
inductive DepthIssue (S A : Type) where
  | initial (state : S) (actual : Option Nat)
  | outside (state : S) (depth : Nat)
  | unsupported (state : S) (depth : Nat)
  | successor (source : S) (depth : Nat) (action : A) (target : S) (actual : Option Nat)
  deriving Repr, DecidableEq

namespace System
variable {S A E : Type} (game : System S A E) (actions : List A)

/-- Each row gives a shortest input count, and every path in range has a row. -/
def DepthSpec (bound : Option Nat) (rows : List (S × Nat)) : Prop :=
  (∀ s d, (s,d) ∈ rows → (∀ n, bound = some n → d ≤ n) ∧
    ∃ path, (∀ a ∈ path, a ∈ actions) ∧ path.length = d ∧
      game.endpoint game.initial path = some s) ∧
  ∀ path : List A, (∀ a ∈ path, a ∈ actions) → (∀ n, bound = some n → path.length ≤ n) →
    ∀ s, game.endpoint game.initial path = some s →
      ∃ d, (s,d) ∈ rows ∧ d ≤ path.length ∧ ∀ k, (s,k) ∈ rows → k = d

section LocalChoices
variable (actions : S → List A)

/-- Each row gives a shortest input count, and every path in range has a row. -/
def DepthSpecBy (bound : Option Nat) (rows : List (S × Nat)) : Prop :=
  (∀ s d, (s,d) ∈ rows → (∀ n, bound = some n → d ≤ n) ∧
    ∃ path, (game.Permitted actions game.initial path) ∧ path.length = d ∧
      game.endpoint game.initial path = some s) ∧
  ∀ path : List A, (game.Permitted actions game.initial path) → (∀ n, bound = some n → path.length ≤ n) →
    ∀ s, game.endpoint game.initial path = some s →
      ∃ d, (s,d) ∈ rows ∧ d ≤ path.length ∧ ∀ k, (s,k) ∈ rows → k = d

/-- A recorded depth bounds every successful input sequence to that state,
including paths longer than the search limit. -/
theorem DepthSpecBy.minimal {game : System S A E} {actions : S → List A}
    {bound : Option Nat} {rows : List (S × Nat)} (cert : game.DepthSpecBy actions bound rows)
    {s : S} {d : Nat} (row : (s,d) ∈ rows) {path : List A}
    (allowed : game.Permitted actions game.initial path) (run : game.endpoint game.initial path = some s) :
    d ≤ path.length := by
  by_cases short : path.length < d
  · have within := fun n h => Nat.le_trans (Nat.le_of_lt short) ((cert.1 s d row).1 n h)
    obtain ⟨_,_,le,unique⟩ := cert.2 path allowed within s run
    exact (unique d row) ▸ le
  · exact Nat.le_of_not_lt short

variable [DecidableEq S] [Hashable S]

private def nextLevel (depth : Std.HashMap S Nat) (row : S × Nat) :=
  (actions row.1).filterMap fun a => do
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
def checkDepthsBy (bound : Option Nat) (depth : Std.HashMap S Nat) : Bool :=
  game.excludesBy actions (fun _ => false) (bound.map (· + 1)) depth &&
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
def depthIssuesBy (bound : Option Nat) (depth : Std.HashMap S Nat) : List (DepthIssue S A) :=
  let seen := game.supported actions depth depth.toList {game.initial}
  let initial := if depth[game.initial]? == some 0 then []
    else [DepthIssue.initial game.initial depth[game.initial]?]
  initial ++ depth.toList.flatMap fun (s,d) =>
    (if bound.all (d ≤ ·) then [] else [.outside s d]) ++
    (if seen.contains s then [] else [.unsupported s d]) ++
    (if bound.all (d < ·) then (actions s).filterMap (game.edgeIssue depth s d) else [])

theorem depthIssuesBy_nil_iff (bound : Option Nat) (depth : Std.HashMap S Nat) :
    game.depthIssuesBy actions bound depth = [] ↔ game.checkDepthsBy actions bound depth := by
  cases bound <;>
    simp [depthIssuesBy,checkDepthsBy,excludesBy,List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff,
      edgeIssue_none,List.all_eq_true,Option.all] <;> grind

theorem checkDepthsBy_sound {bound : Option Nat} {depth : Std.HashMap S Nat}
    (ok : game.checkDepthsBy actions bound depth) : game.DepthSpecBy actions bound depth.toList := by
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
        exact ⟨[],by trivial,Option.some.inj hit,congrArg some eq.symm⟩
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
          · exact (game.permitted_append actions ends [a]).mpr ⟨mem,allowed,fun _ _ => trivial⟩
          · simp [endpoint_append,ends,endpoint,run]
  · intro path allowed short s run
    obtain ⟨d,hit,le⟩ := game.excludesBy_depth closed allowed (by
      intro b h
      obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.lt_succ_of_le (short n hn)) run
    refine ⟨d,Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit,le,?_⟩
    intro k row
    exact Option.some.inj ((Std.HashMap.mem_toList_iff_getElem?_eq_some.mp row).symm.trans hit)

private theorem support_of_spec {bound : Option Nat} {depth : Std.HashMap S Nat}
    (cert : game.DepthSpecBy actions bound depth.toList) (s : S) (d : Nat)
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
        obtain ⟨legal,last,_⟩ := (game.permitted_append actions hp [a]).mp allowed
        obtain ⟨k,prev,le,_⟩ := cert.2 earlier legal (fun n h => by
          have := within n h
          omega) t hp
        obtain ⟨_,xs,mem,size,ends⟩ := cert.1 t k prev
        have allowed' := (game.permitted_append actions ends [a]).mpr
          ⟨mem,last,fun _ _ => trivial⟩
        have final : game.endpoint game.initial (xs ++ [a]) = some out.state := by
          simp [endpoint_append,ends,endpoint,ha]
        have min := cert.minimal row allowed' final
        simp [size] at min
        have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp row
        have eq : d = k+1 := by omega
        refine ⟨(t,k),prev,List.mem_filterMap.mpr ⟨a,last,?_⟩⟩
        simp [ha,hit,eq,guard]

theorem checkDepthsBy_iff (bound : Option Nat) (depth : Std.HashMap S Nat) :
    game.checkDepthsBy actions bound depth ↔ game.DepthSpecBy actions bound depth.toList := by
  refine ⟨game.checkDepthsBy_sound actions,fun cert => ?_⟩
  obtain ⟨d,zero,le,_⟩ := cert.2 [] (by trivial) (by simp) game.initial rfl
  have start := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp zero
  simp at le
  subst d
  apply Bool.and_eq_true_iff.mpr
  constructor
  · refine Bool.and_eq_true_iff.mpr ⟨by simp [start],List.all_eq_true.mpr ?_⟩
    rintro ⟨s,k⟩ row
    have edges : (∀ n, bound = some n → k < n) →
        ∀ a ∈ actions s, (game.step s a).all (fun out => depth[out.state]?.any (· ≤ k+1)) := by
      intro inside a mem
      cases step : game.step s a with
      | none => rfl
      | some out =>
        obtain ⟨_,xs,legal,len,run⟩ := cert.1 s k row
        have legal' := (game.permitted_append actions run [a]).mpr
          ⟨legal,mem,fun _ _ => trivial⟩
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


end LocalChoices

theorem depthSpecBy_fixed (bound : Option Nat) (rows : List (S × Nat)) :
    game.DepthSpecBy (fun _ => actions) bound rows ↔ game.DepthSpec actions bound rows := by
  constructor
  · intro cert
    constructor
    · intro s d row
      obtain ⟨short,path,allowed,len,run⟩ := cert.1 s d row
      exact ⟨short,path,(game.permitted_fixed_iff actions run).mp allowed,len,run⟩
    · intro path allowed
      exact cert.2 path (game.permitted_fixed actions allowed)
  · intro cert
    constructor
    · intro s d row
      obtain ⟨short,path,allowed,len,run⟩ := cert.1 s d row
      exact ⟨short,path,game.permitted_fixed actions allowed,len,run⟩
    · intro path allowed short s run
      exact cert.2 path ((game.permitted_fixed_iff actions run).mp allowed) short s run

/-- A recorded depth bounds every successful input sequence to that state,
including paths longer than the search limit. -/
theorem DepthSpec.minimal {game : System S A E} {actions : List A}
    {bound : Option Nat} {rows : List (S × Nat)} (cert : game.DepthSpec actions bound rows)
    {s : S} {d : Nat} (row : (s,d) ∈ rows) {path : List A}
    (allowed : ∀ a ∈ path, a ∈ actions) (run : game.endpoint game.initial path = some s) :
    d ≤ path.length := by
  exact ((game.depthSpecBy_fixed actions bound rows).mpr cert).minimal row
    (game.permitted_fixed actions allowed) run

variable [DecidableEq S] [Hashable S]

/-- Check a candidate distance table. Every state except the initial one needs
an incoming edge from the preceding level. Successor checks rule out omissions. -/
def checkDepths (bound : Option Nat) (depth : Std.HashMap S Nat) : Bool :=
  game.checkDepthsBy (fun _ => actions) bound depth

/-- All local errors in a distance table. The initial error comes first, followed
by state rows in hash map order and outgoing edges in action order. -/
def depthIssues (bound : Option Nat) (depth : Std.HashMap S Nat) : List (DepthIssue S A) :=
  game.depthIssuesBy (fun _ => actions) bound depth

theorem depthIssues_nil_iff (bound : Option Nat) (depth : Std.HashMap S Nat) :
    game.depthIssues actions bound depth = [] ↔ game.checkDepths actions bound depth := by
  exact game.depthIssuesBy_nil_iff (fun _ => actions) bound depth

theorem checkDepths_sound {bound : Option Nat} {depth : Std.HashMap S Nat}
    (ok : game.checkDepths actions bound depth) : game.DepthSpec actions bound depth.toList := by
  exact (game.depthSpecBy_fixed actions bound depth.toList).mp
    (game.checkDepthsBy_sound (fun _ => actions) ok)

theorem checkDepths_iff (bound : Option Nat) (depth : Std.HashMap S Nat) :
    game.checkDepths actions bound depth ↔ game.DepthSpec actions bound depth.toList := by
  exact (game.checkDepthsBy_iff (fun _ => actions) bound depth).trans
    (game.depthSpecBy_fixed actions bound depth.toList)

end System
end Gamelib
