import Gamelib.Verification.Matching
import Gamelib.Verification.Assignment.Basic
import Gamelib.Physics.Sweep

namespace Gamelib.Cover
variable {C I : Type} [DecidableEq C]

/-- Each footprint lists occupied cells in the caller's coordinate space. -/
def exactFit (board : List C) (placements : List (List C)) : Bool :=
  decide (board.Nodup ∧ board.Perm placements.flatten)

theorem exactFit_iff (board : List C) (ps : List (List C)) :
    exactFit board ps = true ↔ board.Nodup ∧ ps.flatten.Nodup ∧
      ∀ c, c ∈ board ↔ c ∈ ps.flatten := by
  simp only [exactFit,decide_eq_true_eq]
  constructor
  · rintro ⟨nd,h⟩
    exact ⟨nd,h.nodup nd,fun _ => h.mem_iff⟩
  · rintro ⟨nd,nd',h⟩
    exact ⟨nd,(List.perm_ext_iff_of_nodup nd nd').mpr h⟩

private def remove (board : List C) : List C → Option (List C)
  | [] => some board
  | c::cs => if c ∈ board then remove (board.erase c) cs else none

private theorem remove_iff (board cells rest : List C) :
    (∃ left, remove board cells = some left ∧ left.Perm rest) ↔ board.Perm (cells ++ rest) := by
  induction cells generalizing board with
  | nil => simp [remove]
  | cons c cs ih =>
    simp only [remove,List.cons_append]
    split
    · rename_i h
      rw [ih,← List.perm_cons c]
      exact ⟨(List.perm_cons_erase h).trans, (List.perm_cons_erase h).symm.trans⟩
    · rename_i h
      exact iff_of_false (by simp) (fun hp => h (hp.mem_iff.mpr (by simp)))

variable (allowed : I → List (List C))

def legal : List I → List (List C) → Prop
  | [],[] => True
  | i::is,p::ps => p ≠ [] ∧ p ∈ allowed i ∧ legal is ps
  | _,_ => False

/-- A necessary capacity check. Different items can still compete for the same cells. -/
inductive CapacityIssue (I : Type) where
  | stranded (item : I)
  | tooSmall (minimum available : Nat)
  | uncovered (maximum required : Nat)
  deriving Repr, DecidableEq

private def choicesOn (board : List C) (i : I) :=
  (allowed i).filter fun p => !p.isEmpty && (remove board p).isSome

private def bounds (board : List C) (spare : C → Bool) :
    List I → Except (CapacityIssue I) (Nat × Nat × List C)
  | [] => .ok (0,0,[])
  | i :: rest =>
    let choices := choicesOn allowed board i
    match choices with
    | [] => .error (.stranded i)
    | p :: ps => do
      let (lo,hi,candidates) ← bounds board spare rest
      let sizes := (p :: ps).map List.length
      let hits := (p :: ps).map fun cells => (cells.filter (fun c => !spare c)).length
      return (sizes.min (by simp [sizes]) + lo,hits.max (by simp [hits]) + hi,
        (p :: ps).flatten ++ candidates)

private def inspect (tight : Bool) (board : List C) (items : List I) (spare : C → Bool) :
    Option (CapacityIssue I) :=
  match bounds allowed board spare items with
  | .error issue => some issue
  | .ok (lo,hi,candidates) =>
    let required := (board.filter fun c => !spare c).length
    let usable := if tight then board.filter candidates.contains else board
    let maximum := if tight then min hi (usable.filter fun c => !spare c).length else hi
    if usable.length < lo then some (.tooSmall lo usable.length)
    else if maximum < required then some (.uncovered maximum required)
    else none

/-- Compare individual footprint sizes and coverage with the whole board. -/
def capacityIssue (board : List C) (items : List I) (spare : C → Bool := fun _ => true) :=
  inspect allowed false board items spare

/-- Restrict space and coverage to cells reachable by at least one valid footprint. -/
def reachableIssue (board : List C) (items : List I) (spare : C → Bool := fun _ => true) :=
  inspect allowed true board items spare

private theorem within_bounds (board : List C) (spare : C → Bool)
    (items : List I) (ps : List (List C)) (valid : legal allowed items ps)
    (fits : ∀ cells ∈ ps, (remove board cells).isSome) :
    ∃ lo hi candidates, bounds allowed board spare items = .ok (lo,hi,candidates) ∧ lo ≤ ps.flatten.length ∧
      (ps.flatten.filter (fun c => !spare c)).length ≤ hi ∧ ps.flatten ⊆ candidates := by
  induction items generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨0,0,[],rfl,Nat.le_refl _,Nat.le_refl _,List.Subset.refl _⟩
    | cons => contradiction
  | cons i rest ih =>
    cases ps with
    | nil => contradiction
    | cons cells tail =>
      obtain ⟨ne,mem,next⟩ := valid
      obtain ⟨lo,hi,candidates,eq,lower,upper,sub⟩ := ih tail next (fun c m => fits c (by simp [m]))
      have hit : cells ∈ (allowed i).filter (fun p => !p.isEmpty && (remove board p).isSome) :=
        List.mem_filter.mpr ⟨mem,by simp [ne,fits cells (by simp)]⟩
      rw [bounds,choicesOn]
      generalize h : List.filter _ _ = choices
      rw [h] at hit
      cases choices with
      | nil => contradiction
      | cons p ps =>
        let req := fun cells : List C => (cells.filter (fun c => !spare c)).length
        have low := List.min_le_of_mem (List.mem_map_of_mem (f := List.length) hit)
        have high := List.le_max_of_mem (List.mem_map_of_mem (f := req) hit)
        rw [eq]
        refine ⟨_,_,_,rfl,?_,?_,?_⟩
        · rw [List.flatten_cons,List.length_append]
          exact Nat.add_le_add low lower
        · rw [List.flatten_cons,List.filter_append,List.length_append]
          exact Nat.add_le_add high upper
        · intro c mem
          rcases List.mem_append.mp mem with here | later
          · exact List.mem_append_left _ (List.mem_flatten.mpr ⟨cells,hit,here⟩)
          · exact List.mem_append_right _ (sub later)

private theorem removable (board : List C) (ps : List (List C)) (free : List C)
    (perm : board.Perm (ps.flatten ++ free)) :
    ∀ cells ∈ ps, (remove board cells).isSome := by
  intro cells mem
  obtain ⟨before,after,rfl⟩ := List.append_of_mem mem
  rw [List.flatten_append,List.flatten_cons,← List.append_assoc] at perm
  have rearrange : board.Perm (cells ++ (before.flatten ++ after.flatten ++ free)) := by
    apply perm.trans
    simp only [List.append_assoc]
    rw [← List.append_assoc,← List.append_assoc cells]
    exact List.Perm.append_right _ List.perm_append_comm
  obtain ⟨_,ok,_⟩ := (remove_iff _ _ _).mpr rearrange
  exact Option.isSome_iff_exists.mpr ⟨_,ok⟩

private def demand (zone : List C) (rows : List (List (List C))) : Nat :=
  (rows.map fun row =>
    (row.map fun p => (p.filter zone.contains).length).min?.getD 0).sum

-- Split a piece into as many independent requests as its smallest footprint.
-- A failed matching proposes a region. Only the footprint check can reject it.
private def combinedRegion (board : List C) (rows : List (List (List C))) : List C :=
  let requests := rows.flatMap fun row =>
    let count := (row.map List.length).min?.getD 0
    let cells := row.flatten
    let bins := board.zipIdx.filterMap fun (c,i) => if cells.contains c then some i else none
    List.replicate count bins
  let problem : Matching := ⟨requests,List.replicate board.length ⟨0,1,by decide⟩⟩
  match problem.solve with
  | .overload bins => bins.filterMap fun i => board[i]?
  | _ => []

private def checkRegion (board : List C) (rows : List (List (List C))) (region : List C) :
    Option (List C × Nat) :=
  let zone := board.filter region.contains
  if zone.isEmpty || zone.length == board.length then none else
  let need := demand zone rows
  if zone.length < need then some (zone,need) else none

/-- Check individual reachable regions in item order, then try a combined
region from matching. Skip the whole board. The report lists cells in board
order and the sum of the minimum occupancies of the individual pieces. -/
def overload? (board : List C) (items : List I) : Option (List C × Nat) :=
  let rows := items.map (choicesOn allowed board)
  let zones := (rows.map fun row => board.filter row.flatten.contains).eraseDups
  (zones.findSome? (checkRegion board rows)).orElse fun _ =>
    if zones.length < 2 then none else checkRegion board rows (combinedRegion board rows)

theorem overload_region {board cells : List C} {items : List I} {need : Nat}
    (hit : overload? allowed board items = some (cells,need)) :
    cells.Sublist board ∧ cells ≠ [] ∧ cells.length < board.length ∧ cells.length < need := by
  let rows := items.map (choicesOn allowed board)
  have region (xs : List C) (found : checkRegion board rows xs = some (cells,need)) :
      cells.Sublist board ∧ cells ≠ [] ∧ cells.length < board.length ∧ cells.length < need := by
    unfold checkRegion at found
    dsimp only at found
    split at found
    · contradiction
    · rename_i proper
      split at found
      · rename_i lt
        cases found
        simp only [Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq,not_or] at proper
        have sub : (board.filter xs.contains).Sublist board := List.filter_sublist
        exact ⟨sub,proper.1,Nat.lt_of_le_of_ne sub.length_le proper.2,lt⟩
      · contradiction
  unfold overload? at hit
  dsimp only at hit
  generalize h : List.findSome? _ _ = result at hit
  cases result with
  | none =>
    rw [Option.orElse_none] at hit
    split at hit
    · contradiction
    · exact region _ hit
  | some r =>
    obtain ⟨_,xs,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp h
    cases hit
    exact region xs found

private theorem demand_le (zone board : List C) (items : List I) (ps : List (List C))
    (valid : legal allowed items ps) (fits : ∀ cells ∈ ps, (remove board cells).isSome) :
    demand zone (items.map (choicesOn allowed board)) ≤ (ps.flatten.filter zone.contains).length := by
  induction items generalizing ps with
  | nil => simp [demand]
  | cons i rest ih =>
    cases ps with
    | nil => contradiction
    | cons p tail =>
      obtain ⟨ne,mem,ok⟩ := valid
      have hit : p ∈ choicesOn allowed board i :=
        List.mem_filter.mpr ⟨mem,by simp [ne,fits p (by simp)]⟩
      simp only [demand,List.map_cons,List.sum_cons,List.flatten_cons,List.filter_append,
        List.length_append]
      refine Nat.add_le_add ?_ (ih tail ok (fun c m => fits c (by simp [m])))
      cases eq : ((choicesOn allowed board i).map fun p => (p.filter zone.contains).length).min? with
      | none => exact Nat.zero_le _
      | some n => exact (List.min?_eq_some_iff.mp eq).2 _ (List.mem_map_of_mem hit)

private theorem checkRegion_none (board : List C) (items : List I) (ps : List (List C))
    (free : List C) (valid : legal allowed items ps) (perm : board.Perm (ps.flatten ++ free))
    (region : List C) :
    checkRegion board (items.map (choicesOn allowed board)) region = none := by
  let zone := board.filter region.contains
  have small := demand_le allowed zone board items ps valid (removable board ps free perm)
  have size := (perm.filter zone.contains).length_eq
  rw [List.filter_append,List.length_append] at size
  have eq : board.filter zone.contains = zone := by
    apply List.filter_congr
    intro c h
    simp [zone,h]
  rw [eq] at size
  have no : ¬ zone.length < demand zone (items.map (choicesOn allowed board)) := by omega
  unfold checkRegion
  dsimp only
  rw [ite_eq_right no]
  simp

private theorem no_overload (board : List C) (items : List I) (ps : List (List C))
    (free : List C) (valid : legal allowed items ps) (perm : board.Perm (ps.flatten ++ free)) :
    overload? allowed board items = none := by
  have ok := checkRegion_none allowed board items ps free valid perm
  unfold overload?
  dsimp only
  rw [List.findSome?_eq_none_iff.mpr (fun x _ => ok x)]
  simp [ok]

private theorem capacity_ok (tight : Bool) (board : List C) (items : List I) (ps : List (List C))
    (spare : C → Bool) (free : List C) (valid : legal allowed items ps)
    (perm : board.Perm (ps.flatten ++ free)) (unused : free.all spare) :
    inspect allowed tight board items spare = none := by
  have fits := removable board ps free perm
  obtain ⟨lo,hi,candidates,eq,lower,upper,sub⟩ := within_bounds allowed board spare items ps valid fits
  have len := perm.length_eq
  rw [List.length_append] at len
  have required := (perm.filter (fun c => !spare c)).length_eq
  have empty : free.filter (fun c => !spare c) = [] :=
    List.filter_eq_nil_iff.mpr fun c m => by simp [List.all_eq_true.mp unused c m]
  rw [List.filter_append,empty,List.append_nil] at required
  have used : ps.flatten.filter candidates.contains = ps.flatten :=
    List.filter_eq_self.mpr fun c mem => List.contains_iff_mem.mpr (sub mem)
  have reachable := perm.filter candidates.contains
  rw [List.filter_append,used] at reachable
  have size := reachable.length_eq
  rw [List.length_append] at size
  have hits := (reachable.filter (fun c => !spare c)).length_eq
  rw [List.filter_append,List.length_append] at hits
  cases tight <;> simp only [inspect,eq,Bool.false_eq_true,↓reduceIte] <;>
    (repeat' split) <;> first | rfl | omega

private def search (board : List C) : List I → List (List (List C))
  | [] => if board.isEmpty then [[]] else []
  | i::is =>
    if (reachableIssue allowed board (i::is) (fun _ => false)).isSome then [] else
    (allowed i).eraseDups.flatMap fun cells =>
      if cells.isEmpty then [] else
      match remove board cells with
      | none => []
      | some left => (search left is).map (cells :: ·)

/-- Results follow item order. Every item occupies a nonempty allowed footprint. -/
def solve (board : List C) (items : List I) :=
  if board.Nodup ∧ overload? allowed board items = none then search allowed board items else []

private theorem search_iff (board : List C) (items : List I) (ps : List (List C)) :
    ps ∈ search allowed board items ↔ legal allowed items ps ∧ board.Perm ps.flatten := by
  induction items generalizing board ps with
  | nil => cases ps <;> cases board <;> simp [search,legal]
  | cons i is ih =>
    rw [search]
    split
    · rename_i bad
      refine iff_of_false (by simp) ?_
      rintro ⟨valid,perm⟩
      have ok := capacity_ok allowed true board (i::is) ps (fun _ => false) [] valid
        (by simpa using perm) rfl
      simp [reachableIssue,ok] at bad
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨p,hp,h⟩
      split at h
      · simp at h
      · rename_i ne
        split at h
        · simp at h
        · rename_i left eq
          obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp h
          obtain ⟨valid,perm⟩ := (ih left tail).mp ht
          exact ⟨⟨by simpa using ne,by simpa using hp,valid⟩,
            (remove_iff board p tail.flatten).mp ⟨left,eq,perm⟩⟩
    · cases ps with
      | nil => simp [legal]
      | cons p tail =>
        rintro ⟨⟨ne,hp,valid⟩,perm⟩
        obtain ⟨left,eq,h⟩ := (remove_iff board p tail.flatten).mpr perm
        refine ⟨p,by simpa using hp,?_⟩
        simp [ne,eq,ih,valid,h]

theorem solve_iff (board : List C) (items : List I) (ps : List (List C)) :
    ps ∈ solve allowed board items ↔ legal allowed items ps ∧ exactFit board ps = true := by
  by_cases h : overload? allowed board items = none
  · by_cases nd : board.Nodup <;> simp [solve,h,nd,search_iff,exactFit]
  · refine iff_of_false (by simp [solve,h]) ?_
    rintro ⟨valid,fit⟩
    have perm := (of_decide_eq_true fit : board.Nodup ∧ board.Perm ps.flatten).2
    exact h (no_overload allowed board items ps [] valid (by simpa using perm))

/-- Footprints follow item order. Free cells are the unused part of the board. -/
structure Packing (C : Type) where
  footprints : List (List C)
  free : List C
  deriving Repr, DecidableEq

variable (spare : C → Bool)

private def packFrom (board : List C) : List I → Option (Packing C)
  | [] => if board.all spare then some ⟨[],board⟩ else none
  | i :: rest =>
    if (reachableIssue allowed board (i :: rest) spare).isSome then none else
    (allowed i).eraseDups.findSome? fun cells => do
      if cells.isEmpty then none else
        let left ← remove board cells
        let tail ← packFrom left rest
        return ⟨cells :: tail.footprints,tail.free⟩

/-- Stop after the first packing. Only cells accepted by `spare` may remain empty. -/
def pack? (board : List C) (items : List I) (spare : C → Bool := fun _ => true) :=
  if board.Nodup ∧ overload? allowed board items = none then packFrom allowed spare board items else none

def Fits (board : List C) (items : List I) (r : Packing C) : Prop :=
  board.Nodup ∧ legal allowed items r.footprints ∧
    board.Perm (r.footprints.flatten ++ r.free) ∧ r.free.all spare

theorem overload_sound (board : List C) (items : List I)
    (blocked : (overload? allowed board items).isSome) :
    ∀ r, ¬ Fits allowed spare board items r := by
  rintro r ⟨_,valid,perm,_⟩
  simp [no_overload allowed board items r.footprints r.free valid perm] at blocked

theorem capacityIssue_sound (board : List C) (items : List I)
    (blocked : (capacityIssue allowed board items spare).isSome) :
    ∀ r, ¬ Fits allowed spare board items r := by
  rintro r ⟨_,valid,perm,yes⟩
  have ok := capacity_ok allowed false board items r.footprints spare r.free valid perm yes
  simp [capacityIssue,ok] at blocked

theorem reachableIssue_sound (board : List C) (items : List I)
    (blocked : (reachableIssue allowed board items spare).isSome) :
    ∀ r, ¬ Fits allowed spare board items r := by
  rintro r ⟨_,valid,perm,yes⟩
  have ok := capacity_ok allowed true board items r.footprints spare r.free valid perm yes
  simp [reachableIssue,ok] at blocked

private theorem packFrom_spec (board : List C) (items : List I) :
    let ok := fun r : Packing C => legal allowed items r.footprints ∧
      board.Perm (r.footprints.flatten ++ r.free) ∧ r.free.all spare
    match packFrom allowed spare board items with
    | some r => ok r
    | none => ∀ r, ¬ ok r := by
  induction items generalizing board with
  | nil =>
    rw [packFrom]
    by_cases no : board.all spare
    · rw [ite_eq_left no]
      exact ⟨trivial,by simp,no⟩
    · rw [ite_eq_right no]
      dsimp only
      rintro ⟨ps,free⟩ ⟨valid,perm,yes⟩
      cases ps with
      | cons => contradiction
      | nil =>
        have eq : board.Perm free := by simpa using perm
        exact no (eq.all_eq.trans yes)
  | cons i rest ih =>
    rw [packFrom]
    dsimp only
    by_cases bad : (reachableIssue allowed board (i :: rest) spare).isSome
    · rw [ite_eq_left bad]
      rintro r ⟨valid,perm,yes⟩
      have ok := capacity_ok allowed true board (i :: rest) r.footprints spare r.free valid perm yes
      simp [reachableIssue,ok] at bad
    rw [ite_eq_right bad]
    generalize h : List.findSome? _ _ = result
    cases result with
    | some r =>
      obtain ⟨before,cells,after,order,hit,_⟩ := List.findSome?_eq_some_iff.mp h
      have mem : cells ∈ allowed i := by
        have m : cells ∈ (allowed i).eraseDups := by rw [order]; simp
        simpa using m
      by_cases empty : cells.isEmpty
      · simp [empty] at hit
      cases removed : remove board cells with
      | none => simp [empty,removed] at hit
      | some left =>
        specialize ih left
        cases tail : packFrom allowed spare left rest with
        | none => simp [empty,removed,tail] at hit
        | some out =>
          simp [empty,removed,tail] at hit
          subst r
          rw [tail] at ih
          obtain ⟨valid,perm,yes⟩ := ih
          refine ⟨⟨by simpa using empty,mem,valid⟩,?_,yes⟩
          simp only [List.flatten_cons,List.append_assoc]
          exact (remove_iff _ _ _).mp ⟨left,removed,perm⟩
    | none =>
      rintro ⟨ps,free⟩ ⟨valid,perm,yes⟩
      cases ps with
      | nil => contradiction
      | cons cells ps =>
        obtain ⟨ne,mem,valid⟩ := valid
        simp only [List.flatten_cons,List.append_assoc] at perm
        obtain ⟨left,removed,leftover⟩ := (remove_iff _ _ _).mpr perm
        have miss := List.findSome?_eq_none_iff.mp h cells (by simpa using mem)
        specialize ih left
        cases tail : packFrom allowed spare left rest with
        | some out => simp [ne,removed,tail] at miss
        | none =>
          rw [tail] at ih
          exact ih ⟨ps,free⟩ ⟨valid,leftover,yes⟩

theorem pack_spec (board : List C) (items : List I) :
    match pack? allowed board items spare with
    | some r => Fits allowed spare board items r
    | none => ∀ r, ¬ Fits allowed spare board items r := by
  unfold pack?
  by_cases nd : board.Nodup ∧ overload? allowed board items = none
  · rw [ite_eq_left nd]
    have spec := packFrom_spec allowed spare board items
    cases h : packFrom allowed spare board items <;> rw [h] at spec <;>
      simpa only [Fits,nd.1,true_and] using spec
  · rw [ite_eq_right nd]
    exact fun r h => nd ⟨h.1,no_overload allowed board items r.footprints r.free h.2.1 h.2.2.1⟩

omit [DecidableEq C] in
theorem Fits.free_iff {board : List C} {items : List I} {r : Packing C}
    (ok : Fits allowed spare board items r) (c : C) :
    c ∈ r.free ↔ c ∈ board ∧ c ∉ r.footprints.flatten := by
  have nd := List.nodup_append.mp (ok.2.2.1.nodup ok.1)
  rw [ok.2.2.1.mem_iff,List.mem_append]
  exact ⟨fun m => ⟨.inr m,fun used => nd.2.2 c used c m rfl⟩,
    fun h => h.1.resolve_left h.2⟩

/-- Existence depends only on legal footprints, disjointness, board membership
and coverage of every cell that cannot be left empty. -/
theorem pack_iff (board : List C) (items : List I) :
    (pack? allowed board items spare).isSome ↔ board.Nodup ∧
      ∃ ps, legal allowed items ps ∧ ps.flatten.Nodup ∧ ps.flatten ⊆ board ∧
        ∀ c ∈ board, ¬ spare c → c ∈ ps.flatten := by
  have spec := pack_spec allowed spare board items
  constructor
  · intro yes
    obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp yes
    rw [hit] at spec
    have ok : Fits allowed spare board items r := spec
    have perm := ok.2.2.1
    refine ⟨ok.1,_,ok.2.1,(List.nodup_append.mp (perm.nodup ok.1)).1,
      fun _ m => perm.mem_iff.mpr (List.mem_append_left _ m),?_⟩
    intro c mem required
    exact Classical.byContradiction fun miss => required
      (List.all_eq_true.mp ok.2.2.2 c ((Fits.free_iff allowed spare ok c).mpr ⟨mem,miss⟩))
  · rintro ⟨nd,ps,legalPs,unique,sub,required⟩
    let free := board.filter fun c => !ps.flatten.contains c
    have free_iff (c) : c ∈ free ↔ c ∈ board ∧ c ∉ ps.flatten := by simp [free]
    have both : (ps.flatten ++ free).Nodup := by
      refine List.nodup_append.mpr ⟨unique,nd.filter _,?_⟩
      rintro c used _ m rfl
      exact ((free_iff _).mp m).2 used
    have perm : board.Perm (ps.flatten ++ free) := by
      apply (List.perm_ext_iff_of_nodup nd both).mpr
      intro c
      rw [List.mem_append,free_iff]
      have : c ∈ ps.flatten → c ∈ board := fun m => sub m
      grind
    have all : free.all spare := by
      apply List.all_eq_true.mpr
      intro c m
      obtain ⟨mem,unused⟩ := (free_iff _).mp m
      exact Classical.byContradiction fun bad => unused (required c mem bad)
    cases hit : pack? allowed board items spare with
    | some => rfl
    | none =>
      rw [hit] at spec
      exact (spec ⟨ps,free⟩ ⟨nd,legalPs,perm,all⟩).elim

omit [DecidableEq C] in
private theorem restrictLegal {xs ys : List I} {ps : List (List C)}
    (sub : xs.Sublist ys) (ok : legal allowed ys ps) :
    ∃ qs, legal allowed xs qs ∧ qs.flatten.Sublist ps.flatten := by
  induction sub generalizing ps with
  | slnil => exact ⟨[],trivial,List.nil_sublist _⟩
  | cons i _ ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨qs,h,s⟩ := ih ok.2.2
      exact ⟨qs,h,s.trans (List.sublist_append_right _ _)⟩
  | cons_cons i _ ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨qs,h,s⟩ := ih ok.2.2
      exact ⟨p::qs,⟨ok.1,ok.2.1,h⟩,s.append_left p⟩

/-- Removing items preserves packability when every cell may stay empty. -/
theorem pack_sublist {board : List C} {xs ys : List I} (sub : xs.Sublist ys)
    (ok : (pack? allowed board ys).isSome) : (pack? allowed board xs).isSome := by
  obtain ⟨nd,ps,h,unique,inside,_⟩ := (pack_iff allowed _ _ _).mp ok
  obtain ⟨qs,legalQs,s⟩ := restrictLegal allowed sub h
  exact (pack_iff allowed _ _ _).mpr
    ⟨nd,qs,legalQs,unique.sublist s,s.subset.trans inside,by simp⟩

/-- Isolate one irreducible conflict with all cells optional. A malformed board
with duplicate cells fails even for the empty item list. -/
def conflict? (board : List C) (items : List I) : Option (List I) :=
  let test := fun xs => (pack? allowed board xs).isSome
  if test items then none else some (Assignment.isolate test items)

theorem conflict_none_iff (board : List C) (items : List I) :
    conflict? allowed board items = none ↔ (pack? allowed board items).isSome := by
  cases h : pack? allowed board items <;> simp [conflict?,h]

theorem conflict_minimal {board : List C} {items core : List I}
    (hit : conflict? allowed board items = some core) :
    core.Sublist items ∧ ¬ (pack? allowed board core).isSome ∧
      ∀ xs, xs.Sublist core → xs.length < core.length → (pack? allowed board xs).isSome := by
  unfold conflict? at hit
  dsimp only at hit
  split at hit
  · contradiction
  · rename_i bad
    cases hit
    exact Assignment.isolate_spec (fun xs => (pack? allowed board xs).isSome)
      (fun xs => (pack? allowed board xs).isSome = true) (fun _ => Iff.rfl)
      (fun sub => pack_sublist allowed sub) items bad

/-- Relaxing occupancy requirements on the board preserves feasibility. -/
theorem pack_relax {board : List C} {items : List I} {before after : C → Bool}
    (relax : ∀ c ∈ board, before c → after c)
    (ok : (pack? allowed board items before).isSome) :
    (pack? allowed board items after).isSome := by
  obtain ⟨nd,ps,h,unique,inside,covered⟩ := (pack_iff allowed _ _ _).mp ok
  exact (pack_iff allowed _ _ _).mpr ⟨nd,ps,h,unique,inside,
    fun c mem req => covered c mem (fun free => req (relax c mem free))⟩

/-- Hold the inventory fixed and isolate an irreducible set of required cells.
An empty conflict means the items fail even with every cell optional. -/
def coverageConflict? (board : List C) (items : List I) (spare : C → Bool) : Option (List C) :=
  if (pack? allowed board items spare).isSome then none
  else some (Assignment.isolate
    (fun required : List C => (pack? allowed board items (fun c => !required.contains c)).isSome)
    (board.filter fun c => !spare c))

theorem coverageConflict_none_iff (board : List C) (items : List I) (spare : C → Bool) :
    coverageConflict? allowed board items spare = none ↔ (pack? allowed board items spare).isSome := by
  cases h : pack? allowed board items spare <;> simp [coverageConflict?,h]

theorem coverageConflict_minimal {board core : List C} {items : List I} {spare : C → Bool}
    (hit : coverageConflict? allowed board items spare = some core) :
    core.Sublist (board.filter fun c => !spare c) ∧
    ¬ (pack? allowed board items (fun c => !core.contains c)).isSome ∧
    ∀ xs : List C, xs.Sublist core → xs.length < core.length →
      (pack? allowed board items (fun c => !xs.contains c)).isSome := by
  unfold coverageConflict? at hit
  split at hit
  · contradiction
  · rename_i bad
    cases hit
    let test := fun xs : List C => (pack? allowed board items (fun c => !xs.contains c)).isSome
    refine Assignment.isolate_spec test (fun xs => test xs = true) (fun _ => Iff.rfl) ?_ _ ?_
    · intro xs ys sub ok
      apply pack_relax allowed _ ok
      intro c _ free
      simp at free ⊢
      exact fun mem => free (sub.subset mem)
    · intro ok
      apply bad
      apply pack_relax allowed _ ok
      intro c mem free
      simpa [mem] using free

theorem coverageConflict_empty_iff (board : List C) (items : List I) (spare : C → Bool) :
    coverageConflict? allowed board items spare = some [] ↔ pack? allowed board items = none := by
  constructor
  · intro hit
    have bad := (coverageConflict_minimal allowed hit).2.1
    simpa using bad
  · intro bad
    cases hit : coverageConflict? allowed board items spare with
    | none =>
      have ok := (coverageConflict_none_iff allowed _ _ _).mp hit
      have free := pack_relax allowed (after := fun _ => true) (by simp) ok
      rw [bad] at free
      contradiction
    | some core =>
      cases core with
      | nil => rfl
      | cons c rest =>
        have free := (coverageConflict_minimal allowed hit).2.2 [] (List.nil_sublist _) (by simp)
        simp [bad] at free

/-- Board cells used by at least one individually valid footprint, in board order. -/
def candidateCells (board : List C) (items : List I) : List C :=
  let cells := items.flatMap fun i =>
    ((allowed i).filter fun p => (remove board p).isSome).flatten
  board.filter cells.contains

theorem mem_candidateCells_iff (board : List C) (items : List I) (c : C) :
    c ∈ candidateCells allowed board items ↔
      ∃ i ∈ items, ∃ p ∈ allowed i, c ∈ p ∧ ∃ rest, board.Perm (p ++ rest) := by
  simp only [candidateCells,List.mem_filter,List.contains_iff_mem,List.mem_flatMap,
    List.mem_flatten,Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,i,hi,p,⟨hp,rest,h⟩,hc⟩
    exact ⟨i,hi,p,hp,hc,rest,(remove_iff _ _ _).mp ⟨rest,h,.refl _⟩⟩
  · rintro ⟨i,hi,p,hp,hc,rest,h⟩
    obtain ⟨left,hit,_⟩ := (remove_iff _ _ _).mpr h
    exact ⟨h.mem_iff.mpr (List.mem_append_left _ hc),i,hi,p,⟨hp,left,hit⟩,hc⟩

open Motion in
/-- Translate a shape at each supplied pivot after a quarter-turn rotation. -/
def placements (board pivots : List Point) (turns : List Rotation) (shape : List Point) :=
  let before := fun (a b : Point) => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  let candidates := pivots.flatMap fun p => turns.map fun r =>
    (shape.map (Frame.world ⟨p,r⟩)).mergeSort before
  (candidates.filter fun cells =>
    !cells.isEmpty && cells.Nodup && cells.all board.contains).eraseDups

end Gamelib.Cover
