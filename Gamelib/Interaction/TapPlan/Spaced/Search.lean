import Gamelib.Core.Foundation.Types
import Gamelib.Interaction.TapPlan.Instant

/-! Search a finite grid of tap times when chart order does not permit an ordered sweep. -/

namespace Gamelib.InputCue.TapPlan.Internal

variable {K : Type} [DecidableEq K]

private def protect (bs : Blocks K) (p : Prompt K) (t g : Nat) : Blocks K := fun k =>
  let lo := min p.start (t + 1 - g)
  if h : k = p.key ∧ lo < t + g then ⟨lo,t+g,h.2⟩ :: bs k else bs k

private theorem free_protect (bs : Blocks K) (p : Prompt K) (t g : Nat)
    (xs : Timeline Nat K) :
    Free (protect bs p t g) xs ↔ Free bs xs ∧
      (∀ y ∈ xs, y.event = p.key → p.start ≤ y.atTime → t ≤ y.atTime) ∧
      (∀ y ∈ xs, y.event = p.key → t+g ≤ y.atTime ∨ y.atTime+g ≤ t) := by
  constructor
  · intro h
    have safe (y : Timed Nat K) (m : y ∈ xs) (k : y.event = p.key) :
        y.atTime < min p.start (t+1-g) ∨ t+g ≤ y.atTime := by
      by_cases lt : min p.start (t+1-g) < t+g
      · have no := h y m ⟨_,_,lt⟩ (by simp [protect,k,lt])
        simp [Window.active] at no
        omega
      omega
    refine ⟨?_,fun y m k => ?_,fun y m k => ?_⟩
    · intro y m w hw
      apply h y m
      unfold protect
      dsimp only
      split <;> simp [hw]
    · have := safe y m k
      omega
    · have := safe y m k
      omega
  · rintro ⟨free,priority,space⟩ y m w hw
    simp only [protect] at hw
    split at hw
    · rename_i h
      rcases List.mem_cons.mp hw with rfl | old
      · have := priority y m h.1
        have := space y m h.1
        simp [Window.active]
        omega
      exact free y m w old
    exact free y m w hw

-- A schedule can be moved left onto a finite set of ticks. The anchors are
-- target starts and blocked interval ends. Each earlier tap can add one gap.
private def anchors (bs : Blocks K) (cs : List (InputCue K)) (k : K) :=
  0 :: ((bs k).map Window.stop ++ cs.filterMap fun
    | .press p => if p.key = k then some p.target.first else none
    | .rest .. => none)

private def grid (base : List Nat) (g n : Nat) : List Nat :=
  base.flatMap fun b => (List.range (n+1)).map fun i => b + i*g

private theorem grid_mem (base : List Nat) (g n t : Nat) :
    t ∈ grid base g n ↔ ∃ b ∈ base, ∃ i, i ≤ n ∧ b + i*g = t := by
  simp [grid,List.mem_flatMap,Nat.lt_succ_iff]

private def rank (xs : Timeline Nat K) (t : Nat) := xs.countP (·.atTime < t)

omit [DecidableEq K] in
private theorem rank_mono (xs : Timeline Nat K) {s t : Nat} (le : s ≤ t) :
    rank xs s ≤ rank xs t := by
  unfold rank
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> split <;> omega

omit [DecidableEq K] in
private theorem rank_lt (xs : Timeline Nat K) (x : Timed Nat K) (mem : x ∈ xs)
    {t : Nat} (lt : x.atTime < t) : rank xs x.atTime < rank xs t := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    have le := rank_mono ys (Nat.le_of_lt lt)
    rcases List.mem_cons.mp mem with rfl | m
    · simp [rank,lt] at le ⊢
      omega
    · have := ih m
      unfold rank at *
      simp only [List.countP_cons,decide_eq_true_eq]
      split <;> split <;> omega

private def snap (base : List Nat) (g n t : Nat) :=
  (0 :: (grid base g n).filter (· ≤ t)).max (by simp)

private theorem snap_spec (base : List Nat) (zero : 0 ∈ base) (g n t : Nat) :
    snap base g n t ∈ grid base g n ∧ snap base g n t ≤ t ∧
    ∀ u ∈ grid base g n, u ≤ t → u ≤ snap base g n t := by
  have mem : snap base g n t ∈ 0 :: (grid base g n).filter (· ≤ t) := List.max_mem _
  have first : snap base g n t ∈ grid base g n ∧ snap base g n t ≤ t := by
    rcases List.mem_cons.mp mem with eq | m
    · rw [eq]
      exact ⟨(grid_mem ..).mpr ⟨0,zero,0,by simp⟩,Nat.zero_le _⟩
    simpa using List.mem_filter.mp m
  refine ⟨first.1,first.2,?_⟩
  intro u m le
  have hit : u ∈ 0 :: (grid base g n).filter (· ≤ t) := by simp [m,le]
  exact List.le_max_of_mem hit

private theorem snap_step (base : List Nat) (zero : 0 ∈ base) (g n m s t d : Nat)
    (le : s + d*g ≤ t) (bound : n + d ≤ m) :
    snap base g n s + d*g ≤ snap base g m t := by
  obtain ⟨mem,small,_⟩ := snap_spec base zero g n s
  apply (snap_spec base zero g m t).2.2
  · obtain ⟨b,h,i,hi,eq⟩ := (grid_mem ..).mp mem
    exact (grid_mem ..).mpr ⟨b,h,i+d,by omega,by rw [Nat.add_mul,← Nat.add_assoc,eq]⟩
  omega

private def project (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K))
    (xs : Timeline Nat K) (x : Timed Nat K) : Timed Nat K :=
  ⟨snap (anchors bs cs x.event) (gap x.event) (rank xs x.atTime) x.atTime,x.event⟩

private theorem project_step (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K))
    (xs : Timeline Nat K) (x y : Timed Nat K) (same : y.event = x.event)
    (d : Nat) (le : x.atTime + d * gap x.event ≤ y.atTime)
    (bound : rank xs x.atTime + d ≤ rank xs y.atTime) :
    (project gap bs cs xs x).atTime + d * gap x.event ≤ (project gap bs cs xs y).atTime := by
  simp only [project,same]
  exact snap_step _ (by simp [anchors]) _ _ _ _ _ _ le bound

private theorem project_bounds (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K))
    (xs : Timeline Nat K) (x : Timed Nat K) :
    (project gap bs cs xs x).atTime ≤ x.atTime ∧
    ∀ b ∈ anchors bs cs x.event, b ≤ x.atTime → b ≤ (project gap bs cs xs x).atTime := by
  obtain ⟨_,le,best⟩ := snap_spec (anchors bs cs x.event) (by simp [anchors]) (gap x.event)
    (rank xs x.atTime) x.atTime
  exact ⟨le,fun b m h => best b ((grid_mem ..).mpr ⟨b,m,0,by simp⟩) h⟩

private theorem project_matches (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K))
    (xs : Timeline Nat K) (rows : List (InputCue K)) (ys : Timeline Nat K)
    (sub : ∀ c ∈ rows, c ∈ cs) (ok : Matches rows ys) :
    Matches rows (ys.map (project gap bs cs xs)) := by
  induction rows generalizing ys with
  | nil => simp [Matches] at ok; simp [Matches,ok]
  | cons c rows ih =>
    have tail := fun d (m : d ∈ rows) => sub d (List.mem_cons_of_mem _ m)
    cases c with
    | rest => exact ih ys tail ok
    | press p =>
      cases ys with
      | nil => contradiction
      | cons x ys =>
        obtain ⟨key,⟨first,last⟩,priority,rest⟩ := ok
        have anchor : p.target.first ∈ anchors bs cs x.event := by
          refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_filterMap.mpr ?_))
          exact ⟨.press p,sub _ (by simp),by simp [key]⟩
        obtain ⟨le,lower⟩ := project_bounds gap bs cs xs x
        refine ⟨key,⟨lower _ anchor first,Nat.le_trans le last⟩,?_,ih ys tail rest⟩
        intro z mem same start
        obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
        have before := priority y m same (Nat.le_trans start (project_bounds gap bs cs xs y).1)
        simpa using project_step gap bs cs xs x y (same.trans key.symm)
          0 (by simpa using before) (by simpa using rank_mono xs before)

private theorem project_spaced (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K))
    (xs : Timeline Nat K) (sep : Spaced gap xs) :
    Spaced gap (xs.map (project gap bs cs xs)) := by
  have move (x y : Timed Nat K) (m : x ∈ xs) (same : y.event = x.event)
      (h : x.atTime + gap x.event ≤ y.atTime) :
      (project gap bs cs xs x).atTime + gap x.event ≤ (project gap bs cs xs y).atTime := by
    by_cases zero : gap x.event = 0
    · have le : x.atTime ≤ y.atTime := by omega
      simpa [zero] using project_step gap bs cs xs x y same 0
        (by simpa using le) (by simpa using rank_mono xs le)
    simpa using project_step gap bs cs xs x y same 1 (by simpa using h)
      (rank_lt xs x m (by omega))
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ sep
  intro x y mx my h same
  change y.event = x.event at same
  rcases h same with a | b
  · exact Or.inl (move x y mx same a)
  · right
    rw [← same] at b
    have := move y x my same.symm b
    rw [same] at this
    exact this

private theorem project_free (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K))
    (xs : Timeline Nat K) (free : Free bs xs) : Free bs (xs.map (project gap bs cs xs)) := by
  intro y mem w hw hit
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
  change w ∈ bs x.event at hw
  have anchor : w.stop ∈ anchors bs cs x.event :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hw))
  obtain ⟨le,lower⟩ := project_bounds gap bs cs xs x
  have before := lower w.stop anchor
  have outside := free x m w hw
  simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq] at hit outside
  omega

omit [DecidableEq K] in
private theorem matches_length (cs : List (InputCue K)) (xs : Timeline Nat K) (ok : Matches cs xs) :
    xs.length ≤ cs.length := by
  induction cs generalizing xs with
  | nil => simp [Matches] at ok; simp [ok]
  | cons c cs ih =>
    cases c with
    | rest => exact Nat.le_succ_of_le (ih xs ok)
    | press =>
      cases xs with
      | nil => contradiction
      | cons x xs => exact Nat.succ_le_succ (ih xs ok.2.2.2)

-- Start at the quotient just below the target and discard any rounding miss.
private def offsets (b g n : Nat) (span : Interval Nat) :=
  if g = 0 then [b] else
  let lo := (span.first - b) / g
  let hi := min n ((span.last - b) / g)
  (List.range' lo (hi+1-lo)).map fun j => b + j*g

private theorem offsets_iff (b g n t : Nat) (span : Interval Nat) (hit : span.contains t) :
    t ∈ offsets b g n span ↔ ∃ j, j ≤ n ∧ b + j*g = t := by
  rw [offsets]
  split
  · rename_i h
    subst g
    simp [eq_comm]
    exact fun _ => ⟨0,Nat.zero_le _⟩
  · rename_i nz
    have pos : 0 < g := by omega
    obtain ⟨left,right⟩ := hit
    simp only [List.mem_map,List.mem_range',Nat.one_mul]
    constructor
    · rintro ⟨j,⟨i,le,eq⟩,atTime⟩
      exact ⟨j,by omega,atTime⟩
    · rintro ⟨j,le,atTime⟩
      have high : j ≤ (span.last-b)/g := (Nat.le_div_iff_mul_le pos).mpr (by omega)
      have low : (span.first-b)/g ≤ j := by
        rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
        omega
      exact ⟨j,⟨j-(span.first-b)/g,by omega,by omega⟩,atTime⟩

private def candidates (gap : K → Nat) (bs : Blocks K) (p : Prompt K) (cs : List (InputCue K)) :=
  let base := anchors bs (.press p :: cs) p.key
  let n := cs.length+1
  let blocks := bs p.key
  let ticks := base.flatMap fun b => offsets b (gap p.key) n p.target
  let valid := ticks.filter fun t => p.target.contains t && !blocks.any (·.active t)
  (Std.HashSet.ofList valid).toList.mergeSort (fun a b => a ≤ b)

private theorem candidates_iff (gap : K → Nat) (bs : Blocks K) (p : Prompt K)
    (cs : List (InputCue K)) (t : Nat) :
    t ∈ candidates gap bs p cs ↔
      t ∈ grid (anchors bs (.press p :: cs) p.key) (gap p.key) (cs.length+1) ∧
      p.target.contains t ∧ ∀ w ∈ bs p.key, ¬w.active t := by
  by_cases h : p.target.contains t
  · simp [candidates,Std.HashSet.mem_ofList,List.any_eq_false,List.mem_flatMap,
      offsets_iff _ _ _ _ _ h,grid_mem,h]
  simp [candidates,Std.HashSet.mem_ofList,h]

private theorem choice (gap : K → Nat) (bs : Blocks K) (p : Prompt K)
    (cs : List (InputCue K)) (xs : Timeline Nat K) (ok : Matches (.press p :: cs) xs)
    (free : Free bs xs) (sep : Spaced gap xs) :
    ∃ t ∈ candidates gap bs p cs, ∃ ys, Matches cs ys ∧
      Free (protect bs p t (gap p.key)) ys ∧ Spaced gap ys := by
  let rows := .press p :: cs
  have valid := project_matches gap bs rows xs rows xs (fun _ h => h) ok
  have clean := project_free gap bs rows xs free
  have spaced := project_spaced gap bs rows xs sep
  have len := matches_length rows xs ok
  cases xs with
  | nil => contradiction
  | cons x xs =>
    let move := project gap bs rows (x::xs)
    obtain ⟨key,target,after,tail⟩ := valid
    change x.event = p.key at key
    have onGrid : (move x).atTime ∈ grid (anchors bs rows x.event) (gap x.event) (cs.length+1) := by
      have h := (snap_spec (anchors bs rows x.event) (by simp [anchors]) (gap x.event)
        (rank (x::xs) x.atTime) x.atTime).1
      obtain ⟨b,m,i,hi,eq⟩ := (grid_mem ..).mp h
      exact (grid_mem ..).mpr ⟨b,m,i,Nat.le_trans hi (Nat.le_trans List.countP_le_length len),eq⟩
    have safe : ∀ w ∈ bs x.event, ¬w.active (move x).atTime := clean (move x) (by simp [move])
    rw [key] at onGrid safe
    obtain ⟨dist,rest⟩ := List.pairwise_cons.mp spaced
    change ∀ y ∈ xs.map move, y.event = x.event →
      (move x).atTime + gap x.event ≤ y.atTime ∨ y.atTime + gap x.event ≤ (move x).atTime at dist
    rw [key] at dist
    refine ⟨(move x).atTime,(candidates_iff ..).mpr ⟨onGrid,target,safe⟩,xs.map move,tail,
      (free_protect ..).mpr ⟨?_,after,dist⟩,rest⟩
    exact fun y m => clean y (List.mem_cons_of_mem _ m)

private def spacedSolve (gap : K → Nat) (bs : Blocks K) :
    List (InputCue K) → Option (Timeline Nat K)
  | [] => some []
  | .rest .. :: cs => spacedSolve gap bs cs
  | .press p :: cs =>
    (candidates gap bs p cs).findSome? fun t =>
      (spacedSolve gap (protect bs p t (gap p.key)) cs).map (⟨t,p.key⟩ :: ·)

private theorem spacedSolve_spec (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K)) :
    match spacedSolve gap bs cs with
    | some xs => Matches cs xs ∧ Free bs xs ∧ Spaced gap xs
    | none => ∀ xs, Matches cs xs → Free bs xs → ¬Spaced gap xs := by
  induction cs generalizing bs with
  | nil => simp [spacedSolve,Matches,Free,Spaced]
  | cons c cs ih =>
    cases c with
    | rest k s =>
      rw [spacedSolve]
      have tail := ih bs
      cases eq : spacedSolve gap bs cs <;> rw [eq] at tail <;> exact tail
    | press p =>
      rw [spacedSolve]
      split
      · rename_i found
        obtain ⟨pre,t,post,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp found
        have m : t ∈ candidates gap bs p cs := by rw [eq]; simp
        obtain ⟨_,target,clear⟩ := (candidates_iff ..).mp m
        obtain ⟨ys,sol,rfl⟩ := Option.map_eq_some_iff.mp hit
        have tail := ih (protect bs p t (gap p.key))
        rw [sol] at tail
        obtain ⟨free,priority,space⟩ := (free_protect ..).mp tail.2.1
        refine ⟨⟨rfl,target,priority,tail.1⟩,?_,List.pairwise_cons.mpr ⟨space,tail.2.2⟩⟩
        intro y mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact clear
        exact free y m
      · rename_i miss
        intro xs ok free sep
        obtain ⟨t,m,ys,tail,allowed,rest⟩ := choice gap bs p cs xs ok free sep
        have no := List.findSome?_eq_none_iff.mp miss t m
        simp only [Option.map_eq_none_iff] at no
        have fail := ih (protect bs p t (gap p.key))
        rw [no] at fail
        exact fail ys tail allowed rest

def dispatch (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K)) :=
  if ordered cs then inOrder gap bs cs else spacedSolve gap bs cs

theorem dispatch_spec (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K)) :
    match dispatch gap bs cs with
    | some xs => Matches cs xs ∧ Free bs xs ∧ Spaced gap xs
    | none => ∀ xs, Matches cs xs → Free bs xs → ¬Spaced gap xs := by
  by_cases h : ordered cs
  · rw [dispatch,ite_eq_left h]
    exact inOrder_spec gap bs cs h
  rw [dispatch,ite_eq_right h]
  exact spacedSolve_spec gap bs cs

end Gamelib.InputCue.TapPlan.Internal
