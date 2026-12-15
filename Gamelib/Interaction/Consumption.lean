import Std.Data.HashSet
import Gamelib.Core.Threshold
import Gamelib.Interaction.Basic

namespace Gamelib

structure KeyChange (K : Type) where
  key : K
  down : Bool
  deriving Repr, DecidableEq

structure Press (K : Type) where
  id : Nat
  key : K
  tick : Nat
  deriving Repr, DecidableEq

/-- Include the whole observation window. The inner interval scores on-time presses. -/
structure Prompt (K : Type) where
  key : K
  start : Nat
  target : Interval Nat
  stop : Nat
  begins : start ≤ target.first := by decide
  ends : target.last ≤ stop := by decide

inductive Judgment where
  | pending | early | hit | late | missed
  deriving DecidableEq, Repr

namespace Press
variable {K : Type} [DecidableEq K]

/-- IDs refer to original input positions. Equal timestamps retain source order. -/
def edges (events : Timeline Nat (KeyChange K)) (held : List K := []) : List (Press K) :=
  Id.run do
    let mut down := held.eraseDups
    let mut out := #[]
    for (e,i) in events.zipIdx.mergeSort (fun a b => a.1.atTime ≤ b.1.atTime) do
      let k := e.event.key
      if e.event.down then
        unless down.contains k do
          out := out.push ⟨i,k,e.atTime⟩
          down := k::down
      else down := down.erase k
    return out.toList

/-- Fresh presses retain distinct input positions, even for unsorted recordings. -/
theorem edges_unique (events : Timeline Nat (KeyChange K)) (held : List K := []) :
    ((edges events held).map Press.id).Nodup := by
  let rows := events.zipIdx.mergeSort (fun a b => a.1.atTime ≤ b.1.atTime)
  have ids : ((#[] : Array (Press K)).toList.map Press.id ++ rows.map Prod.snd).Nodup := by
    simp only [List.map_nil,List.nil_append]
    apply ((List.mergeSort_perm _ _).symm.map Prod.snd).nodup
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  unfold edges
  generalize (#[] : Array (Press K)) = arr at ids ⊢
  generalize held.eraseDups = d
  unfold rows at ids
  generalize events.zipIdx.mergeSort (fun a b => a.1.atTime ≤ b.1.atTime) = rs at ids ⊢
  induction rs generalizing arr d with
  | nil => simpa using ids
  | cons x rs ih =>
    obtain ⟨e,i⟩ := x
    rw [List.map_cons] at ids
    have skip : (arr.toList.map Press.id ++ rs.map Prod.snd).Nodup :=
      ids.sublist (List.Sublist.append_left (List.Sublist.cons _ (List.Sublist.refl _)) _)
    by_cases h : e.event.down
    · by_cases mem : e.event.key ∈ d
      · simpa [List.forIn_cons,h,mem] using ih arr d skip
      have add := ih (arr.push ⟨i,e.event.key,e.atTime⟩) (e.event.key :: d) (by simpa using ids)
      simpa [List.forIn_cons,h,mem] using add
    simpa [List.forIn_cons,h] using ih arr (d.erase e.event.key) skip

def remaining (xs : List (Press K)) (used : List Nat) :=
  xs.filter fun x => !used.contains x.id

omit [DecidableEq K] in
theorem unused (xs : List (Press K)) (used : List Nat) (x : Press K)
    (h : x ∈ remaining xs used) : x.id ∉ used := by
  simpa using (List.mem_filter.mp h).2

private def remainingFast (xs : List (Press K)) (used : List Nat) :=
  if used.isEmpty then xs
  else if used.length ≤ 16 || xs.length ≤ 2048 then xs.filter fun x => !used.contains x.id
  else
    let seen := Std.HashSet.ofList used
    xs.filter fun x => !seen.contains x.id

omit [DecidableEq K] in
@[csimp] private theorem remaining_eq : @remaining = @remainingFast := by
  funext K xs used
  simp only [remaining,remainingFast,Std.HashSet.contains_ofList,ite_self]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    exact List.filter_eq_self.mpr (by simp)
  · rfl

end Press

structure Judgments (K : Type) where
  results : List (Judgment × Option Nat)
  unused : List (Press K)
  unique : (results.filterMap Prod.snd).Nodup

namespace Prompt
variable {K : Type} [DecidableEq K]

private def score (p : Prompt K) (t : Nat) : Judgment :=
  if t < p.target.first then .early else if t ≤ p.target.last then .hit else .late

private def assign (now : Nat) (xs : List (Press K)) :
    List (Prompt K) → List (Judgment × Option Nat)
  | [] => []
  | p::ps =>
    match xs.find? (fun x => x.key == p.key && p.start ≤ x.tick && x.tick ≤ min now p.stop) with
    | none => (if now < p.stop then .pending else .missed,none) :: assign now xs ps
    | some x => (p.score x.tick,some x.id) :: assign now (Press.remaining xs [x.id]) ps

-- Check adjacent dates once. Unordered prompts still claim presses in chart order.
private def ordered {A : Type} (tick : A → Nat) (low : Nat) : List A → Bool
  | [] => true
  | x :: xs => low ≤ tick x && ordered tick (tick x) xs

private theorem ordered_spec {A : Type} (tick : A → Nat) (low : Nat) (xs : List A)
    (h : ordered tick low xs) :
    (∀ x ∈ xs, low ≤ tick x) ∧ xs.Pairwise (fun a b => tick a ≤ tick b) := by
  induction xs generalizing low with
  | nil => simp
  | cons x xs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := ih _ h.2
    refine ⟨?_,List.pairwise_cons.mpr tail⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact h.1
    exact Nat.le_trans h.1 (tail.1 y m)

private theorem stale (now : Nat) (x : Press K) (xs : List (Press K)) (ps : List (Prompt K))
    (early : ∀ p ∈ ps, x.tick < p.start) : assign now (x::xs) ps = assign now xs ps := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    have lt := early p (by simp)
    have tail := fun q (m : q ∈ ps) => early q (List.mem_cons_of_mem _ m)
    rw [assign,assign,List.find?_cons]
    simp only [decide_eq_false (Nat.not_le_of_lt lt),Bool.and_false,Bool.false_and]
    split <;> rename_i heq <;> simp only [heq]
    · rw [ih xs tail]
    · unfold Press.remaining
      rw [List.filter_cons]
      split
      · rw [ih _ tail]
      · rfl

private def free (used : Std.HashSet Nat) (xs : List (Press K)) :=
  xs.filter fun x => !used.contains x.id

-- Drop only a prefix. Earlier prompts may have skipped an eligible press on another key.
private def trim (used : Std.HashSet Nat) (low : Nat) (xs : List (Press K)) :=
  xs.dropWhile fun x => used.contains x.id || x.tick < low

private theorem trim_eq (now low : Nat) (used : Std.HashSet Nat) (xs : List (Press K))
    (ps : List (Prompt K)) (bound : ∀ p ∈ ps, low ≤ p.start) :
    assign now (free used xs) ps = assign now (free used (trim used low xs)) ps := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold trim
    rw [List.dropWhile_cons]
    split
    · rename_i skip
      unfold trim at ih
      rw [← ih]
      unfold free
      rw [List.filter_cons]
      split
      · apply stale
        intro p mem
        have := bound p mem
        simp_all only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        grind
      · rfl
    · rfl

omit [DecidableEq K] in
private theorem free_insert (xs : List (Press K)) (used : Std.HashSet Nat) (id : Nat) :
    Press.remaining (free used xs) [id] = free (used.insert id) xs := by
  simp only [Press.remaining, free, List.filter_filter, Std.HashSet.contains_insert,
    List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_or]
  simp only [BEq.comm]

private def seek (sorted : Bool) (limit : Nat) (accept : Press K → Bool) :
    List (Press K) → Option (Press K)
  | [] => none
  | x::xs =>
    if sorted && limit < x.tick then none
    else if accept x then some x else seek sorted limit accept xs

omit [DecidableEq K] in
private theorem seek_eq (sorted : Bool) (limit : Nat) (accept : Press K → Bool)
    (xs : List (Press K)) (ord : sorted → xs.Pairwise (fun a b => a.tick ≤ b.tick))
    (bound : ∀ x, accept x → x.tick ≤ limit) :
    seek sorted limit accept xs = xs.find? accept := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [seek]
    split
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨yes,late⟩ := h
      have := (List.pairwise_cons.mp (ord yes)).1
      symm
      rw [List.find?_eq_none]
      intro y mem ok
      have le : x.tick ≤ y.tick := by
        rcases List.mem_cons.mp mem with rfl | m
        · exact Nat.le_refl _
        exact this _ m
      exact Nat.not_lt_of_ge (Nat.le_trans le (bound y ok)) late
    · rw [List.find?_cons, ih (fun h => (List.pairwise_cons.mp (ord h)).2)]
      cases accept x <;> rfl

-- The set tracks ownership without rebuilding the remaining list after every match.
private def scan (now : Nat) (chronological sorted : Bool) (used : Std.HashSet Nat)
    (xs : List (Press K)) : List (Prompt K) → List (Judgment × Option Nat)
  | [] => []
  | p :: ps =>
    let ys := trim used (if chronological then p.start else 0) xs
    match seek sorted (min now p.stop) (fun x => !used.contains x.id &&
        (x.key == p.key && p.start ≤ x.tick && x.tick ≤ min now p.stop)) ys with
    | none => (if now < p.stop then .pending else .missed,none) :: scan now chronological sorted used ys ps
    | some x => (p.score x.tick,some x.id) :: scan now chronological sorted (used.insert x.id) ys ps

private theorem scan_eq (now : Nat) (chronological sorted : Bool) (used : Std.HashSet Nat)
    (xs : List (Press K)) (ps : List (Prompt K))
    (dates : sorted → xs.Pairwise (fun a b => a.tick ≤ b.tick))
    (ord : chronological → ps.Pairwise (fun a b => a.start ≤ b.start)) :
    assign now (free used xs) ps = scan now chronological sorted used xs ps := by
  induction ps generalizing xs used with
  | nil => rfl
  | cons p ps ih =>
    have bound : ∀ q ∈ p::ps, (if chronological then p.start else 0) ≤ q.start := by
      intro q mem
      split
      · rename_i h
        rcases List.mem_cons.mp mem with rfl | m
        · exact Nat.le_refl _
        exact (List.pairwise_cons.mp (ord h)).1 q m
      · exact Nat.zero_le _
    have tail := fun h => (List.pairwise_cons.mp (ord h)).2
    rw [trim_eq _ _ _ _ _ bound,assign,scan]
    have lookup (ys : List (Press K)) (f : Press K → Bool) :
        (free used ys).find? f = ys.find? (fun x => !used.contains x.id && f x) := by
      have coe (b : Bool) : decide (b = true) = b := by cases b <;> rfl
      simp only [free,List.find?_filter,Bool.decide_and,coe]
    have kept (low : Nat) (h : sorted) :
        (trim used low xs).Pairwise (fun a b => a.tick ≤ b.tick) :=
      (dates h).sublist (List.dropWhile_sublist _)
    simp only [lookup]
    rw [seek_eq _ _ _ _ (kept _) (by simp)]
    split
    · rw [ih _ _ (kept _) tail]
    · rw [free_insert,ih _ _ (kept _) tail]

private def assignFast (now : Nat) (xs : List (Press K)) (ps : List (Prompt K)) :=
  scan now (ordered Prompt.start 0 ps) (ordered Press.tick 0 xs) ∅ xs ps

@[csimp] private theorem assign_eq : @assign = @assignFast := by
  funext K inst now xs ps
  have empty : free ∅ xs = xs := List.filter_eq_self.mpr (by simp)
  simpa only [empty,assignFast] using
    scan_eq now (ordered Prompt.start 0 ps) (ordered Press.tick 0 xs) ∅ xs ps
      (fun h => (ordered_spec _ _ _ h).2) (fun h => (ordered_spec _ _ _ h).2)

private theorem owned (now : Nat) (xs : List (Press K)) (ps : List (Prompt K)) :
    let ids := (assign now xs ps).filterMap Prod.snd
    ids.Nodup ∧ ∀ i ∈ ids, ∃ x ∈ xs, x.id = i := by
  induction ps generalizing xs with
  | nil => simp [assign]
  | cons p ps ih =>
    simp only [assign]
    split
    · simpa using ih xs
    · rename_i x hx
      obtain ⟨nd,sub⟩ := ih (Press.remaining xs [x.id])
      simp only [List.filterMap_cons,List.nodup_cons,List.mem_cons]
      refine ⟨⟨?_,nd⟩,?_⟩
      · intro h
        obtain ⟨y,hy,eq⟩ := sub _ h
        exact Press.unused xs [x.id] y hy (by simp [eq])
      · intro i hi
        rcases hi with rfl | hi
        · exact ⟨x,List.mem_of_find?_eq_some hx,rfl⟩
        · obtain ⟨y,hy,eq⟩ := sub _ hi
          exact ⟨y,(List.mem_filter.mp hy).1,eq⟩

/-- Assign already observed presses in the supplied order. IDs identify consumed presses. -/
def judgePresses (ps : List (Prompt K)) (xs : List (Press K)) (now : Nat) : Judgments K :=
  let results := assign now xs ps
  ⟨results,Press.remaining xs (results.filterMap Prod.snd),(owned now xs ps).1⟩

theorem judgePresses_hit (p : Prompt K) (ps : List (Prompt K)) (xs : List (Press K))
    (now : Nat) (x : Press K)
    (found : xs.find? (fun y => y.key == p.key && p.start ≤ y.tick &&
      y.tick ≤ min now p.stop) = some x)
    (onTime : p.target.contains x.tick) :
    let tail := judgePresses ps (Press.remaining xs [x.id]) now
    (judgePresses (p :: ps) xs now).results = (.hit,some x.id) :: tail.results ∧
      (judgePresses (p :: ps) xs now).unused = tail.unused := by
  have hit : score p x.tick = .hit := by
    simp [score,Nat.not_lt_of_le onTime.1,onTime.2]
  simp only [judgePresses,assign,found,hit,List.filterMap_cons]
  simp [Press.remaining,List.filter_filter]
  congr 1
  funext y
  by_cases h : y.id = x.id <;> simp [h]

/-- Earlier prompts have priority. Only presses observed by now enter the result. -/
def judge (ps : List (Prompt K)) (events : Timeline Nat (KeyChange K)) (now : Nat)
    (held : List K := []) : Judgments K :=
  let xs := (Press.edges events held).filter (·.tick ≤ now)
  judgePresses ps xs now

theorem judge_length (ps : List (Prompt K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) :
    (judge ps events now held).results.length = ps.length := by
  suffices ∀ xs : List (Press K), (assign now xs ps).length = ps.length from this _
  induction ps with
  | nil => intro xs; rfl
  | cons p ps ih =>
    intro xs
    rw [assign]
    split <;> simp [ih]

end Prompt
end Gamelib

namespace Gamelib.KeyChange

/-- True when the key stays up throughout a closed interval. Include prior held state. -/
def quiet {K : Type} [DecidableEq K] (key : K) (span : Interval Nat)
    (events : Timeline Nat (KeyChange K)) (held : Bool := false) : Bool :=
  let relevant := (events.filter fun e => e.event.key == key && e.atTime ≤ span.last).mergeSort
    (fun a b => a.atTime ≤ b.atTime)
  let before := relevant.takeWhile (·.atTime < span.first)
  let down := (before.getLast?.map (·.event.down)).getD held
  !down && !(during span (fun e => e.down) relevant)

private def cut {E : Type} (xs : Array (Timed Nat E)) (t : Nat) :=
  Threshold.least (fun i => xs[i]?.all (t ≤ ·.atTime)) xs.size

private theorem cut_eq {E : Type} (xs : Timeline Nat E) (t : Nat)
    (ord : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    cut xs.toArray t = xs.findIdx (fun x => !(x.atTime < t)) := by
  let test := fun (i : Nat) => xs[i]?.all (t ≤ ·.atTime)
  have mono : ∀ {i j}, test i → i ≤ j → test j := by
    intro i j yes le
    by_cases inside : j < xs.length
    · by_cases eq : i = j
      · exact eq ▸ yes
      have earlier := List.pairwise_iff_getElem.mp ord i j (by omega) inside (by omega)
      simp [test,List.getElem?_eq_getElem inside,
        List.getElem?_eq_getElem (show i < xs.length by omega)] at yes ⊢
      exact Nat.le_trans yes earlier
    · simp [test,List.getElem?_eq_none (Nat.le_of_not_lt inside)]
  obtain ⟨hit,least⟩ := Threshold.least_spec test (fun i => test i) (fun _ => Iff.rfl)
    mono xs.length (by simp [test])
  simp only [cut,List.size_toArray,List.getElem?_toArray]
  change Threshold.least test xs.length = _
  generalize Threshold.least test xs.length = i at *
  symm
  by_cases h : i < xs.length
  · rw [List.findIdx_eq h]
    refine ⟨by simpa [test,List.getElem?_eq_getElem h] using hit,?_⟩
    intro j lt
    have no : ¬test j := fun yes => Nat.not_le_of_lt lt (least j yes)
    simpa [test,List.getElem?_eq_getElem (show j < xs.length by omega)] using no
  · have le := least xs.length (by simp [test])
    have eq : i = xs.length := by omega
    rw [eq,List.findIdx_eq_length]
    intro x mem
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
    have no : ¬test j := fun yes => by have := least j yes; omega
    simpa [test,List.getElem?_eq_getElem hj] using no

variable {K : Type}
private abbrev Changes (K : Type) := Timeline Nat (KeyChange K)

private def previous (xs : Array (Timed Nat (KeyChange K))) (t : Nat) :=
  let i := cut xs t
  if i = 0 then none else xs[i-1]?

private theorem previous_eq (xs : Changes K) (t : Nat)
    (ord : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    previous xs.toArray t = (xs.takeWhile (·.atTime < t)).getLast? := by
  rw [List.takeWhile_eq_take_findIdx_not,List.getLast?_eq_getElem?,List.getElem?_take,
    List.length_take,Nat.min_eq_left List.findIdx_le_length]
  simp only [previous,cut_eq xs t ord,List.getElem?_toArray]
  split <;> split <;> first | rfl | omega

private theorem prior_filter (xs : Changes K) (s : Interval Nat)
    (ord : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    (xs.filter (·.atTime ≤ s.last)).takeWhile (·.atTime < s.first) =
      xs.takeWhile (·.atTime < s.first) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases h : x.atTime ≤ s.last
    · simp [h,List.takeWhile_cons,ih tail]
    · have empty : xs.filter (·.atTime ≤ s.last) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y m
        have := first y m
        simp; omega
      have := s.ordered
      simp [h,empty,show ¬x.atTime < s.first by omega]

private theorem down_eq (xs : Changes K) (s : Interval Nat)
    (ord : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    ((xs.filter (·.event.down)).find? (fun x => !(x.atTime < s.first))).any
      (·.atTime ≤ s.last) =
      during s (·.down) (xs.filter (·.atTime ≤ s.last)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases h : x.atTime ≤ s.last
    · have step := ih tail
      unfold during at *
      cases d : x.event.down <;> by_cases e : x.atTime < s.first <;>
        simp [d,h,e,Interval.contains,Nat.le_of_not_lt,Nat.not_le_of_lt] at step ⊢ <;> exact step
    · have empty : xs.filter (·.atTime ≤ s.last) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y m
        have := first y m
        simp; omega
      have step := ih tail
      rw [empty] at step
      have := s.ordered
      cases d : x.event.down <;>
        simp [h,d,empty,show ¬x.atTime < s.first by omega,during] at step ⊢ <;> exact step

/-- Changes and down events for one key, in stable timestamp order. -/
structure Index (K : Type) where
  private mk ::
  private all : Array (Timed Nat (KeyChange K))
  private downs : Array (Timed Nat (KeyChange K))

def index [DecidableEq K] (key : K) (events : Timeline Nat (KeyChange K)) : Index K :=
  let xs := (events.filter (·.event.key == key)).mergeSort Timed.noLater
  ⟨xs.toArray,(xs.filter (·.event.down)).toArray⟩

def Index.quiet (idx : Index K) (span : Interval Nat) (held : Bool := false) : Bool :=
  let down := ((previous idx.all span.first).map (·.event.down)).getD held
  !down && !(idx.downs[cut idx.downs span.first]?).any (·.atTime ≤ span.last)

theorem index_quiet [DecidableEq K] (key : K) (events : Timeline Nat (KeyChange K)) (s : Interval Nat)
    (held : Bool) : (index key events).quiet s held = quiet key s events held := by
  let xs := events.filter (·.event.key == key)
  have ord := Timed.sort_ordered xs
  have sorted := List.Pairwise.filter (fun e => e.event.down) ord
  have eq : (xs.mergeSort Timed.noLater).filter (·.atTime ≤ s.last) =
      (events.filter fun e => e.event.key == key && e.atTime ≤ s.last).mergeSort
        (fun a b => a.atTime ≤ b.atTime) := by
    rw [Timed.filter_sort,show xs = events.filter (·.event.key == key) from rfl,List.filter_filter]
    simp only [Bool.and_comm]
    rfl
  simp only [Index.quiet,index,quiet,← eq]
  rw [previous_eq _ _ ord, prior_filter _ _ ord, cut_eq _ _ sorted,
    List.getElem?_toArray, ← List.find?_eq_getElem?_findIdx, down_eq _ _ ord]

end Gamelib.KeyChange

namespace Gamelib

/-- Press prompts share exclusive ownership. Rests observe the original key state. -/
inductive InputCue (K : Type) where
  | press (prompt : Prompt K)
  | rest (key : K) (span : Interval Nat)

namespace InputCue
variable {K : Type} [DecidableEq K]

private def restWith (read : Interval Nat → Bool → Bool) (span : Interval Nat)
    (now : Nat) (held : Bool) : Judgment :=
  if h : span.first ≤ now then
    let seen : Interval Nat := ⟨span.first,min now span.last,Nat.le_min.mpr ⟨h,span.ordered⟩⟩
    if !read seen held then .missed
    else if now < span.last then .pending else .hit
  else .pending

/-- Fail on the first observed violation. Award a rest only at its final tick. -/
def judgeRest (key : K) (span : Interval Nat) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : Bool := false) : Judgment :=
  restWith (fun s h => KeyChange.quiet key s events h) span now held

theorem rest_hit_iff (key : K) (span : Interval Nat) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : Bool) :
    judgeRest key span events now held = .hit ↔
      span.last ≤ now ∧ KeyChange.quiet key span events held := by
  have := span.ordered
  by_cases done : span.last ≤ now
  · simp [judgeRest, restWith, done, show span.first ≤ now by omega, Nat.min_eq_right done,
      Nat.not_lt_of_le done]
  · simp [judgeRest, restWith, done, Nat.lt_of_not_ge done]
    grind

def prompts (cs : List (InputCue K)) : List (Prompt K) :=
  cs.filterMap fun
    | .press p => some p
    | .rest .. => none

private def merge (restResult : K → Interval Nat → Judgment) :
    List (InputCue K) → List (Judgment × Option Nat) → List (Judgment × Option Nat)
  | [], _ => []
  | .rest k s :: cs, rs => (restResult k s, none) :: merge restResult cs rs
  | .press _ :: cs, r :: rs => r :: merge restResult cs rs
  | .press _ :: _, [] => []

omit [DecidableEq K] in
private theorem merge_spec (f : K → Interval Nat → Judgment) (cs : List (InputCue K))
    (rs : List (Judgment × Option Nat)) (len : rs.length = (prompts cs).length) :
    (merge f cs rs).length = cs.length ∧
      (merge f cs rs).filterMap Prod.snd = rs.filterMap Prod.snd := by
  induction cs generalizing rs with
  | nil => simp [prompts] at len; simp [merge,len]
  | cons c cs ih =>
    cases c with
    | rest k s =>
      have h := ih rs (by simpa [prompts] using len)
      simp [merge,h]
    | press p =>
      cases rs with
      | nil => simp [prompts] at len
      | cons r rs =>
        have h := ih rs (by simpa [prompts] using len)
        simp [merge,h,List.filterMap_cons]

private def repeatedKeys (cs : List (InputCue K)) (now : Nat) : List K := Id.run do
  let mut seen := []
  let mut repeated := []
  for c in cs do
    if let .rest k s := c then
      if s.first ≤ now && !repeated.contains k then
        if seen.contains k then repeated := k :: repeated
        else seen := k :: seen
  return repeated

private def readCached (events : Timeline Nat (KeyChange K)) (k : K)
    (s : Interval Nat) (held : Bool) : List (K × KeyChange.Index K) → Bool
  | [] => KeyChange.quiet k s events held
  | (key,idx)::tail => if key = k then idx.quiet s held else readCached events k s held tail

private def restResult (events : Timeline Nat (KeyChange K)) (now : Nat) (held : List K)
    (cache : List (K × KeyChange.Index K)) (k : K) (s : Interval Nat) :=
  restWith (fun span h => readCached events k span h cache) s now (held.contains k)

private def combine (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) (rs : List (Judgment × Option Nat)) :=
  merge (restResult events now held []) cs rs

private def combineCached (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) (rs : List (Judgment × Option Nat)) :=
  let cache := (repeatedKeys cs now).map fun k => (k,KeyChange.index k events)
  merge (restResult events now held cache) cs rs

@[csimp] private theorem combine_eq : @combine = @combineCached := by
  funext K inst cs events now held rs
  have same (k : K) (s : Interval Nat) (h : Bool) (keys : List K) :
      readCached events k s h (keys.map fun x => (x,KeyChange.index x events)) =
        KeyChange.quiet k s events h := by
    induction keys with
    | nil => rfl
    | cons x keys ih =>
      rw [List.map_cons,readCached]
      split
      · subst x
        exact KeyChange.index_quiet ..
      · exact ih
  unfold combine combineCached
  apply congrArg (fun f => merge f cs rs)
  funext key span
  simp only [restResult,same,readCached]

/-- Judge in chart order. A press that violates a rest can still own a press prompt. -/
def judge (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K)) (now : Nat)
    (held : List K := []) : Judgments K :=
  let ps := Prompt.judge (prompts cs) events now held
  { results := combine cs events now held ps.results
    unused := ps.unused
    unique := by
      unfold combine
      rw [(merge_spec (restResult events now held []) cs ps.results (Prompt.judge_length ..)).2]
      exact ps.unique }

theorem judge_length (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) :
    (judge cs events now held).results.length = cs.length :=
  (merge_spec (fun k s => judgeRest k s events now (held.contains k)) cs _
    (Prompt.judge_length (prompts cs) events now held)).1

/-- A replay hits every row if its press assignment and all its rests succeed. -/
theorem judge_hits (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K)
    (presses : ∀ r ∈ (Prompt.judge (prompts cs) events now held).results, r.1 = .hit)
    (rests : ∀ k s, rest k s ∈ cs → judgeRest k s events now (held.contains k) = .hit) :
    ∀ r ∈ (judge cs events now held).results, r.1 = .hit := by
  let f := fun k s => judgeRest k s events now (held.contains k)
  suffices ∀ rs : List (Judgment × Option Nat), (∀ r ∈ rs, r.1 = .hit) →
      ∀ r ∈ merge f cs rs, r.1 = .hit from this _ presses
  clear presses
  induction cs with
  | nil => simp [merge]
  | cons c cs ih =>
    specialize ih (fun k s m => rests k s (List.mem_cons_of_mem _ m))
    intro rs all
    cases c with
    | rest k s =>
      exact List.forall_mem_cons.mpr ⟨rests k s (by simp),ih rs all⟩
    | press p =>
      cases rs with
      | nil => simp [merge]
      | cons r rs =>
        obtain ⟨hit,tail⟩ := List.forall_mem_cons.mp all
        exact List.forall_mem_cons.mpr ⟨hit,ih rs tail⟩

theorem press_ids (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) :
    (judge cs events now held).results.filterMap Prod.snd =
      (Prompt.judge (prompts cs) events now held).results.filterMap Prod.snd :=
  (merge_spec (fun k s => judgeRest k s events now (held.contains k)) cs _
    (Prompt.judge_length (prompts cs) events now held)).2

end InputCue
end Gamelib
