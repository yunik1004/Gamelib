import Gamelib.Core.Foundation.Types
import Gamelib.Time.Order
import Std.Data.HashSet
import Gamelib.Interaction.Input

namespace Gamelib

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

/-- At each fresh press, inspect the keys held just before it. Scan by time and
then source position, skipping releases and repeated key-downs in the output. -/
@[inline] def edgesWith {X : Type} (make : Press K → List K → X)
    (events : Timeline Nat (KeyChange K)) (held : List K := []) : List X :=
  Id.run do
    let mut down := held.eraseDups
    let mut out := #[]
    for (e,i) in TimeOrder.sort (fun a => a.1.atTime) events.zipIdx do
      let k := e.event.key
      if e.event.down then
        unless down.contains k do
          out := out.push (make ⟨i,k,e.atTime⟩ down)
          down := k::down
      else down := down.erase k
    return out.toList

/-- IDs refer to original input positions. Equal timestamps retain source order. -/
def edges (events : Timeline Nat (KeyChange K)) (held : List K := []) : List (Press K) :=
  edgesWith (fun p _ => p) events held

/-- Projecting after the scan agrees with projecting each press as it arrives. -/
theorem map_edgesWith {X Y : Type} (f : X → Y) (make : Press K → List K → X)
    (events : Timeline Nat (KeyChange K)) (held : List K := []) :
    (edgesWith make events held).map f = edgesWith (fun p down => f (make p down)) events held := by
  unfold edgesWith
  generalize TimeOrder.sort (fun a => a.1.atTime) events.zipIdx = rows
  have agree : (#[] : Array X).toList.map f = (#[] : Array Y).toList := rfl
  generalize (#[] : Array X) = xs at agree ⊢
  generalize (#[] : Array Y) = ys at agree ⊢
  generalize held.eraseDups = down
  induction rows generalizing down xs ys with
  | nil => simpa using agree
  | cons row rows ih =>
    obtain ⟨e,i⟩ := row
    by_cases h : e.event.down
    · by_cases mem : e.event.key ∈ down
      · simpa [List.forIn_cons,h,mem] using ih xs ys agree down
      let x := make ⟨i,e.event.key,e.atTime⟩ down
      simpa [List.forIn_cons,h,mem,x] using
        ih (xs.push x) (ys.push (f x)) (by simp [agree]) (e.event.key :: down)
    simpa [List.forIn_cons,h] using ih xs ys agree (down.erase e.event.key)

/-- Fresh presses preserve chronological order and source positions at ties. -/
theorem edges_sublist (events : Timeline Nat (KeyChange K)) (held : List K := []) :
    (edges events held).Sublist
      ((TimeOrder.sort (fun a => a.1.atTime) events.zipIdx).map
        fun (e,i) => Press.mk i e.event.key e.atTime) := by
  let toPress := fun row : Timed Nat (KeyChange K) × Nat =>
    Press.mk row.2 row.1.event.key row.1.atTime
  unfold edges edgesWith
  generalize TimeOrder.sort (fun a => a.1.atTime) events.zipIdx = rows
  apply List.Sublist.trans _ (List.Sublist.refl
    ((#[] : Array (Press K)).toList ++ rows.map toPress))
  generalize (#[] : Array (Press K)) = arr
  generalize held.eraseDups = d
  induction rows generalizing arr d with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨e,i⟩ := row
    rw [List.map_cons]
    have skip (keys : List K) := (ih arr keys).trans
      ((List.Sublist.refl (rows.map toPress)).cons (toPress (e,i)) |>.append_left arr.toList)
    by_cases h : e.event.down
    · by_cases mem : e.event.key ∈ d
      · simpa [List.forIn_cons,h,mem] using skip d
      simpa [List.forIn_cons,h,mem,toPress] using
        ih (arr.push ⟨i,e.event.key,e.atTime⟩) (e.event.key :: d)
    simpa [List.forIn_cons,h] using skip (d.erase e.event.key)

/-- Fresh presses retain distinct input positions, even for unsorted recordings. -/
theorem edges_unique (events : Timeline Nat (KeyChange K)) (held : List K := []) :
    ((edges events held).map Press.id).Nodup := by
  apply List.Nodup.sublist ((edges_sublist events held).map Press.id)
  rw [List.map_map]
  apply ((TimeOrder.sort_perm (fun a => a.1.atTime) events.zipIdx).symm.map Prod.snd).nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

theorem edges_ordered (events : Timeline Nat (KeyChange K)) (held : List K := []) :
    (edges events held).Pairwise fun a b => a.tick ≤ b.tick := by
  apply List.Pairwise.sublist (edges_sublist events held)
  rw [List.pairwise_map]
  exact TimeOrder.sort_ordered (fun a => a.1.atTime) events.zipIdx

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
    (xs : List (Press K)) (acc : List (Judgment × Option Nat)) :
    List (Prompt K) → List (Judgment × Option Nat)
  | [] => acc.reverse
  | p :: ps =>
    let ys := trim used (if chronological then p.start else 0) xs
    match seek sorted (min now p.stop) (fun x => !used.contains x.id &&
        (x.key == p.key && p.start ≤ x.tick && x.tick ≤ min now p.stop)) ys with
    | none => scan now chronological sorted used ys
        ((if now < p.stop then .pending else .missed,none) :: acc) ps
    | some x => scan now chronological sorted (used.insert x.id) ys
        ((p.score x.tick,some x.id) :: acc) ps

private theorem scan_eq (now : Nat) (chronological sorted : Bool) (used : Std.HashSet Nat)
    (xs : List (Press K)) (ps : List (Prompt K))
    (dates : sorted → xs.Pairwise (fun a b => a.tick ≤ b.tick))
    (ord : chronological → ps.Pairwise (fun a b => a.start ≤ b.start)) :
    ∀ acc, acc.reverse ++ assign now (free used xs) ps = scan now chronological sorted used xs acc ps := by
  induction ps generalizing xs used with
  | nil => simp [assign,scan]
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
    intro acc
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
    · rw [← ih _ _ (kept _) tail]
      simp
    · rw [free_insert,← ih _ _ (kept _) tail]
      simp

private def assignFast (now : Nat) (xs : List (Press K)) (ps : List (Prompt K)) :=
  scan now (TimeOrder.check Prompt.start ps) (TimeOrder.check Press.tick xs) ∅ xs [] ps

@[csimp] private theorem assign_eq : @assign = @assignFast := by
  funext K inst now xs ps
  have empty : free ∅ xs = xs := List.filter_eq_self.mpr (by simp)
  simpa only [empty,assignFast,List.reverse_nil,List.nil_append] using
    scan_eq now (TimeOrder.check Prompt.start ps) (TimeOrder.check Press.tick xs) ∅ xs ps
      (TimeOrder.check_iff Press.tick xs).mp (TimeOrder.check_iff Prompt.start ps).mp []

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

theorem judgePresses_length (ps : List (Prompt K)) (xs : List (Press K)) (now : Nat) :
    (judgePresses ps xs now).results.length = ps.length := by
  suffices ∀ xs : List (Press K), (assign now xs ps).length = ps.length from this _
  induction ps with
  | nil => intro xs; rfl
  | cons p ps ih =>
    intro xs
    rw [assign]
    split <;> simp [ih]

theorem judge_length (ps : List (Prompt K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) :
    (judge ps events now held).results.length = ps.length :=
  judgePresses_length ps _ now

end Prompt
end Gamelib
