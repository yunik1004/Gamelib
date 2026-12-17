/-! Draw repeatedly by position while preserving the order of the remaining cards. -/

namespace Gamelib.Deck

variable {A : Type}

private inductive Tree (A : Type) where
  | empty
  | leaf (value : A)
  | node (count : Nat) (last : A) (left right : Tree A)

namespace Tree

private def size : Tree A → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node n _ _ _ => n

private def cards : Tree A → List A
  | .empty => []
  | .leaf x => [x]
  | .node _ _ l r => l.cards ++ r.cards

private def last? : Tree A → Option A
  | .empty => none
  | .leaf x => some x
  | .node _ x _ _ => some x

private def valid : Tree A → Prop
  | .node n x l r => n = l.size + r.size ∧ l.valid ∧ r.valid ∧ r.cards.getLast? = some x
  | _ => True

private theorem length_eq {t : Tree A} (ok : t.valid) : t.cards.length = t.size := by
  induction t with
  | empty | leaf => rfl
  | node n x l r ih jh =>
    obtain ⟨eq,hl,hr,_⟩ := ok
    simp [cards,size,ih hl,jh hr,eq]

private theorem last_eq {t : Tree A} (ok : t.valid) : t.last? = t.cards.getLast? := by
  cases t with
  | empty | leaf => rfl
  | node n x l r => simp [last?,cards,List.getLast?_append,ok.2.2.2]

private def join (l r : Tree A) : Tree A :=
  if l.size = 0 then r else
    match r.last? with
    | none => l
    | some x => .node (l.size + r.size) x l r

private theorem join_spec {l r : Tree A} (hl : l.valid) (hr : r.valid) :
    (join l r).valid ∧ (join l r).cards = l.cards ++ r.cards := by
  unfold join
  split
  · rename_i h
    simp [hr,List.length_eq_zero_iff.mp ((length_eq hl).trans h)]
  rw [last_eq hr]
  cases h : r.cards.getLast? with
  | none => simp [hl,List.getLast?_eq_none_iff.mp h]
  | some x => exact ⟨⟨rfl,hl,hr,h⟩,rfl⟩

-- Each leaf consumes the next input cell. Internal nodes never split a list.
private def build (n : Nat) (xs : List A) : Tree A × List A :=
  match n with
  | 0 => (.empty,xs)
  | 1 => match xs with
    | [] => (.empty,[])
    | x :: rest => (.leaf x,rest)
  | k+2 =>
    let mid := (k+2)/2
    let (l,ys) := build mid xs
    let (r,zs) := build (k+2-mid) ys
    (join l r,zs)
termination_by n
decreasing_by all_goals omega

private theorem build_spec (n : Nat) (xs : List A) :
    (build n xs).1.valid ∧ (build n xs).1.cards = xs.take n ∧ (build n xs).2 = xs.drop n := by
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    match n with
    | 0 => simp [build,valid,cards]
    | 1 => cases xs <;> simp [build,valid,cards]
    | k+2 =>
      let mid := (k+2)/2
      obtain ⟨hl,left,ys⟩ := ih mid (by unfold mid; omega) xs
      obtain ⟨hr,right,zs⟩ := ih (k+2-mid) (by unfold mid; omega) (build mid xs).2
      have total : mid + (k+2-mid) = k+2 := by unfold mid; omega
      rw [build]
      exact ⟨(join_spec hl hr).1, by
        dsimp only
        rw [(join_spec hl hr).2,left,right,ys,← List.take_add,total],by
        dsimp only
        rw [zs,ys,List.drop_drop,total]⟩

private def pop : Tree A → Nat → Option A × Tree A
  | .empty,_ => (none,.empty)
  | .leaf x,0 => (some x,.empty)
  | .leaf x,_+1 => (none,.leaf x)
  | .node _ _ l r,i =>
    if i < l.size then
      let (v,next) := l.pop i
      (v,join next r)
    else
      let (v,next) := r.pop (i-l.size)
      (v,join l next)

private theorem pop_spec {t : Tree A} (ok : t.valid) (i : Nat) :
    (t.pop i).2.valid ∧ (t.pop i).1 = t.cards[i]? ∧ (t.pop i).2.cards = t.cards.eraseIdx i := by
  induction t generalizing i with
  | empty => simp [pop,valid,cards]
  | leaf x => cases i <;> simp [pop,valid,cards]
  | node n x l r ih jh =>
    obtain ⟨_,hl,hr,_⟩ := ok
    rw [pop,cards]
    split
    · rename_i lt
      have h : i < l.cards.length := by rwa [length_eq hl]
      obtain ⟨next,val,rest⟩ := ih hl i
      exact ⟨(join_spec next hr).1,val.trans (List.getElem?_append_left h).symm,
        (join_spec next hr).2.trans (by rw [rest,List.eraseIdx_append_of_lt_length h])⟩
    · rename_i ge
      have h : l.cards.length ≤ i := by rw [length_eq hl]; omega
      obtain ⟨next,val,rest⟩ := jh hr (i-l.size)
      exact ⟨(join_spec hl next).1,val.trans (by rw [List.getElem?_append_right h,length_eq hl]),
        (join_spec hl next).2.trans (by rw [rest,List.eraseIdx_append_of_length_le h,length_eq hl])⟩

private def emit (t : Tree A) (tail : List A) : List A :=
  match t with
  | .empty => tail
  | .leaf x => x :: tail
  | .node _ _ l r => l.emit (r.emit tail)

private theorem emit_eq (t : Tree A) (tail : List A) : t.emit tail = t.cards ++ tail := by
  induction t generalizing tail <;> simp_all [emit,cards]

private def boundary (p : A → Bool) : Tree A → Nat
  | .empty => 0
  | .leaf x => if p x then 0 else 1
  | .node _ _ l r =>
    if l.last?.any p then l.boundary p else r.boundary p + l.size

private theorem last_hit (xs : List A) (p : A → Bool)
    (sorted : xs.Pairwise (fun x y => p x → p y)) :
    xs.getLast?.any p ↔ xs.findIdx p < xs.length := by
  cases h : xs.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp h]
  | some x =>
    constructor
    · intro hit
      exact List.findIdx_lt_length_of_exists ⟨x,List.mem_of_getLast? h,hit⟩
    · intro lt
      obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp h
      by_cases hit : p x
      · exact hit
      have all : (ys ++ [x]).findIdx p = (ys ++ [x]).length := by
        apply List.findIdx_eq_length.mpr
        intro y hy
        apply Bool.eq_false_iff.mpr
        intro yes
        rcases List.mem_append.mp hy with before | last
        · exact hit ((List.pairwise_append.mp sorted).2.2 y before x (by simp) yes)
        · exact hit (by simpa [List.mem_singleton.mp last] using yes)
      omega

private theorem boundary_eq {t : Tree A} (ok : t.valid) (p : A → Bool)
    (sorted : t.cards.Pairwise (fun x y => p x → p y)) :
    t.boundary p = t.cards.findIdx p := by
  induction t with
  | empty => rfl
  | leaf x => cases h : p x <;> simp [boundary,cards,List.findIdx_cons,h]
  | node n x l r ih jh =>
    obtain ⟨_,hl,hr,_⟩ := ok
    obtain ⟨sl,sr,_⟩ := List.pairwise_append.mp sorted
    rw [boundary,last_eq hl,cards,List.findIdx_append,ih hl sl,jh hr sr,
      ← length_eq hl]
    simp only [last_hit l.cards p sl]

end Tree

/-- A persistent deck indexed by remaining position. Construct it with prepare. -/
structure Index (A : Type) where
  private mk ::
  private root : Tree A
  private valid : root.valid

/-- Build a balanced index in one pass after measuring the input length. -/
def prepare (xs : List A) : Index A :=
  ⟨(Tree.build xs.length xs).1,(Tree.build_spec xs.length xs).1⟩

/-- Number of remaining cards, available without traversing the deck. -/
def Index.size (deck : Index A) := deck.root.size

/-- Materialize all remaining cards in their original relative order. -/
def Index.toList (deck : Index A) := deck.root.emit []

private theorem asCards (deck : Index A) : deck.toList = deck.root.cards := by
  simp [Index.toList,Tree.emit_eq]

@[simp] theorem toList_prepare (xs : List A) : (prepare xs).toList = xs := by
  rw [asCards]
  exact (Tree.build_spec xs.length xs).2.1.trans (by simp)

@[simp] theorem Index.length_toList (deck : Index A) : deck.toList.length = deck.size := by
  rw [asCards]
  exact Tree.length_eq deck.valid

@[simp] theorem size_prepare (xs : List A) : (prepare xs).size = xs.length := by
  rw [← Index.length_toList,toList_prepare]

/-- Remove the card at a zero-based ticket. Return none for an out-of-range
ticket. Both the original deck and the returned deck remain usable. -/
def Index.draw? (deck : Index A) (ticket : Nat) : Option (A × Index A) :=
  let step := deck.root.pop ticket
  step.1.map fun x => (x,⟨step.2,(Tree.pop_spec deck.valid ticket).1⟩)

/-- A draw agrees with list lookup and erasure, including invalid tickets. -/
theorem Index.draw?_spec (deck : Index A) (ticket : Nat) :
    (deck.draw? ticket).map (fun (x,next) => (x,next.toList)) =
      deck.toList[ticket]?.map (fun x => (x,deck.toList.eraseIdx ticket)) := by
  obtain ⟨_,lookup,rest⟩ := Tree.pop_spec deck.valid ticket
  simp only [draw?,Option.map_map,Function.comp_def,asCards,lookup,rest]

theorem Index.draw?_none_iff (deck : Index A) (ticket : Nat) :
    deck.draw? ticket = none ↔ deck.size ≤ ticket := by
  have spec := deck.draw?_spec ticket
  simpa using iff_of_eq (congrArg (· = none) spec)

/-- A successful draw removes exactly one occurrence and preserves survivor order. -/
theorem Index.draw?_result {deck next : Index A} {ticket : Nat} {x : A}
    (hit : deck.draw? ticket = some (x,next)) :
    deck.toList[ticket]? = some x ∧ next.toList = deck.toList.eraseIdx ticket ∧
      next.size + 1 = deck.size := by
  have spec := deck.draw?_spec ticket
  rw [hit] at spec
  cases h : deck.toList[ticket]? with
  | none => simp [h] at spec
  | some y =>
    obtain ⟨rfl,eq⟩ : x = y ∧ next.toList = deck.toList.eraseIdx ticket := by
      simpa [h] using spec
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    refine ⟨rfl,eq,?_⟩
    rw [← next.length_toList,← deck.length_toList,eq,List.length_eraseIdx,ite_eq_left lt]
    omega

/-- Search a deck partitioned into a false prefix and a true suffix.
Return the first true position or the deck size when all entries are false.
The caller must preserve this partition for the supplied predicate. -/
def Index.partitionPoint (deck : Index A) (p : A → Bool) := deck.root.boundary p

theorem Index.partitionPoint_eq (deck : Index A) (p : A → Bool)
    (sorted : deck.toList.Pairwise (fun x y => p x → p y)) :
    deck.partitionPoint p = deck.toList.findIdx p := by
  rw [asCards] at sorted ⊢
  exact Tree.boundary_eq deck.valid p sorted

end Gamelib.Deck
