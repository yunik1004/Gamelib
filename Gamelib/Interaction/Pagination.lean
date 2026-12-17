import Gamelib.Interaction.Layout.Stack

namespace Gamelib

/-- A fixed number of slots per page. All page, slot and item indices start at zero. -/
structure Pager where
  size : Nat
  positive : 0 < size := by decide
  wrap : Bool := false
  deriving Repr, DecidableEq

namespace Pager

variable (p : Pager) {α : Type}

/-- An empty list has no pages. -/
def count (total : Nat) := if total = 0 then 0 else (total-1) / p.size + 1

def rows (xs : List α) (page : Nat) := (xs.drop (p.size * page)).take p.size

def address (index : Nat) : Nat × Nat := (index / p.size,index % p.size)

theorem page_iff (total page : Nat) :
    page < p.count total ↔ p.size * page < total := by
  unfold count
  split
  · omega
  · rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le p.positive,Nat.mul_comm page]
    omega

theorem rows_nonempty (xs : List α) (page : Nat) :
    p.rows xs page ≠ [] ↔ page < p.count xs.length := by
  rw [page_iff]
  have := p.positive
  simp [rows,List.drop_eq_nil_iff]
  omega

/-- Visiting each page once preserves every item in order, including duplicates. -/
theorem rows_partition (xs : List α) :
    (List.range (p.count xs.length)).flatMap (p.rows xs) = xs := by
  have firstPages (n : Nat) : (List.range n).flatMap (p.rows xs) = xs.take (p.size*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,ih,Nat.mul_succ,List.take_add]
      simp [rows]
  rw [firstPages,List.take_of_length_le]
  exact Nat.le_of_not_gt (fun lt => Nat.lt_irrefl _ ((p.page_iff _ _).mpr lt))

/-- Reading beyond a page never selects the first item on a later page. -/
theorem rows_get (xs : List α) (page slot : Nat) :
    (p.rows xs page)[slot]? = if slot < p.size then xs[p.size * page + slot]? else none := by
  simp [rows,List.getElem?_take,List.getElem?_drop]

theorem address_get (xs : List α) (index : Nat) :
    (p.rows xs (p.address index).1)[(p.address index).2]? = xs[index]? := by
  rw [rows_get]
  simp [address,Nat.mod_lt _ p.positive,Nat.div_add_mod]

theorem address_iff (index page slot : Nat) :
    p.address index = (page,slot) ↔ slot < p.size ∧ p.size * page + slot = index := by
  constructor
  · simp only [address,Prod.mk.injEq]
    rintro ⟨rfl,rfl⟩
    exact ⟨Nat.mod_lt _ p.positive,Nat.div_add_mod _ _⟩
  · rintro ⟨lt,rfl⟩
    simp [address,Nat.mul_add_div p.positive,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

/-- Keep the preferred slot in caller state. A short page temporarily selects
its final item. An absent page has no selection. -/
def select (total page preferred : Nat) : Option Nat :=
  let base := p.size * page
  if base < total then some (base + min preferred (min p.size (total-base) - 1)) else none

theorem select_spec (total page preferred : Nat) :
    match p.select total page preferred with
    | none => p.count total ≤ page
    | some i => i < total ∧ (p.address i).1 = page ∧ (p.address i).2 ≤ preferred ∧
        ∀ j, j < total → (p.address j).1 = page → (p.address j).2 ≤ preferred → j ≤ i := by
  unfold select
  dsimp only
  by_cases live : p.size * page < total
  · rw [ite_eq_left live]
    have := p.positive
    have addr := (p.address_iff _ page (min preferred (min p.size (total-p.size*page)-1))).mpr
      ⟨by omega,rfl⟩
    dsimp only
    rw [addr]
    refine ⟨by omega,rfl,by dsimp; omega,?_⟩
    intro j bound same le
    have loc := (p.address_iff j page (p.address j).2).mp (by rw [← same])
    omega
  · rw [ite_eq_right live]
    change p.count total ≤ page
    rw [← Nat.not_lt,page_iff]
    assumption

/-- Reject stale page indices. At a boundary, stay on the same page unless
wrapping is enabled. -/
def next (total page : Nat) : Option Nat :=
  if page < p.count total then
    some (if page+1 < p.count total then page+1 else if p.wrap then 0 else page)
  else none

def previous (total page : Nat) : Option Nat :=
  if page < p.count total then
    some (if page = 0 ∧ p.wrap then p.count total - 1 else page-1)
  else none

theorem next_valid {total page q : Nat} (h : p.next total page = some q) :
    q < p.count total := by
  unfold next at h
  split at h
  · cases h
    split <;> try split
    all_goals omega
  · contradiction

theorem previous_valid {total page q : Nat} (h : p.previous total page = some q) :
    q < p.count total := by
  unfold previous at h
  split at h
  · cases h
    split <;> omega
  · contradiction

theorem wrap_roundtrip (cycle : p.wrap) (total page : Nat) (valid : page < p.count total) :
    (p.next total page).bind (p.previous total) = some page ∧
    (p.previous total page).bind (p.next total) = some page := by
  simp [next,previous,cycle,valid]
  grind

/-- A page and slot for a unique ID, or the first two conflicting positions. -/
inductive Location where
  | missing
  | unique (position : Nat × Nat)
  | ambiguous (first second : Nat × Nat)
  deriving Repr, DecidableEq

variable {I : Type} [DecidableEq I] (key : α → I) (wanted : I)

private def scan (pos : Nat) (first : Option Nat) : List α → Location
  | [] => match first with
    | none => .missing
    | some i => .unique (p.address i)
  | x :: xs =>
    if key x = wanted then
      match first with
      | none => scan (pos+1) (some pos) xs
      | some i => .ambiguous (p.address i) (p.address pos)
    else scan (pos+1) first xs

/-- Locate a saved ID after reordering or filtering. Stop at the second match.
Only duplicate occurrences of the requested ID affect the result. -/
def locate (xs : List α) := p.scan key wanted 0 none xs

private def Correct (xs : List α) (result : Location) : Prop :=
  let hit := fun i : Nat => xs[i]?.map key = some wanted
  match result with
  | .missing => ∀ i, ¬hit i
  | .unique a => ∃ i, a = p.address i ∧ ∀ j, hit j ↔ j = i
  | .ambiguous a b => ∃ i j, i < j ∧ a = p.address i ∧ b = p.address j ∧
      ∀ k, k ≤ j → (hit k ↔ k = i ∨ k = j)

private theorem scan_correct (xs rest : List α) (pos : Nat) (first : Option Nat)
    (suffix : xs.drop pos = rest) (seen : ∀ i ∈ first, i < pos)
    (prior : ∀ i, i < pos → (xs[i]?.map key = some wanted ↔ first = some i)) :
    p.Correct key wanted xs (p.scan key wanted pos first rest) := by
  induction rest generalizing pos first with
  | nil =>
    have done (i : Nat) : xs[i]?.map key = some wanted ↔ first = some i := by
      by_cases lt : i < pos
      · exact prior i lt
      · have endOfList := List.drop_eq_nil_iff.mp suffix
        have absent : first ≠ some i := fun eq => lt (seen i eq)
        simp [List.getElem?_eq_none (show xs.length ≤ i by omega),absent]
    cases first with
    | none => simpa [Correct,scan] using done
    | some i => exact ⟨i,rfl,fun j => by simpa [eq_comm] using done j⟩
  | cons x rest ih =>
    have head : xs[pos]? = some x := by rw [← List.head?_drop,suffix]; rfl
    have tail : xs.drop (pos+1) = rest := by rw [← List.tail_drop,suffix]; rfl
    rw [scan.eq_def]
    dsimp only
    split
    · rename_i hit
      cases first with
      | none =>
        apply ih (pos+1) (some pos) tail (by simp)
        intro i lt
        by_cases eq : i = pos
        · simp [eq,head,hit]
        · simpa [eq,Ne.symm eq] using prior i (by omega)
      | some i =>
        have lt := seen i rfl
        refine ⟨i,pos,lt,rfl,rfl,?_⟩
        intro k le
        by_cases eq : k = pos
        · simp [eq,head,hit]
        · simpa [eq,eq_comm] using prior k (by omega)
    · rename_i miss
      apply ih (pos+1) first tail (fun i m => Nat.lt_succ_of_lt (seen i m))
      intro i lt
      by_cases eq : i = pos
      · have absent : first ≠ some pos := fun e => Nat.lt_irrefl _ (seen pos e)
        simp [eq,head,miss,absent]
      · exact prior i (by omega)

theorem locate_spec (xs : List α) :
    let hit := fun i : Nat => xs[i]?.map key = some wanted
    match p.locate key wanted xs with
    | .missing => ∀ i, ¬hit i
    | .unique a => ∃ i, a = p.address i ∧ ∀ j, hit j ↔ j = i
    | .ambiguous a b => ∃ i j, i < j ∧ a = p.address i ∧ b = p.address j ∧
        ∀ k, k ≤ j → (hit k ↔ k = i ∨ k = j) :=
  p.scan_correct key wanted xs xs 0 none (by simp) (by simp) (by simp)

private theorem address_inj (i j : Nat) : p.address i = p.address j ↔ i = j := by
  constructor
  · intro eq
    have hi := Nat.div_add_mod i p.size
    have hj := Nat.div_add_mod j p.size
    simp only [address,Prod.mk.injEq] at eq
    rw [eq.1,eq.2] at hi
    exact hi.symm.trans hj
  · exact fun eq => congrArg p.address eq

/-- The unique result identifies exactly one matching slot across all pages. -/
theorem locate_unique_iff (xs : List α) (position : Nat × Nat) :
    p.locate key wanted xs = .unique position ↔
      ∀ b : Nat × Nat, (p.rows xs b.1)[b.2]?.map key = some wanted ↔ b = position := by
  have spec := p.locate_spec key wanted xs
  dsimp only at spec
  constructor
  · intro found
    rw [found] at spec
    obtain ⟨i,rfl,unique⟩ := spec
    rintro ⟨page,slot⟩
    simp only [rows_get,eq_comm (a := (page,slot)),address_iff]
    split
    · rename_i inside
      simp [inside,unique]
    · rename_i outside
      simp [outside]
  · intro onlyAt
    have hit := (onlyAt position).mpr rfl
    obtain ⟨page,slot⟩ := position
    simp only [rows_get] at hit
    split at hit
    · have addressOf (i : Nat) (matchId : xs[i]?.map key = some wanted) :
          p.address i = (page,slot) := by
        apply (onlyAt _).mp
        rwa [address_get]
      cases result : p.locate key wanted xs <;> rw [result] at spec
      · exact False.elim (spec _ hit)
      · obtain ⟨i,rfl,unique⟩ := spec
        exact congrArg Location.unique (addressOf i ((unique i).mpr rfl))
      · obtain ⟨i,j,lt,_,_,firstTwo⟩ := spec
        have a := addressOf i ((firstTwo i (by omega)).mpr (.inl rfl))
        have b := addressOf j ((firstTwo j (by omega)).mpr (.inr rfl))
        exact False.elim (Nat.ne_of_lt lt ((p.address_inj i j).mp (a.trans b.symm)))
    · contradiction

end Pager

namespace StackLayout

variable (s : StackLayout) (r : Rect) (size : Nat)

/-- Maximum number of equally sized items at the specified gap. -/
def capacity :=
  if 0 < size ∧ 0 < s.breadth r then (s.extent r + s.gap) / (size + s.gap) else 0

theorem capacity_iff (n : Nat) :
    n ≤ s.capacity r size ↔ ∃ frames, s.Valid r (List.replicate n size) frames := by
  rw [← place_iff]
  cases n with
  | zero => simp [place,required]
  | succ n =>
    have fit : ((s.place r (List.replicate (n+1) size)).isSome) ↔
        0 < s.breadth r ∧ 0 < size ∧ (n+1)*size + s.gap*n ≤ s.extent r := by
      simp [place,required,List.mem_replicate,List.sum_replicate_nat]
      omega
    rw [fit,capacity]
    split
    · rename_i good
      rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_add,Nat.succ_mul n s.gap,Nat.mul_comm n s.gap]
      omega
    · omega

/-- Build the largest pager that fits the current layout. -/
def pager (wrap : Bool := false) : Option Pager :=
  if pos : 0 < s.capacity r size then some ⟨s.capacity r size,pos,wrap⟩ else none

end StackLayout
end Gamelib
