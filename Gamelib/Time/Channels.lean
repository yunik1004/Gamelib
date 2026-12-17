import Gamelib.Time.Admission.Fits
import Gamelib.Time.Capacity.Limits
import Gamelib.Time.Playback

namespace Gamelib.Booking

variable {I T : Type}

/-- Each channel plays its bookings in order with no interruptions. -/
def Chronological (xs : List (Booking I T)) :=
  xs.Pairwise (fun a b => a.slot.stop ≤ b.slot.start)

private def place (b : Booking I T) : List (List (Booking I T)) → List (List (Booking I T))
  | [] => [[b]]
  | [] :: rows => [b] :: rows
  | (x :: xs) :: rows =>
    if b.slot.stop ≤ x.slot.start then (b :: x :: xs) :: rows
    else (x :: xs) :: place b rows

private theorem place_perm (b : Booking I T) (rows : List (List (Booking I T))) :
    (place b rows).flatten.Perm (b :: rows.flatten) := by
  induction rows with
  | nil => exact .refl _
  | cons row rows ih =>
    cases row with
    | nil => exact .refl _
    | cons x xs =>
      rw [place]
      split
      · exact .refl _
      · rw [List.flatten_cons,List.flatten_cons]
        exact (ih.append_left _).trans List.perm_middle

private theorem place_order (b : Booking I T) (rows : List (List (Booking I T)))
    (h : ∀ row ∈ rows, Chronological row) :
    ∀ row ∈ place b rows, Chronological row := by
  induction rows with
  | nil => simp [place,Chronological]
  | cons row rows ih =>
    have keep : ∀ r ∈ rows, Chronological r := fun r m => h r (by simp [m])
    have ordered := h row (by simp)
    cases row with
    | nil => simp [place,Chronological]; exact keep
    | cons x xs =>
      rw [place]
      split
      · rename_i fits
        intro r mem
        rcases List.mem_cons.mp mem with rfl|m
        · apply List.pairwise_cons.mpr
          refine ⟨?_,ordered⟩
          intro y ym
          rcases List.mem_cons.mp ym with rfl|m
          · exact fits
          · have lt := x.slot.ordered
            have := (List.pairwise_cons.mp ordered).1 y m
            omega
        · exact keep r m
      · intro r mem
        rcases List.mem_cons.mp mem with rfl|m
        · exact ordered
        · exact ih keep r m

private def countAt (xs : List (Booking I T)) (t : Nat) :=
  (xs.filter fun b => b.slot.active t).length

/-- If the booking needs a new channel, every old channel was occupied
at the final tick of the booking. -/
private theorem place_bound (b : Booking I T) (rows : List (List (Booking I T)))
    (later : ∀ x ∈ rows.flatten, b.slot.stop ≤ x.slot.stop) :
    (place b rows).length ≤ rows.length ∨
    (place b rows).length ≤ countAt (b :: rows.flatten) (b.slot.stop - 1) := by
  let t := b.slot.stop - 1
  have active : b.slot.active t := by
    have := b.slot.ordered
    simp [Window.active,t]; omega
  induction rows with
  | nil => simp [place,countAt,show b.slot.active (b.slot.stop-1) = true from active]
  | cons row rows ih =>
    cases row with
    | nil => simp [place]
    | cons x xs =>
      rw [place]
      split
      · simp
      · rename_i busy
        have endAfter := later x (by simp)
        have hit : x.slot.active t := by simp [Window.active,t]; omega
        specialize ih (fun y m => later y (by simp [m]))
        change _ ∨ _ ≤ countAt _ t at ih ⊢
        simp only [countAt,List.flatten_cons,List.filter_cons,List.cons_append,
          List.filter_append,hit,active,ite_true,List.length_cons,List.length_append] at ih ⊢
        omega

private theorem pack_spec (xs : List (Booking I T))
    (ordered : xs.Pairwise (fun a b => a.slot.stop ≤ b.slot.stop)) :
    let rows := xs.foldr place []
    rows.flatten.Perm xs ∧ (∀ row ∈ rows, Chronological row) ∧
    ∃ t, rows.length ≤ countAt xs t := by
  induction xs with
  | nil => exact ⟨.refl _,by simp,0,by simp⟩
  | cons b xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ordered
    obtain ⟨perm,valid,t,peak⟩ := ih tail
    let rows := xs.foldr place []
    refine ⟨(place_perm b rows).trans (perm.cons b),place_order b rows valid,?_⟩
    rcases place_bound b rows (fun y mem => first y (perm.mem_iff.mp mem)) with old|new
    · exact ⟨t, Nat.le_trans old (Nat.le_trans peak (by
        simp only [countAt,List.filter_cons]; split <;> simp))⟩
    · exact ⟨_,Nat.le_trans new (Nat.le_of_eq (((perm.cons b).filter _).length_eq))⟩

-- The index is the latest available start across the channels in a subtree.
-- An internal node stores the child indices so lookup takes constant time.
private inductive Tree (I T : Type) : Nat → Type where
  | leaf (x : Booking I T) (xs : List (Booking I T)) : Tree I T x.slot.start
  | join (size l r : Nat) (left : Tree I T l) (right : Tree I T r) : Tree I T (max l r)

private abbrev Group (I T : Type) := (n : Nat) × Tree I T n

private def size {n : Nat} : Tree I T n → Nat
  | .leaf _ _ => 1
  | .join count _ _ _ _ => count

private def rows {n : Nat} : Tree I T n → List (List (Booking I T))
  | .leaf x xs => [x :: xs]
  | .join _ _ _ a b => rows a ++ rows b

private def combine (a b : Group I T) : Group I T :=
  ⟨_,.join (size a.2 + size b.2) a.1 b.1 a.2 b.2⟩

-- A full subtree doubles its capacity by growing a new right child.
private def grow (x : Booking I T) {n : Nat} : Tree I T n → Group I T
  | .leaf y ys => combine ⟨_,.leaf y ys⟩ ⟨_,.leaf x []⟩
  | .join count l r a b =>
    if size a == size b then combine ⟨_,.join count l r a b⟩ ⟨_,.leaf x []⟩
    else combine ⟨_,a⟩ (grow x b)

private theorem rows_if (p : Prop) [Decidable p] (a b : Group I T) :
    rows (if p then a else b).2 = if p then rows a.2 else rows b.2 := by
  cases ‹Decidable p› <;> rfl

private theorem grow_rows (x : Booking I T) {n : Nat} (tree : Tree I T n) :
    rows (grow x tree).2 = rows tree ++ [[x]] := by
  induction tree with
  | leaf => rfl
  | join _ _ _ a b _ ih => rw [grow,rows_if]; split <;> simp [combine,rows,ih]

private def reuse (x : Booking I T) {n : Nat} : Tree I T n → Group I T
  | .leaf y ys => ⟨_,.leaf x (y::ys)⟩
  | .join _ l _ a b =>
    if x.slot.stop ≤ l then combine (reuse x a) ⟨_,b⟩
    else combine ⟨_,a⟩ (reuse x b)

private theorem skip_group (x : Booking I T) {n : Nat} (tree : Tree I T n)
    (busy : n < x.slot.stop) (rest : List (List (Booking I T))) :
    place x (rows tree ++ rest) = rows tree ++ place x rest := by
  induction tree generalizing rest with
  | leaf => simp [rows,place,Nat.not_le.mpr busy]
  | join _ _ _ a b ia ib =>
    simp only [rows,List.append_assoc]
    rw [ia (by omega),ib (by omega)]

private theorem reuse_rows (x : Booking I T) {n : Nat} (tree : Tree I T n)
    (fits : x.slot.stop ≤ n) (rest : List (List (Booking I T))) :
    place x (rows tree ++ rest) = rows (reuse x tree).2 ++ rest := by
  induction tree generalizing rest with
  | leaf => simp [rows,place,fits,reuse]
  | join _ l _ a b ia ib =>
    rw [reuse,rows_if]
    by_cases h : x.slot.stop ≤ l
    · simp only [h,ite_true,rows,combine,List.append_assoc]
      rw [ia h]
    · simp only [h,ite_false,rows,combine,List.append_assoc]
      rw [skip_group x a (by omega),ib (by omega)]

private def put (x : Booking I T) : Option (Group I T) → Option (Group I T)
  | none => some ⟨_,.leaf x []⟩
  | some g => some (if x.slot.stop ≤ g.1 then reuse x g.2 else grow x g.2)

private def unpack : Option (Group I T) → List (List (Booking I T))
  | none => []
  | some g => rows g.2

private theorem put_eq (x : Booking I T) (state : Option (Group I T)) :
    unpack (put x state) = place x (unpack state) := by
  cases state with
  | none => rfl
  | some g =>
    rw [put]
    split
    · rename_i h
      simpa [unpack] using (reuse_rows x g.2 h []).symm
    · rename_i h
      simpa [unpack,grow_rows,place] using (skip_group x g.2 (Nat.lt_of_not_ge h) []).symm

private theorem unpack_eq (xs : List (Booking I T)) :
    unpack (xs.foldr put none) = xs.foldr place [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,List.foldr_cons,put_eq,ih]

variable [DecidableEq I] (owner : I) (bookings : List (Booking I T))

/-- Pack the owner's complete queue into a minimum number of parallel
channels. Each inner list is one channel in chronological order. -/
def channels :=
  let pool := bookings.filter (·.owner == owner)
  unpack ((pool.mergeSort (fun a b => a.slot.stop ≤ b.slot.stop)).foldr put none)

/-- A packing may list bookings in any order, but must preserve each occurrence. -/
def Packing (rows : List (List (Booking I T))) : Prop :=
  rows.flatten.Perm (bookings.filter (·.owner == owner)) ∧
  ∀ row ∈ rows, row.Pairwise Compatible

private theorem channels_spec :
    let rows := channels owner bookings
    rows.flatten.Perm (bookings.filter (·.owner == owner)) ∧
    (∀ row ∈ rows, Chronological row) ∧
    ∃ t, rows.length ≤ (Capacity.activeAt owner bookings t).length := by
  simp only [channels,unpack_eq]
  let pool := bookings.filter (·.owner == owner)
  let cmp := fun a b : Booking I T => decide (a.slot.stop ≤ b.slot.stop)
  have sorted : (pool.mergeSort cmp).Pairwise (fun a b => a.slot.stop ≤ b.slot.stop) :=
    (List.pairwise_mergeSort (le := cmp)
      (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) pool).imp (by simp [cmp])
  obtain ⟨perm,valid,t,witness⟩ := pack_spec _ sorted
  have eq := List.mergeSort_perm pool cmp
  refine ⟨perm.trans eq,valid,t,?_⟩
  have same := (eq.filter (fun b => b.slot.active t)).length_eq
  unfold countAt at witness
  rw [same] at witness
  simpa only [cmp,pool,List.filter_filter,Bool.and_comm,Capacity.activeAt,List.length_map] using witness

theorem channels_order : ∀ row ∈ channels owner bookings, Chronological row :=
  (channels_spec owner bookings).2.1

theorem channels_packing : Packing owner bookings (channels owner bookings) := by
  refine ⟨(channels_spec owner bookings).1,?_⟩
  intro row mem
  apply (channels_order owner bookings row mem).imp
  intro a b h
  simp [Compatible,Window.overlap,Nat.not_lt.mpr h]

theorem Packing.bound {rows : List (List (Booking I T))}
    (ok : Packing owner bookings rows) (t : Nat) :
    (Capacity.activeAt owner bookings t).length ≤ rows.length := by
  obtain ⟨perm,valid⟩ := ok
  have eq := (perm.filter fun b => b.slot.active t).length_eq
  simp only [Capacity.activeAt,List.length_map]
  simp only [List.filter_filter,Bool.and_comm] at eq ⊢
  rw [← eq]
  clear perm eq
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have one := (fits_one_iff row).mpr (valid row (by simp)) t
    rw [List.countP_eq_length_filter] at one
    have rest := ih (fun r m => valid r (by simp [m]))
    simp only [List.flatten_cons,List.filter_append,List.length_append,List.length_cons] at *
    omega

theorem channels_minimal {rows : List (List (Booking I T))} (h : Packing owner bookings rows) :
    (channels owner bookings).length ≤ rows.length := by
  obtain ⟨t,peak⟩ := (channels_spec owner bookings).2.2
  exact Nat.le_trans peak (h.bound owner bookings t)

/-- With one unit per booking, peak demand equals the number of channels used. -/
theorem channels_eq_peak (limit : Nat) :
    (channels owner bookings).length = ({limit} : Capacity T).peak owner bookings := by
  let c : Capacity T := {limit}
  have unitCost (t : Nat) : c.loadAt owner bookings t =
      (Capacity.activeAt owner bookings t).length := by
    simp [Capacity.loadAt,Capacity.load,c,List.map_const',List.sum_replicate_nat]
  apply Nat.le_antisymm
  · obtain ⟨t,peak⟩ := (channels_spec owner bookings).2.2
    rw [← unitCost] at peak
    exact Nat.le_trans peak (c.peak_spec owner bookings t).1
  · change c.loadAt owner bookings (c.peakTime owner bookings) ≤ _
    rw [unitCost]
    exact (channels_packing owner bookings).bound owner bookings _

theorem channels_fit_iff (limit : Nat) :
    (channels owner bookings).length ≤ limit ↔
      ({limit} : Capacity T).overloads owner bookings = [] := by
  rw [channels_eq_peak owner bookings limit,Capacity.peak_le_iff]

/-- Channel count measures the demand of the specified owner only. -/
theorem channels_le_iff_fits (limit : Nat) :
    (channels owner bookings).length ≤ limit ↔
      Window.Fits Booking.slot limit (bookings.filter (·.owner == owner)) := by
  have eq (t : Nat) : (Capacity.activeAt owner bookings t).length =
      (bookings.filter (·.owner == owner)).countP (fun b => b.slot.active t) := by
    simp only [Capacity.activeAt,List.length_map,List.countP_eq_length_filter,
      List.filter_filter,Bool.and_comm]
  constructor
  · intro bound t
    rw [← eq]
    exact Nat.le_trans ((channels_packing owner bookings).bound owner bookings t) bound
  · intro fits
    obtain ⟨t,h⟩ := (channels_spec owner bookings).2.2
    rw [eq] at h
    exact Nat.le_trans h (fits t)

end Gamelib.Booking
