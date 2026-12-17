import Gamelib.Core.Probability.Expectation

/-! Merge repeated outcomes and divide out common factors while preserving expectations. -/

namespace Gamelib.Distribution

variable {A : Type}

private def addWeight [DecidableEq A] (a : A) (n : Nat) : List (A × Nat) → List (A × Nat)
  | [] => [(a,n)]
  | (b,m) :: xs => if a = b then (b,n+m)::xs else (b,m)::addWeight a n xs

private def insertWeight [DecidableEq A] (a : A) (n : Nat) (rev : List (A × Nat)) :
    List (A × Nat) → List (A × Nat)
  | [] => rev.reverseAux [(a,n)]
  | (b,m) :: xs =>
    if a = b then rev.reverseAux ((b,n+m) :: xs) else insertWeight a n ((b,m) :: rev) xs

private def addWeightTR [DecidableEq A] (a : A) (n : Nat) :=
  insertWeight a n []

@[csimp] private theorem addWeight_eq : @addWeight = @addWeightTR := by
  funext A inst a n xs
  suffices ∀ rev, insertWeight a n rev xs = rev.reverse ++ addWeight a n xs by
    simpa [addWeightTR] using (this []).symm
  induction xs with
  | nil => simp [insertWeight, addWeight, List.reverseAux_eq]
  | cons x xs ih =>
    obtain ⟨b, m⟩ := x
    by_cases h : a = b <;>
      simp [insertWeight, addWeight, h, List.reverseAux_eq, ih, List.append_assoc]

private def merged [DecidableEq A] (xs : List (A × Nat)) :=
  xs.foldl (fun acc (a,n) => addWeight a n acc) []

private def divisor (xs : List (A × Nat)) :=
  xs.foldl (fun g x => Nat.gcd g x.2) 0

private def reduceWeights (g : Nat) (xs : List (A × Nat)) :=
  xs.filterMap fun (a,n) => if n == 0 then none else some (a,n / g)

private theorem weighted_one (xs : List (A × Nat)) :
    weightedSum xs (fun _ => 1) = ((xs.map Prod.snd).sum : Rat) := by
  induction xs with
  | nil => simp [weightedSum]
  | cons x xs ih => simp [weightedSum,Rat.natCast_add] at ih ⊢; rw [ih]

private theorem weighted_addWeight [DecidableEq A] (score : A → Rat) (a : A) (n : Nat)
    (xs : List (A × Nat)) :
    weightedSum (addWeight a n xs) score = score a * n + weightedSum xs score := by
  induction xs with
  | nil => simp [weightedSum,addWeight]
  | cons x xs ih =>
    obtain ⟨b,m⟩ := x
    by_cases eq : a = b
    · subst a
      simp [weightedSum,addWeight,Rat.natCast_add,Rat.mul_add,Rat.add_assoc]
    · simp only [addWeight,ite_eq_right eq,weightedSum,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      ac_rfl

private theorem weighted_merged [DecidableEq A] (score : A → Rat) (xs : List (A × Nat)) :
    weightedSum (merged xs) score = weightedSum xs score := by
  suffices ∀ acc, weightedSum (xs.foldl (fun ys (a,n) => addWeight a n ys) acc) score =
      weightedSum xs score + weightedSum acc score by
    simpa [merged,weightedSum,Rat.add_zero] using this []
  induction xs with
  | nil => simp [weightedSum,Rat.zero_add]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    intro acc
    rw [List.foldl_cons,ih,weighted_addWeight]
    simp only [weightedSum,List.map_cons,List.sum_cons]
    ac_rfl

private theorem divides (xs : List (A × Nat)) :
    ∀ x ∈ xs, divisor xs ∣ x.2 := by
  suffices ∀ g, let d := xs.foldl (fun g x => Nat.gcd g x.2) g
                d ∣ g ∧ ∀ x ∈ xs, d ∣ x.2 from (this 0).2
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro g
    obtain ⟨dvd,rest⟩ := ih (Nat.gcd g x.2)
    simp only [List.foldl_cons,List.forall_mem_cons]
    exact ⟨Nat.dvd_trans dvd (Nat.gcd_dvd_left _ _),
      Nat.dvd_trans dvd (Nat.gcd_dvd_right _ _),rest⟩

private theorem weighted_reduce (score : A → Rat) (xs : List (A × Nat)) (g : Nat)
    (dvd : ∀ x ∈ xs, g ∣ x.2) :
    weightedSum (reduceWeights g xs) score * g = weightedSum xs score := by
  induction xs with
  | nil => simp [weightedSum,reduceWeights]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    rw [List.forall_mem_cons] at dvd
    specialize ih dvd.2
    have eq : ((n/g : Nat) : Rat) * g = n := by
      rw [← Rat.natCast_mul,Nat.div_mul_cancel dvd.1]
    by_cases zero : n = 0
    · subst n
      simpa [weightedSum,reduceWeights,Rat.zero_add] using ih
    · simp [weightedSum,reduceWeights,zero,Rat.add_mul,Rat.mul_assoc,eq] at ih ⊢
      rw [ih]

private theorem scaled_weight [DecidableEq A] (score : A → Rat) (xs : List (A × Nat)) :
    weightedSum (reduceWeights (divisor (merged xs)) (merged xs)) score * divisor (merged xs) =
      weightedSum xs score := by
  rw [weighted_reduce _ _ _ (divides _),weighted_merged]

private theorem scaled_total [DecidableEq A] (xs : List (A × Nat)) :
    ((reduceWeights (divisor (merged xs)) (merged xs)).map Prod.snd).sum *
      divisor (merged xs) = (xs.map Prod.snd).sum := by
  have eq := scaled_weight (fun _ => 1) xs
  rw [weighted_one,weighted_one,← Rat.natCast_mul] at eq
  exact Rat.natCast_inj.mp eq

/-- Merge equal outcomes in first occurrence order, drop zero weights and
divide the remaining weights by their greatest common divisor. -/
def compact [DecidableEq A] (d : Distribution A) : Distribution A :=
  let xs := merged d.entries
  ⟨reduceWeights (divisor xs) xs,by
    have pos := d.positive
    rw [← scaled_total d.entries] at pos
    exact Nat.pos_of_mul_pos_right pos⟩

private theorem addWeight_keys [DecidableEq A] (a : A) (n : Nat) (xs : List (A × Nat)) :
    (addWeight a n xs).map Prod.fst =
      if a ∈ xs.map Prod.fst then xs.map Prod.fst else xs.map Prod.fst ++ [a] := by
  induction xs with
  | nil => simp [addWeight]
  | cons x xs ih =>
    obtain ⟨b,m⟩ := x
    by_cases eq : a = b
    · simp [addWeight,eq]
    · simp only [addWeight,ite_eq_right eq,List.map_cons,ih,List.mem_cons]
      split <;> simp_all

private theorem merged_nodup [DecidableEq A] (xs : List (A × Nat)) :
    ((merged xs).map Prod.fst).Nodup := by
  suffices ∀ acc : List (A × Nat), (acc.map Prod.fst).Nodup →
      ((xs.foldl (fun ys (a,n) => addWeight a n ys) acc).map Prod.fst).Nodup from
    this [] (by simp)
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro acc h
    apply ih
    rw [addWeight_keys]
    split
    · exact h
    · simp_all [List.nodup_append]
      rintro _ m mem rfl
      exact ‹∀ m, ¬(x.1,m) ∈ acc› m mem

private theorem reduced_keys (xs : List (A × Nat)) (g : Nat) :
    ((reduceWeights g xs).map Prod.fst).Sublist (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [reduceWeights]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    by_cases zero : n = 0
    · simpa [reduceWeights,zero] using ih.cons a
    · simpa [reduceWeights,zero] using ih.cons_cons a

theorem compact_nodup [DecidableEq A] (d : Distribution A) :
    (d.compact.entries.map Prod.fst).Nodup :=
  (merged_nodup d.entries).sublist (reduced_keys _ _)

theorem compact_positive [DecidableEq A] (d : Distribution A) :
    ∀ x ∈ d.compact.entries, 0 < x.2 := by
  intro x hx
  obtain ⟨⟨a,n⟩,mem,eq⟩ := List.mem_filterMap.mp hx
  by_cases zero : n = 0
  · simp [zero] at eq
  · simp [zero] at eq
    subst x
    have cancel := Nat.div_mul_cancel (divides (merged d.entries) (a,n) mem)
    apply Nat.pos_of_mul_pos_right (b := divisor (merged d.entries))
    rw [cancel]
    exact Nat.pos_of_ne_zero zero

theorem expectation_compact [DecidableEq A] (d : Distribution A) (score : A → Rat) :
    d.compact.expectation score = d.expectation score := by
  have pos := Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive)
  have reduced := Rat.ne_of_gt (Rat.natCast_pos.mpr d.compact.positive)
  change weightedSum d.compact.entries score / _ = weightedSum d.entries score / _
  rw [← Rat.mul_div_cancel (a := weightedSum d.compact.entries score / _) pos]
  congr 1
  have eq : ((d.entries.map Prod.snd).sum : Rat) =
      ((d.compact.entries.map Prod.snd).sum : Rat) * divisor (merged d.entries) := by
    rw [← Rat.natCast_mul]
    exact congrArg Nat.cast (scaled_total d.entries).symm
  rw [eq,← Rat.mul_assoc,Rat.div_mul_cancel reduced]
  exact scaled_weight score d.entries

theorem probability_compact [DecidableEq A] (d : Distribution A) (event : A → Bool) :
    d.compact.probability event = d.probability event :=
  expectation_compact _ _

theorem variance_compact [DecidableEq A] (d : Distribution A) (score : A → Rat) :
    d.compact.variance score = d.variance score := by
  simp only [variance,expectation_compact]

/-- Compaction cannot introduce a new outcome. -/
theorem compact_subset [DecidableEq A] (d : Distribution A) :
    d.compact.entries.map Prod.fst ⊆ d.entries.map Prod.fst := by
  apply List.Subset.trans (reduced_keys (merged d.entries) _).subset
  suffices ∀ xs acc : List (A × Nat),
      ((xs.foldl (fun ys (a,n) => addWeight a n ys) acc).map Prod.fst) ⊆
        acc.map Prod.fst ++ xs.map Prod.fst by simpa [merged] using this d.entries []
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro acc a mem
    have h := ih (addWeight x.1 x.2 acc) mem
    rw [addWeight_keys] at h
    split at h <;> simp only [List.mem_append,List.map_cons,List.mem_cons,List.not_mem_nil] at h ⊢ <;>
      grind

-- Keep the first occurrence of each key even when its first weight is zero.
private theorem merged_keys [DecidableEq A] (xs : List (A × Nat)) :
    (merged xs).map Prod.fst = (xs.map Prod.fst).eraseDups := by
  suffices ∀ ys : List (A × Nat),
      (merged ys.reverse).map Prod.fst = (ys.reverse.map Prod.fst).eraseDups by
    simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    rw [List.reverse_cons]
    simp only [merged,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (addWeight x.1 x.2 (merged ys.reverse)).map Prod.fst = _
    rw [addWeight_keys, ih, List.map_append, List.eraseDups_append]
    generalize ys.reverse.map Prod.fst = keys
    by_cases h : x.1 ∈ keys <;>
      simp [List.removeAll, List.mem_eraseDups, h, List.eraseDups_cons]

private theorem ticket_merge [DecidableEq A] (xs : List (A × Nat)) (k : A) :
    countTickets (merged xs) (· == k) = countTickets xs (· == k) := by
  apply Rat.natCast_inj.mp
  rw [← weightedSum_indicator, weighted_merged, weightedSum_indicator]

namespace Internal

/-- Reduce a list of combined weights to the smallest integral ticket table. -/
def normalize (rows : List (A × Nat)) := reduceWeights (divisor rows) rows

private theorem merged_eq [DecidableEq A] (xs : List (A × Nat)) :
    merged xs = (xs.map Prod.fst).eraseDups.map fun k => (k, countTickets xs (· == k)) := by
  rw [← merged_keys, List.map_map]
  symm
  refine (List.map_congr_left (f := fun x : A × Nat =>
    (x.1, countTickets xs (· == x.1))) (g := id) (l := merged xs)
      (fun x hx => Prod.ext rfl ((ticket_merge xs x.1).symm.trans
        (countTickets_of_mem _ (merged_nodup xs) x hx)))).trans (List.map_id _)

private theorem merged_twice [DecidableEq A] (xs : List (A × Nat)) :
    merged (merged xs) = merged xs := by
  have unique (keys : List A) (h : keys.Nodup) : keys.eraseDups = keys := by
    induction keys with
    | nil => rfl
    | cons k ks ih =>
      obtain ⟨absent,nd⟩ := List.nodup_cons.mp h
      rw [List.eraseDups_cons, List.filter_eq_self.mpr _, ih nd]
      intro b mem
      have ne : b ≠ k := by rintro rfl; contradiction
      simp [ne]
  rw [merged_eq (merged xs), unique _ (merged_nodup xs), merged_keys]
  simp only [ticket_merge]
  exact (merged_eq xs).symm

private def mergeUntil [DecidableEq A] (limit : Nat)
    (finish : List (A × Nat) → List (A × Nat) → List (A × Nat))
    (acc : List (A × Nat)) : List (A × Nat) → List (A × Nat)
  | [] => normalize acc
  | (a,n) :: rest =>
    if limit < acc.length then finish acc ((a,n) :: rest)
    else mergeUntil limit finish (addWeight a n acc) rest

private theorem mergeUntil_eq [DecidableEq A] (d : Distribution A) (limit : Nat)
    (finish : List (A × Nat) → List (A × Nat) → List (A × Nat))
    (ok : ∀ before rest, before ++ rest = d.entries →
      finish (merged before) rest = d.compact.entries) :
    mergeUntil limit finish [] d.entries = d.compact.entries := by
  suffices ∀ rest before, before ++ rest = d.entries →
      mergeUntil limit finish (merged before) rest = d.compact.entries from this _ [] rfl
  intro rest
  induction rest with
  | nil =>
    intro before h
    rw [List.append_nil] at h
    subst before
    rfl
  | cons x xs ih =>
    intro before h
    rw [mergeUntil]
    split
    · exact ok _ _ h
    · simpa only [merged, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        ih (before ++ [x]) (by simpa)

/-- Merge rows in a list while at most `limit` keys have appeared. If the next
row would require scanning a longer list, use the fallback for the whole table. -/
def compactWithFallback [DecidableEq A] (d : Distribution A) (limit : Nat)
    (fallback : Unit → List (A × Nat)) :=
  mergeUntil limit (fun _ _ => fallback ()) [] d.entries

theorem compactWithFallback_eq [DecidableEq A] (d : Distribution A) (limit : Nat)
    (fallback : Unit → List (A × Nat)) (ok : fallback () = d.compact.entries) :
    compactWithFallback d limit fallback = d.compact.entries :=
  mergeUntil_eq d limit (fun _ _ => fallback ()) fun _ _ _ => ok

/-- Continue from accumulated weights followed by the unread rows. Keep zero
weights and the original scale until the final merge. -/
def compactResume [DecidableEq A] (d : Distribution A) (limit : Nat)
    (finish : List (A × Nat) → List (A × Nat)) :=
  mergeUntil limit (fun acc rest => finish (acc ++ rest)) [] d.entries

theorem compactResume_eq [DecidableEq A] (d : Distribution A) (limit : Nat)
    (finish : List (A × Nat) → List (A × Nat))
    (ok : ∀ xs, finish xs = normalize ((xs.map Prod.fst).eraseDups.map fun k =>
      (k, countTickets xs (· == k)))) :
    compactResume d limit finish = d.compact.entries := by
  apply mergeUntil_eq
  intro before rest h
  change finish _ = normalize (merged d.entries)
  rw [ok, ← merged_eq, ← h]
  simp only [merged, List.foldl_append]
  exact congrArg (fun acc => normalize (rest.foldl (fun ys x => addWeight x.1 x.2 ys) acc))
    (merged_twice before)

theorem compact_entries [DecidableEq A] (d : Distribution A) :
    d.compact.entries = normalize ((d.entries.map Prod.fst).eraseDups.map fun k =>
      (k, countTickets d.entries (· == k))) := by
  change normalize (merged d.entries) = _
  rw [merged_eq]

end Internal
end Gamelib.Distribution
