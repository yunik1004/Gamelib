namespace Gamelib.Lineup

variable {A : Type}

/-- Both indices are zero-based. Equal values keep distinct positions. -/
structure Pick (A : Type) where
  group : Nat
  index : Nat
  value : A
  deriving Repr, DecidableEq

/-- Number of ordered outcomes with one position from each group. -/
def count : List (List A) → Nat
  | [] => 1
  | row :: rows => count rows * (rows.length + 1) * row.length

theorem count_zero_iff (groups : List (List A)) :
    count groups = 0 ↔ ∃ row ∈ groups, row.isEmpty = true := by
  induction groups with
  | nil => simp [count]
  | cons row rows ih => simp [count,Nat.mul_eq_zero,ih,or_comm]

-- Carry the remaining group count instead of measuring every suffix.
private def countFrom : List (List A) → Nat → Nat → Nat
  | [],_,acc => acc
  | row :: rows,n,acc =>
    if row.isEmpty then 0 else countFrom rows (n-1) (acc * n * row.length)

private theorem countFrom_eq (groups : List (List A)) (acc : Nat) :
    countFrom groups groups.length acc = acc * count groups := by
  induction groups generalizing acc with
  | nil => simp [countFrom,count]
  | cons row rows ih =>
    cases row with
    | nil => simp [countFrom,count]
    | cons x xs =>
      simp only [countFrom,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
        List.length_cons,Nat.add_sub_cancel,ih,count]
      ac_rfl

private def countFast (groups : List (List A)) := countFrom groups groups.length 1

@[csimp] private theorem count_fast : @count = @countFast := by
  funext A groups
  simp [countFast,countFrom_eq]

/-- Draw with group indices starting at the supplied offset. -/
def drawFrom : List (List A) → Nat → Nat → Option (List (Pick A))
  | [],_,t => if t == 0 then some [] else none
  | row :: rows,g,t => do
    let i := t % row.length
    let v ← row[i]?
    let q := t / row.length
    let n := rows.length + 1
    let tail ← drawFrom rows (g+1) (q / n)
    return tail.insertIdx (q % n) ⟨g,i,v⟩

-- Insert in reverse group order after the last digit validates the ticket.
private def insertPicks (xs : List (Pick A)) (pending : List (Nat × Pick A)) :=
  pending.foldl (fun acc (i,p) => acc.insertIdx i p) xs

private def decode : List (List A) → Nat → Nat → Nat → List (Nat × Pick A) →
    Option (List (Pick A))
  | [],_,_,t,pending => if t == 0 then some (insertPicks [] pending) else none
  | row :: rows,n,g,t,pending =>
    let i := t % row.length
    match row[i]? with
    | none => none
    | some v =>
      let q := t / row.length
      decode rows (n-1) (g+1) (q / n) ((q % n,⟨g,i,v⟩) :: pending)

private theorem decode_eq (groups : List (List A)) (g t : Nat) (pending : List (Nat × Pick A)) :
    decode groups groups.length g t pending =
      (drawFrom groups g t).map (fun xs => insertPicks xs pending) := by
  induction groups generalizing g t pending with
  | nil => simp [decode,drawFrom]
  | cons row rows ih =>
    simp only [decode,drawFrom,List.length_cons,Nat.add_sub_cancel]
    cases row[t % row.length]? with
    | none => rfl
    | some v =>
      simp only [ih]
      cases drawFrom rows (g+1) (t / row.length / (rows.length+1)) <;> rfl

private def drawFast (groups : List (List A)) (g t : Nat) :=
  decode groups groups.length g t []

@[csimp] private theorem drawFrom_fast : @drawFrom = @drawFast := by
  funext A groups g t
  rw [drawFast,decode_eq]
  cases drawFrom groups g t <;> rfl

/-- Pick one entry per group and shuffle them from a single bounded ticket. -/
def draw (groups : List (List A)) (ticket : Nat) :=
  drawFrom groups 0 ticket

theorem drawFrom_iff (groups : List (List A)) (g t : Nat) :
    (drawFrom groups g t).isSome ↔ t < count groups := by
  induction groups generalizing g t with
  | nil => simp [drawFrom,count]
  | cons row rows ih =>
    by_cases h : 0 < row.length
    · have lt := Nat.mod_lt t h
      rw [count,← Nat.div_lt_iff_lt_mul h,← Nat.div_lt_iff_lt_mul (Nat.succ_pos _),← ih (g+1)]
      rw [drawFrom]
      simp [List.getElem?_eq_getElem lt]
      cases drawFrom rows (g+1) (t / row.length / (rows.length+1)) <;> rfl
    · have z := Nat.eq_zero_of_not_pos h
      simp [drawFrom,count,List.length_eq_zero_iff.mp z]

theorem draw_iff (groups : List (List A)) (ticket : Nat) :
    (draw groups ticket).isSome ↔ ticket < count groups :=
  drawFrom_iff groups 0 ticket

theorem drawFrom_spec {groups : List (List A)} {g t : Nat} {xs : List (Pick A)}
    (h : drawFrom groups g t = some xs) :
    (xs.map Pick.group).Perm (List.range' g groups.length) ∧
      ∀ p ∈ xs, ∃ row, (row,p.group) ∈ groups.zipIdx g ∧ row[p.index]? = some p.value := by
  induction groups generalizing g t xs with
  | nil =>
    simp [drawFrom] at h
    simp [h.2]
  | cons row rows ih =>
    rw [drawFrom] at h
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨v,hv,tail,ht,rfl⟩ := h
    obtain ⟨order,ok⟩ := ih ht
    have len : tail.length = rows.length := by simpa using order.length_eq
    have perm := List.perm_insertIdx (Pick.mk g (t % row.length) v) tail
      (i := t / row.length % (rows.length+1)) (by rw [len]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))
    constructor
    · rw [List.length_cons,List.range'_succ]
      exact (perm.map Pick.group).trans (order.cons g)
    · intro p mem
      rw [perm.mem_iff,List.mem_cons] at mem
      rcases mem with rfl | m
      · exact ⟨row,by simp,hv⟩
      · obtain ⟨r,member,hit⟩ := ok p m
        exact ⟨r,by rw [List.zipIdx_cons]; exact .tail _ member,hit⟩

theorem draw_spec {groups : List (List A)} {ticket : Nat} {xs : List (Pick A)}
    (hit : draw groups ticket = some xs) :
    (xs.map Pick.group).Perm (List.range groups.length) ∧
      ∀ p ∈ xs, ∃ row, (row,p.group) ∈ groups.zipIdx ∧ row[p.index]? = some p.value := by
  rw [List.range_eq_range']
  exact drawFrom_spec hit

private theorem insert_middle (l r : List (Pick A)) (p : Pick A) :
    (l ++ r).insertIdx l.length p = l ++ p :: r := by
  induction l <;> simp_all

private theorem complete {groups : List (List A)} {g : Nat} {xs : List (Pick A)}
    (order : (xs.map Pick.group).Perm (List.range' g groups.length))
    (ok : ∀ p ∈ xs, ∃ row, (row,p.group) ∈ groups.zipIdx g ∧ row[p.index]? = some p.value) :
    ∃ t, drawFrom groups g t = some xs := by
  induction groups generalizing g xs with
  | nil =>
    have empty : xs = [] := by simpa using order.length_eq
    exact ⟨0,by simp [drawFrom,empty]⟩
  | cons row rows ih =>
    rw [List.length_cons,List.range'_succ] at order
    obtain ⟨p,mem,hg⟩ := List.mem_map.mp (order.mem_iff.mpr (List.mem_cons_self ..))
    subst g
    obtain ⟨r,hr,hit⟩ := ok p mem
    rw [List.zipIdx_cons,List.mem_cons] at hr
    have same : r = row := by
      rcases hr with h | h
      · exact (Prod.mk.inj h).1
      · have bad := List.mem_map_of_mem (f := Prod.snd) h
        simp [List.zipIdx_map_snd,List.mem_range'] at bad
        omega
    subst r
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
    have rest := (List.perm_cons p.group).mp
      (((List.perm_middle (l₁ := l) (l₂ := r) (a := p)).map Pick.group).symm.trans order)
    have valid (q) (m : q ∈ l ++ r) :
        ∃ a, (a,q.group) ∈ rows.zipIdx (p.group+1) ∧ a[q.index]? = some q.value := by
      obtain ⟨a,ha,hq⟩ := ok q (List.perm_middle.mem_iff.mpr (.tail _ m))
      rw [List.zipIdx_cons,List.mem_cons] at ha
      rcases ha with h | h
      · have bad := rest.mem_iff.mp (List.mem_map_of_mem (f := Pick.group) m)
        rw [(Prod.mk.inj h).2] at bad
        simp [List.mem_range'] at bad
        omega
      · exact ⟨a,h,hq⟩
    obtain ⟨t,ht⟩ := ih rest valid
    have len : l.length + r.length = rows.length := by simpa using rest.length_eq
    have hi := (List.getElem?_eq_some_iff.mp hit).choose
    have pos : l.length < rows.length+1 := by omega
    refine ⟨row.length * ((rows.length+1) * t + l.length) + p.index,?_⟩
    simp only [drawFrom,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,hit,
      Nat.mul_add_div (show row.length > 0 by omega),Nat.div_eq_of_lt hi,Nat.add_zero,
      Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt pos,Nat.mod_eq_of_lt pos,ht,
      Option.pure_def]
    exact congrArg some (insert_middle l r p)

/-- Every positional selection in every group order has a ticket. -/
theorem draw_exists_iff (groups : List (List A)) (xs : List (Pick A)) :
    (∃ t, draw groups t = some xs) ↔
      (xs.map Pick.group).Perm (List.range groups.length) ∧
      ∀ p ∈ xs, ∃ row, (row,p.group) ∈ groups.zipIdx ∧ row[p.index]? = some p.value := by
  constructor
  · rintro ⟨_,hit⟩
    exact draw_spec hit
  · rintro ⟨order,ok⟩
    rw [List.range_eq_range'] at order
    exact complete order ok

private def encode : List (List A) → Nat → List (Pick A) → Nat
  | [],_,_ => 0
  | row :: rows,g,xs =>
    let pos := xs.findIdx (fun p => p.group == g)
    let i := (xs[pos]?.map Pick.index).getD 0
    let tail := encode rows (g+1) (xs.eraseIdx pos)
    row.length * ((rows.length+1) * tail + pos) + i

-- Accumulate mixed-radix digits from least to most significant.
private def pack : List (List A) → Nat → Nat → List (Pick A) → Nat → Nat → Nat
  | [],_,_,_,_,acc => acc
  | row :: rows,n,g,xs,scale,acc =>
    let pos := xs.findIdx (fun p => p.group == g)
    let i := (xs[pos]?.map Pick.index).getD 0
    let width := scale * row.length
    pack rows (n-1) (g+1) (xs.eraseIdx pos) (width*n) (acc + scale*i + width*pos)

private theorem pack_eq (groups : List (List A)) (g : Nat) (xs : List (Pick A)) (scale acc : Nat) :
    pack groups groups.length g xs scale acc = acc + scale * encode groups g xs := by
  induction groups generalizing g xs scale acc with
  | nil => simp [pack,encode]
  | cons row rows ih =>
    simp only [pack,List.length_cons,Nat.add_sub_cancel,ih,encode,Nat.mul_add,Nat.add_mul]
    ac_rfl

private def encodeFast (groups : List (List A)) (g : Nat) (xs : List (Pick A)) :=
  pack groups groups.length g xs 1 0

@[csimp] private theorem encode_fast : @encode = @encodeFast := by
  funext A groups g xs
  simp [encodeFast,pack_eq]

private theorem find_insert (xs : List (Pick A)) (x : Pick A) (pos : Nat)
    (le : pos ≤ xs.length) (fresh : x.group ∉ xs.map Pick.group) :
    (xs.insertIdx pos x).findIdx (fun p => p.group == x.group) = pos := by
  induction xs generalizing pos with
  | nil => simp at le; simp [le]
  | cons y ys ih =>
    cases pos with
    | zero => simp [List.findIdx_cons]
    | succ pos =>
      simp only [List.map_cons,List.mem_cons,not_or] at fresh
      simp [List.findIdx_cons,Ne.symm fresh.1,ih pos (by simpa using le) fresh.2]

private theorem encode_draw {groups : List (List A)} {g t : Nat} {xs : List (Pick A)}
    (hit : drawFrom groups g t = some xs) : encode groups g xs = t := by
  induction groups generalizing g t xs with
  | nil => simp [drawFrom] at hit; simp [encode,hit.1]
  | cons row rows ih =>
    rw [drawFrom] at hit
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨v,_,tail,ht,rfl⟩ := hit
    have order := (drawFrom_spec ht).1
    have len : tail.length = rows.length := by simpa using order.length_eq
    let x := Pick.mk g (t % row.length) v
    let pos := t / row.length % (rows.length+1)
    have le : pos ≤ tail.length := by
      rw [len]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have fresh : x.group ∉ tail.map Pick.group := by
      rw [order.mem_iff]
      simp [List.mem_range',x]
      omega
    rw [encode]
    have atPos := find_insert tail x pos le fresh
    simp only [x,pos] at atPos le
    simp only [atPos,List.eraseIdx_insertIdx_self,List.getElem?_insertIdx_self,le,↓reduceIte,
      Option.map_some,Option.getD_some,ih ht,Nat.div_add_mod]

theorem draw_unique {groups : List (List A)} {xs : List (Pick A)} {a b : Nat}
    (ha : draw groups a = some xs) (hb : draw groups b = some xs) : a = b :=
  (encode_draw (g := 0) ha).symm.trans (encode_draw (g := 0) hb)

/-- Recover the unique ticket. Reject edits to the recorded positions or values
that do not describe a possible draw. -/
def ticketFor [DecidableEq A] (groups : List (List A)) (xs : List (Pick A)) : Option Nat :=
  let t := encode groups 0 xs
  if draw groups t = some xs then some t else none

theorem ticketFor_iff [DecidableEq A] (groups : List (List A)) (xs : List (Pick A)) (t : Nat) :
    ticketFor groups xs = some t ↔ draw groups t = some xs := by
  constructor
  · unfold ticketFor
    dsimp only
    split <;> grind
  · intro hit
    have eq := encode_draw (g := 0) hit
    simp [ticketFor,eq,hit]

end Gamelib.Lineup
