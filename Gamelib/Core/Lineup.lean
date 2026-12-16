import Gamelib.Core.Foundation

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

private def drawFrom : List (List A) → Nat → Nat → Option (List (Pick A))
  | [],_,t => if t == 0 then some [] else none
  | row :: rows,g,t => do
    let i := t % row.length
    let v ← row[i]?
    let q := t / row.length
    let n := rows.length + 1
    let tail ← drawFrom rows (g+1) (q / n)
    return tail.insertIdx (q % n) ⟨g,i,v⟩

/-- Pick one entry per group and shuffle them from a single bounded ticket. -/
def draw (groups : List (List A)) (ticket : Nat) :=
  drawFrom groups 0 ticket

private theorem drawFrom_iff (groups : List (List A)) (g t : Nat) :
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

private theorem spec {groups : List (List A)} {g t : Nat} {xs : List (Pick A)}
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
  exact spec hit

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
    have order := (spec ht).1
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

section Schedule

variable {K : Type} [DecidableEq K]

/-- Assign all picks to distinct keys in the supplied order. -/
def schedule (groups : List (List A)) (slots : List K) (ticket : Nat) :
    Option (List (K × Pick A)) :=
  if slots.length = groups.length ∧ slots.Nodup then
    (draw groups ticket).map slots.zip
  else none

theorem schedule_iff (groups : List (List A)) (slots : List K) (ticket : Nat)
    (log : List (K × Pick A)) :
    schedule groups slots ticket = some log ↔
      slots.Nodup ∧ log.map Prod.fst = slots ∧ draw groups ticket = some (log.map Prod.snd) := by
  constructor
  · intro hit
    unfold schedule at hit
    split at hit
    · rename_i valid
      obtain ⟨xs,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
      have len : slots.length = xs.length := by
        rw [valid.1]
        simpa using (draw_spec ok).1.length_eq.symm
      exact ⟨valid.2,List.map_fst_zip (Nat.le_of_eq len),
        by rw [List.map_snd_zip (Nat.le_of_eq len.symm),ok]⟩
    · contradiction
  · rintro ⟨nd,keys,ok⟩
    have len : slots.length = groups.length := by
      rw [← keys]
      simpa using (draw_spec ok).1.length_eq
    rw [schedule,ite_eq_left ⟨len,nd⟩,ok,Option.map_some]
    exact congrArg some (List.zip_of_prod keys rfl).symm

/-- Check the recorded slot order as well as each group's index and value. -/
def ticketForSchedule [DecidableEq A] (groups : List (List A)) (slots : List K)
    (log : List (K × Pick A)) : Option Nat :=
  if slots.Nodup ∧ log.map Prod.fst = slots then ticketFor groups (log.map Prod.snd)
  else none

theorem ticketForSchedule_iff [DecidableEq A] (groups : List (List A)) (slots : List K)
    (log : List (K × Pick A)) (t : Nat) :
    ticketForSchedule groups slots log = some t ↔ schedule groups slots t = some log := by
  rw [schedule_iff,ticketForSchedule]
  split <;> simp [ticketFor_iff] <;> grind

inductive ScheduleIssue (K : Type) where
  | slotCount (expected actual : Nat)
  | duplicate (key : K)
  | emptyGroup (index : Nat)
  | invalidTicket (ticket exclusiveLimit : Nat)
  deriving Repr, DecidableEq

private def duplicate : List K → Option K
  | [] => none
  | x :: xs => if x ∈ xs then some x else duplicate xs

private theorem duplicate_none (slots : List K) : duplicate slots = none ↔ slots.Nodup := by
  induction slots with
  | nil => simp [duplicate]
  | cons x xs ih => by_cases h : x ∈ xs <;> simp [duplicate,h,ih]

/-- Report the first problem in the order of the constructors above. -/
def scheduleIssue (groups : List (List A)) (slots : List K) (t : Nat) :
    Option (ScheduleIssue K) :=
  if slots.length ≠ groups.length then some (.slotCount groups.length slots.length)
  else match duplicate slots with
  | some k => some (.duplicate k)
  | none =>
    let limit := count groups
    if limit = 0 then some (.emptyGroup (groups.findIdx List.isEmpty))
    else if limit ≤ t then some (.invalidTicket t limit)
    else none

theorem scheduleIssue_none_iff (groups : List (List A)) (slots : List K) (t : Nat) :
    scheduleIssue groups slots t = none ↔ (schedule groups slots t).isSome := by
  by_cases len : slots.length = groups.length
  · by_cases nd : slots.Nodup
    · simp [scheduleIssue,schedule,len,nd,(duplicate_none slots).mpr nd,draw_iff]
      split <;> simp_all
    · obtain ⟨k,h⟩ := Option.ne_none_iff_exists'.mp (mt (duplicate_none slots).mp nd)
      simp [scheduleIssue,schedule,len,nd,h]
  · simp [scheduleIssue,schedule,len]

private theorem duplicate_count {slots : List K} {k : K} (hit : duplicate slots = some k) :
    2 ≤ slots.count k := by
  induction slots with
  | nil => contradiction
  | cons x xs ih =>
    rw [duplicate] at hit
    split at hit
    · rename_i mem
      cases hit
      have := List.count_pos_iff.mpr mem
      simp
      omega
    · have := ih hit
      rw [List.count_cons]
      omega

omit [DecidableEq K] in
theorem count_zero_iff (groups : List (List A)) :
    count groups = 0 ↔ ∃ row ∈ groups, row.isEmpty = true := by
  induction groups with
  | nil => simp [count]
  | cons row rows ih => simp [count,Nat.mul_eq_zero,ih,or_comm]

theorem scheduleIssue_spec {groups : List (List A)} {slots : List K} {t : Nat}
    {issue : ScheduleIssue K} (hit : scheduleIssue groups slots t = some issue) :
    match issue with
    | .slotCount expected actual =>
      expected = groups.length ∧ actual = slots.length ∧ actual ≠ expected
    | .duplicate key => 2 ≤ slots.count key
    | .emptyGroup i => groups[i]? = some [] ∧ ∀ j < i, groups[j]? ≠ some []
    | .invalidTicket value limit => value = t ∧ limit = count groups ∧ 0 < limit ∧ limit ≤ value := by
  unfold scheduleIssue at hit
  split at hit
  · cases hit
    exact ⟨rfl,rfl,by assumption⟩
  split at hit
  · rename_i k dup
    cases hit
    exact duplicate_count dup
  dsimp only at hit
  split at hit
  · rename_i empty
    cases hit
    have lt := List.findIdx_lt_length.mpr ((count_zero_iff groups).mp empty)
    have info := (List.findIdx_eq lt).mp rfl
    constructor
    · rw [List.getElem?_eq_getElem lt]
      simpa using info.1
    · intro j before
      rw [List.getElem?_eq_getElem (Nat.lt_trans before lt)]
      simpa using info.2 j before
  split at hit
  · cases hit
    exact ⟨rfl,rfl,by omega,by assumption⟩
  · contradiction

end Schedule

private theorem add_sums (xs : List Nat) (f h : Nat → Nat) :
    (xs.map (fun x => f x + h x)).sum = (xs.map f).sum + (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem blocks (n k : Nat) (f : Nat → Bool) :
    (List.range (n*k)).countP f =
      ((List.range k).map fun i => (List.range n).countP (fun t => f (k*t+i))).sum := by
  induction n with
  | zero =>
    simp
    induction k with
    | zero => rfl
    | succ k step =>
      rw [List.range_succ,List.map_append,List.sum_append,← step]
      rfl
  | succ n ih =>
    rw [Nat.succ_mul,List.range_add,List.countP_append,ih,List.countP_map]
    simp only [List.range_succ (n := n),List.countP_append,List.countP_singleton]
    rw [add_sums]
    congr 1
    rw [Nat.mul_comm n k]
    generalize List.range k = xs
    induction xs with
    | nil => rfl
    | cons x xs step => rw [List.countP_cons,step,List.map_cons,List.sum_cons,Nat.add_comm]; rfl

private theorem sum_special (n slot a b : Nat) (lt : slot < n+1) :
    ((List.range (n+1)).map fun i => if slot = i then a else b).sum = a + n*b := by
  induction n generalizing slot with
  | zero =>
    have : slot = 0 := by omega
    simp [this]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    cases slot with
    | zero =>
      simp only [Function.comp_def,Nat.zero_ne_add_one,↓reduceIte]
      have same (m : Nat) : ((List.range m).map fun _ => b).sum = m*b := by
        induction m with
        | zero => simp
        | succ m step => rw [List.range_succ,List.map_append,List.sum_append,step,Nat.succ_mul]; simp
      rw [same]
    | succ slot =>
      simp only [Function.comp_def,Nat.succ_ne_zero,Nat.succ.injEq,↓reduceIte]
      rw [ih slot (by omega),Nat.succ_mul]
      omega

variable (test : A → Bool)

-- Track group count, ticket count and matching tickets in one pass.
private def tally : List (List A) → Nat × Nat × Nat
  | [] => (0,1,0)
  | row :: rows =>
    let (n,total,hits) := tally rows
    (n+1,total * (n+1) * row.length,total * row.countP test + n * hits * row.length)

/-- Number of tickets that place a matching value in any one fixed valid slot. -/
def slotCount (groups : List (List A)) := (tally test groups).2.2

private theorem tally_eq (groups : List (List A)) :
    tally test groups = (groups.length,count groups,slotCount test groups) := by
  induction groups with
  | nil => rfl
  | cons row rows ih =>
    unfold slotCount
    rw [tally,ih]
    rfl

private theorem slotCount_cons (row : List A) (rows : List (List A)) :
    slotCount test (row :: rows) =
      count rows * row.countP test + rows.length * slotCount test rows * row.length := by
  rw [slotCount,tally,tally_eq]

private theorem row_sum (row : List A) (a b : Nat) :
    ((List.range row.length).map fun i =>
      (if row[i]?.any test then a else 0) + b).sum = a * row.countP test + b * row.length := by
  induction row with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.any_some]
    rw [ih,List.countP_cons,Nat.mul_succ]
    by_cases h : test x <;> simp [h,Nat.mul_add] <;> omega

private def matchAt (groups : List (List A)) (g slot t : Nat) : Bool :=
  ((drawFrom groups g t).bind fun xs => xs[slot]?).any fun p => test p.value

private theorem matchAt_insert (row : List A) (rows : List (List A)) (g slot : Nat)
    {i pos : Nat} (idx : i < row.length) (posLt : pos < rows.length+1)
    (t) (ht : t ∈ List.range (count rows)) :
    matchAt test (row :: rows) g slot (row.length * ((rows.length+1)*t+pos)+i) =
      if slot = pos then row[i]?.any test
      else matchAt test rows (g+1) (if slot < pos then slot else slot-1) t := by
  obtain ⟨tail,hit⟩ := Option.isSome_iff_exists.mp
    ((drawFrom_iff rows (g+1) t).mpr (List.mem_range.mp ht))
  have len : tail.length = rows.length := by simpa using (spec hit).1.length_eq
  simp only [matchAt,drawFrom,Nat.mul_add_mod,Nat.mod_eq_of_lt idx,
    Nat.mul_add_div (show row.length > 0 by omega),Nat.div_eq_of_lt idx,Nat.add_zero,
    Nat.mul_add_div (Nat.succ_pos _),Nat.div_eq_of_lt posLt,Nat.mod_eq_of_lt posLt,hit]
  rw [List.getElem?_eq_getElem idx]
  change ((tail.insertIdx pos ⟨g,i,row[i]⟩)[slot]?).any _ = _
  rw [List.getElem?_insertIdx]
  split <;> split <;> try rfl
  all_goals first | omega | (rw [ite_eq_left (by omega)]; rfl)

private theorem frequencies (groups : List (List A)) (g slot : Nat)
    (lt : slot < groups.length) :
    (List.range (count groups)).countP (matchAt test groups g slot) = slotCount test groups := by
  induction groups generalizing g slot with
  | nil => simp at lt
  | cons row rows ih =>
    rw [List.length_cons] at lt
    rw [count,blocks,slotCount_cons,← row_sum]
    congr 1
    apply List.map_congr_left
    intro i hi
    have idx := List.mem_range.mp hi
    rw [blocks,← sum_special rows.length slot _ _ lt]
    congr 1
    apply List.map_congr_left
    intro pos hp
    have posLt := List.mem_range.mp hp
    have reduce := matchAt_insert test row rows g slot idx posLt
    by_cases same : slot = pos
    · subst slot
      have eq := List.countP_congr (l := List.range (count rows))
        (p := fun t => matchAt test (row :: rows) g pos (row.length * ((rows.length+1)*t+pos)+i))
        (q := fun _ => row[i]?.any test) (fun t h => by rw [reduce t h,ite_eq_left rfl])
      rw [eq]
      by_cases yes : row[i]?.any test <;> simp [yes]
    · rw [ite_eq_right same,← ih (g+1) (if slot < pos then slot else slot-1) (by split <;> omega)]
      apply List.countP_congr
      intro t ht
      rw [reduce t ht,ite_eq_right same]

theorem slotCount_eq (groups : List (List A)) (slot : Nat) (lt : slot < groups.length) :
    slotCount test groups =
      (List.range (count groups)).countP fun t =>
        ((draw groups t).bind fun xs => xs[slot]?).any fun p => test p.value :=
  (frequencies test groups 0 slot lt).symm

/-- Exact probability for a zero-based slot under uniform tickets. An invalid
slot or a group with no entries has no probability. -/
def slotProbability (groups : List (List A)) (slot : Nat) : Option Rat :=
  let (n,total,hits) := tally test groups
  if slot < n ∧ 0 < total then some ((hits : Rat) / total) else none

theorem slotProbability_eq (groups : List (List A)) (slot : Nat) :
    slotProbability test groups slot =
      if slot < groups.length ∧ 0 < count groups then
        let hits := (List.range (count groups)).countP fun t =>
          ((draw groups t).bind fun xs => xs[slot]?).any fun p => test p.value
        some ((hits : Rat) / count groups)
      else none := by
  rw [slotProbability,tally_eq]
  dsimp only
  split
  · rename_i ok
    rw [slotCount_eq test groups slot ok.1]
  · rfl


private theorem sum_pair (n a b x y z : Nat) (ha : a < n+1) (hb : b < n+1) (ne : a ≠ b) :
    ((List.range (n+1)).map fun i => if a = i then x else if b = i then y else z).sum =
      x + (y + (n-1)*z) := by
  have eq : (fun i => (if a = i then x else if b = i then y else z) + z) =
      (fun i => (if a = i then x else z) + (if b = i then y else z)) := by
    funext i
    split <;> split <;> grind
  have h := congrArg (fun f => ((List.range (n+1)).map f).sum) eq
  rw [add_sums,add_sums,sum_special n a x z ha,sum_special n b y z hb] at h
  have constant := sum_special n a z z ha
  simp only [ite_self] at constant
  have step : n*z = (n-1)*z + z := by
    rw [← Nat.succ_mul,show (n - 1).succ = n by omega]
  omega

variable (other : A → Bool)

private theorem row_pair (row : List A) (x y z : Nat) :
    ((List.range row.length).map fun i =>
      (if row[i]?.any test then x else 0) + ((if row[i]?.any other then y else 0) + z)).sum =
      x * row.countP test + (y * row.countP other + z * row.length) := by
  rw [add_sums,row_sum]
  have first := row_sum test row x 0
  simp only [Nat.add_zero,Nat.zero_mul] at first
  rw [first]

private structure Counts where
  size : Nat
  total : Nat
  first : Nat
  second : Nat
  both : Nat

private def pairs : List (List A) → Counts
  | [] => ⟨0,1,0,0,0⟩
  | row :: rows =>
    let c := pairs rows
    let a := row.countP test
    let b := row.countP other
    ⟨c.size+1,c.total*(c.size+1)*row.length,
      c.total*a + c.size*c.first*row.length,c.total*b + c.size*c.second*row.length,
      c.second*a + (c.first*b + (c.size-1)*c.both*row.length)⟩

/-- Number of tickets matching both predicates at two distinct valid slots. -/
def pairCount (groups : List (List A)) := (pairs test other groups).both

private theorem pairs_eq (groups : List (List A)) :
    pairs test other groups = ⟨groups.length,count groups,slotCount test groups,
      slotCount other groups,pairCount test other groups⟩ := by
  induction groups with
  | nil => rfl
  | cons row rows ih =>
    unfold pairCount
    rw [pairs,ih,slotCount_cons,slotCount_cons]
    rfl

private theorem pairCount_cons (row : List A) (rows : List (List A)) :
    pairCount test other (row :: rows) =
      slotCount other rows * row.countP test + (slotCount test rows * row.countP other +
        (rows.length-1) * pairCount test other rows * row.length) := by
  rw [pairCount,pairs,pairs_eq]

private theorem pairFrequencies (groups : List (List A)) (g a b : Nat)
    (ha : a < groups.length) (hb : b < groups.length) (ne : a ≠ b) :
    (List.range (count groups)).countP (fun t =>
      matchAt test groups g a t && matchAt other groups g b t) = pairCount test other groups := by
  induction groups generalizing g a b with
  | nil => simp at ha
  | cons row rows ih =>
    rw [List.length_cons] at ha hb
    rw [count,blocks,pairCount_cons,← row_pair]
    congr 1
    apply List.map_congr_left
    intro i hi
    have idx := List.mem_range.mp hi
    rw [blocks,← sum_pair rows.length a b _ _ _ ha hb ne]
    congr 1
    apply List.map_congr_left
    intro pos hp
    have posLt := List.mem_range.mp hp
    let shift := fun j : Nat => if j < pos then j else j-1
    have bound (j : Nat) (lt : j < rows.length+1) (diff : j ≠ pos) : shift j < rows.length := by
      unfold shift
      split <;> omega
    have reduce (p : A → Bool) (s : Nat) := matchAt_insert p row rows g s idx posLt
    rw [List.countP_congr (q := fun t =>
      (if a = pos then row[i]?.any test else matchAt test rows (g+1) (shift a) t) &&
      (if b = pos then row[i]?.any other else matchAt other rows (g+1) (shift b) t))
      (fun t h => by rw [reduce test a t h,reduce other b t h])]
    by_cases first : a = pos
    · have second : b ≠ pos := by omega
      by_cases hit : row[i]?.any test <;>
        simp [first,second,hit,frequencies other rows (g+1) (shift b) (bound b hb second)]
    by_cases second : b = pos
    · by_cases hit : row[i]?.any other <;>
        simp [first,second,hit,frequencies test rows (g+1) (shift a) (bound a ha first)]
    have diff : shift a ≠ shift b := by unfold shift; split <;> split <;> omega
    simp only [first,second,↓reduceIte]
    exact ih (g+1) _ _ (bound a ha first) (bound b hb second) diff

/-- Test a value at a zero-based slot of a recorded ticket. -/
def matchesSlot (groups : List (List A)) (slot ticket : Nat) : Bool :=
  ((draw groups ticket).bind fun xs => xs[slot]?).any fun p => test p.value

theorem pairCount_eq (groups : List (List A)) (a b : Nat)
    (ha : a < groups.length) (hb : b < groups.length) (ne : a ≠ b) :
    pairCount test other groups = (List.range (count groups)).countP (fun t =>
      matchesSlot test groups a t && matchesSlot other groups b t) :=
  (pairFrequencies test other groups 0 a b ha hb ne).symm

/-- Probability of the second predicate at the target slot given the first
predicate at the observed slot. Invalid slots or impossible evidence give none. -/
def conditionalProbability (groups : List (List A)) (observed target : Nat) : Option Rat :=
  let c := pairs test other groups
  if observed < c.size ∧ target < c.size ∧ 0 < c.first then
    let hits := if observed = target then slotCount (fun v => test v && other v) groups else c.both
    some ((hits : Rat) / c.first)
  else none

theorem conditionalProbability_eq (groups : List (List A)) (a b : Nat) :
    conditionalProbability test other groups a b =
      let tickets := List.range (count groups)
      let evidence := tickets.countP (matchesSlot test groups a)
      if a < groups.length ∧ b < groups.length ∧ 0 < evidence then
        let hits := tickets.countP fun t => matchesSlot test groups a t && matchesSlot other groups b t
        some ((hits : Rat) / evidence)
      else none := by
  rw [conditionalProbability,pairs_eq]
  dsimp only
  by_cases ha : a < groups.length
  · have first : slotCount test groups =
        (List.range (count groups)).countP (matchesSlot test groups a) :=
      slotCount_eq test groups a ha
    rw [first]
    split
    · rename_i ok
      by_cases same : a = b
      · subst b
        rw [ite_eq_left rfl,slotCount_eq _ groups a ha]
        have eq (t : Nat) :
            ((draw groups t).bind fun xs => xs[a]?).any (fun p => test p.value && other p.value) =
              (matchesSlot test groups a t && matchesSlot other groups a t) := by
          unfold matchesSlot
          cases (draw groups t).bind (fun xs => xs[a]?) <;> rfl
        simp only [eq]
      · rw [ite_eq_right same,pairCount_eq test other groups a b ha ok.2.1 same]
    · rfl
  · simp [ha]

end Gamelib.Lineup
