import Gamelib.Verification.Assignment.Optimization.Minimum

namespace Gamelib.Assignment

variable {A : Type} (compatible : A → A → Bool) (cost : A → Nat)

private def touches (group : List (List A)) (row : List A) : Bool :=
  group.any fun other => other.any fun a => row.any fun b =>
    !compatible a b || !compatible b a

-- Grow a component through overlapping alternatives. The proof of optimality
-- below allows any partition and checks the combined solution independently.
private def grow : Nat → List (List A) → List (List A) → List (List A) → List (List A)
  | 0, seen, _, _ => seen
  | n+1, seen, frontier, rest =>
    let (next,away) := rest.partition (touches compatible frontier)
    if next.isEmpty then seen else grow n (next ++ seen) next away

private def stitch (p : List A → Bool) : List (List A) → List A → List A → List A
  | [], _, _ => []
  | row :: rows, xs, ys =>
    if p row then xs.take 1 ++ stitch p rows xs.tail ys
    else ys.take 1 ++ stitch p rows xs ys.tail

private theorem stitch_spec (p : List A → Bool) (rows : List (List A)) (xs ys : List A)
    (left : Picks (rows.filter p) xs) (right : Picks (rows.filter (fun r => !p r)) ys) :
    Picks rows (stitch p rows xs ys) ∧
    ((stitch p rows xs ys).map cost).sum = (xs.map cost).sum + (ys.map cost).sum := by
  induction rows generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [Picks,stitch]
  | cons row rows ih =>
    cases h : p row <;> simp [h] at left right
    · cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨ok,eq⟩ := ih xs ys left right.2
        simp [stitch,h,Picks,right.1,ok,eq]
        omega
    · cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨ok,eq⟩ := ih xs ys left.2 right
        simp [stitch,h,Picks,left.1,ok,eq,Nat.add_assoc]

private theorem partition_picks (p : List A → Bool) {rows : List (List A)} {xs : List A}
    (h : Picks rows xs) :
    ∃ l r, Picks (rows.filter p) l ∧ Picks (rows.filter (fun x => !p x)) r ∧
      l.Sublist xs ∧ r.Sublist xs ∧ (xs.map cost).sum = (l.map cost).sum + (r.map cost).sum := by
  induction rows generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[],[],by simp [Picks]⟩
    | cons => contradiction
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨l,r,hl,hr,sl,sr,eq⟩ := ih h.2
      cases e : p row
      · exact ⟨l,x::r,by simp [e,hl],by simp [e,Picks,h.1,hr],sl.cons x,sr.cons_cons x,
          by simp; omega⟩
      · exact ⟨x::l,r,by simp [e,Picks,h.1,hl],by simp [e,hr],sl.cons_cons x,sr.cons x,
          by simp; omega⟩

private def solveCost (rows : List (List A)) :=
  (minimizeWith compatible rows [] (.additive cost)).map Prod.fst

private def Bound (rows : List (List A)) : Option (List A) → Prop
  | none => ∀ ys, ¬ Valid compatible rows ys
  | some xs => Picks rows xs ∧ ∀ ys, Valid compatible rows ys →
      (xs.map cost).sum ≤ (ys.map cost).sum

private theorem solveCost_bound (rows : List (List A)) :
    Bound compatible cost rows (solveCost compatible cost rows) := by
  have h := minimizeWith_spec compatible rows [] (.additive cost) (fun _ => true)
  unfold solveCost
  cases e : minimizeWith compatible rows [] (.additive cost) (fun _ => true) <;> rw [e] at h
  · simpa [Bound] using h
  · simp [Objective.additive] at h
    exact ⟨h.1.1,fun ys v => h.2.1 ▸ h.2.2 ys v⟩

private def groups : Nat → List (List A) → Option (List A)
  | _, [] => some []
  | 0, rows => solveCost compatible cost rows
  | n+1, row :: rows => do
    let p := touches compatible (grow compatible rows.length [row] [row] rows)
    let l ← solveCost compatible cost (row :: rows.filter p)
    let r ← groups n (rows.filter fun x => !p x)
    return l.take 1 ++ stitch p rows l.tail r

private theorem split_valid (p : List A → Bool) {row : List A} {rows : List (List A)}
    {xs : List A} (v : Valid compatible (row::rows) xs) :
    ∃ l r, Valid compatible (row :: rows.filter p) l ∧
      Valid compatible (rows.filter fun x => !p x) r ∧
      (xs.map cost).sum = (l.map cost).sum + (r.map cost).sum := by
  cases xs with
  | nil => exact v.1.elim
  | cons x xs =>
    obtain ⟨l,r,hl,hr,sl,sr,eq⟩ := partition_picks cost p v.1.2
    exact ⟨x::l,r,⟨⟨v.1.1,hl⟩,v.2.sublist (sl.cons_cons x)⟩,
      ⟨hr,v.2.sublist (sr.cons x)⟩,by simp [eq,Nat.add_assoc]⟩

private theorem groups_bound (fuel : Nat) (rows : List (List A)) :
    Bound compatible cost rows (groups compatible cost fuel rows) := by
  induction fuel generalizing rows with
  | zero =>
    cases rows with
    | nil => simp [groups,Bound,Picks]
    | cons => exact solveCost_bound ..
  | succ n ih =>
    cases rows with
    | nil => simp [groups,Bound,Picks]
    | cons row rows =>
      let p := touches compatible (grow compatible rows.length [row] [row] rows)
      let left := row :: rows.filter p
      let right := rows.filter fun x => !p x
      have lb := solveCost_bound compatible cost left
      have rb := ih right
      rw [groups]
      change Bound compatible cost (row::rows) ((solveCost compatible cost left).bind
        fun l => (groups compatible cost n right).bind fun r => some (l.take 1 ++ stitch p rows l.tail r))
      cases hl : solveCost compatible cost left <;> rw [hl] at lb
      · intro xs v
        obtain ⟨l,_,vl,_⟩ := split_valid compatible cost p v
        exact lb l vl
      rename_i l
      cases hr : groups compatible cost n right <;> rw [hr] at rb
      · intro xs v
        obtain ⟨_,r,_,vr,_⟩ := split_valid compatible cost p v
        exact rb r vr
      rename_i r
      cases l with
      | nil => exact lb.1.elim
      | cons x l =>
        obtain ⟨picked,sum⟩ := stitch_spec cost p rows l r lb.1.2 rb.1
        refine ⟨⟨lb.1.1,picked⟩,?_⟩
        intro xs v
        obtain ⟨a,b,va,vb,eq⟩ := split_valid compatible cost p v
        have le := Nat.add_le_add (lb.2 a va) (rb.2 b vb)
        simpa [eq,sum,Nat.add_assoc] using le

/-- Minimize additive cost by solving connected groups of rows independently.
Recheck every pair in the original order before accepting the merged picks. -/
def minimizeComponents (rows : List (List A)) : Option (List A × Nat) := do
  let xs ← groups compatible cost rows.length rows
  if xs.Pairwise (fun a b => compatible a b) then some (xs,(xs.map cost).sum)
  else minimizeWith compatible rows [] (.additive cost)

theorem minimizeComponents_spec (rows : List (List A)) :
    match minimizeComponents compatible cost rows with
    | none => ∀ xs, ¬ Valid compatible rows xs
    | some (xs,total) => Valid compatible rows xs ∧ total = (xs.map cost).sum ∧
        ∀ ys, Valid compatible rows ys → total ≤ (ys.map cost).sum := by
  have bound := groups_bound compatible cost rows.length rows
  unfold minimizeComponents
  cases h : groups compatible cost rows.length rows <;> rw [h] at bound
  · exact bound
  rename_i xs
  simp only [bind,Option.bind]
  by_cases ok : xs.Pairwise (fun a b => compatible a b)
  · simp [ok,Valid,bound.1]
    exact fun ys pick pair => bound.2 ys ⟨pick,pair⟩
  · have spec := minimizeWith_spec compatible rows [] (.additive cost) (fun _ => true)
    cases e : minimizeWith compatible rows [] (.additive cost) (fun _ => true) <;>
      rw [e] at spec <;> simpa [ok,e,Objective.additive] using spec

end Gamelib.Assignment
