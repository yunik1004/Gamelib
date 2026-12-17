import Gamelib.Core.Foundation.Types
import Gamelib.Core.Grouping.Distinct
import Gamelib.Verification.Assignment.Optimization.Feasibility

namespace Gamelib.Assignment

variable {A : Type} (rules : List (CountRule A))

private def totals (xs : List A) := rules.map fun r => xs.countP r.test

private def matchesFor (x : A) := rules.map fun r => r.test x

private def extendCounts (hits : List Bool) (ns : List Nat) :=
  List.zipWith (fun hit n => if hit then n + 1 else n) hits ns

private theorem extendCounts_eq (x : A) (xs : List A) :
    extendCounts (matchesFor rules x) (totals rules xs) = totals rules (x :: xs) := by
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    simp only [extendCounts,matchesFor,totals,List.map_cons,List.zipWith_cons_cons,List.countP_cons] at *
    split <;> simp_all

private def extendRow (row : List A) (suffixes : List (List Nat × List A)) :=
  row.flatMap fun x =>
    let hits := matchesFor rules x
    suffixes.map fun s => (extendCounts hits s.1,x :: s.2)

/-- One selection per reachable vector of counts. Vector entries follow rule
order and the selected candidates follow row order. No compatibility checks. -/
def countProfiles : List (List A) → List (List Nat × List A)
  | [] => [(totals rules [],[])]
  | row :: rows =>
    if row.isEmpty then [] else
    distinctFirstBy Prod.fst (extendRow rules row (countProfiles rows))

theorem countProfiles_nodup (rows : List (List A)) :
    ((countProfiles rules rows).map Prod.fst).Nodup := by
  cases rows with
  | nil => simp [countProfiles]
  | cons =>
    rw [countProfiles]
    split
    · simp
    · exact distinctFirstBy_nodup _ _

/-- Each representative chooses one candidate per row. Every possible
selection has a representative with the same counts. -/
theorem countProfiles_spec (rows : List (List A)) :
    (∀ s ∈ countProfiles rules rows,
      Picks rows s.2 ∧ s.1 = rules.map fun r => s.2.countP r.test) ∧
    ∀ xs, Picks rows xs →
      (rules.map fun r => xs.countP r.test) ∈ (countProfiles rules rows).map Prod.fst := by
  induction rows with
  | nil =>
    constructor
    · simp [countProfiles,totals,Picks]
    · intro xs picks
      cases xs <;> simp_all [countProfiles,totals,Picks]
  | cons row rows ih =>
    rw [countProfiles]
    split
    · rename_i empty
      rw [List.isEmpty_iff.mp empty]
      refine ⟨by simp,fun xs picks => ?_⟩
      cases xs <;> simp [Picks] at picks
    unfold extendRow
    constructor
    · intro s mem
      obtain ⟨x,hx,more⟩ := List.mem_flatMap.mp (distinctFirstBy_subset _ _ mem)
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp more
      obtain ⟨ok,eq⟩ := ih.1 t ht
      exact ⟨⟨hx,ok⟩,eq ▸ extendCounts_eq rules x t.2⟩
    · intro xs picks
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨hx,rest⟩ := picks
        obtain ⟨t,ht,eq⟩ := List.mem_map.mp (ih.2 xs rest)
        apply distinctFirstBy_cover
        exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,
          congrArg (extendCounts (matchesFor rules x)) eq |>.trans (extendCounts_eq rules x xs)⟩

section Compatibility
variable (compatible : A → A → Bool)

-- Two suffixes are interchangeable only if they admit the same candidates
-- in every earlier row. The relation can be asymmetric.
private def signature (earlier : List A) (s : List Nat × List A) :=
  (s.1,earlier.map fun x => s.2.all (compatible x))

private def suffixProfiles : List (List A) → List A → List (List Nat × List A)
  | [], _ => [(totals rules [],[])]
  | row :: rows, earlier =>
    let suffixes := suffixProfiles rows (row ++ earlier)
    distinctFirstBy (signature compatible earlier) (row.flatMap fun x =>
      let hits := matchesFor rules x
      (suffixes.filter fun s => s.2.all (compatible x)).map fun s =>
        (extendCounts hits s.1,x :: s.2))

private theorem suffixProfiles_spec (rows : List (List A)) (earlier : List A) :
    (∀ s ∈ suffixProfiles rules compatible rows earlier,
      Valid compatible rows s.2 ∧ s.1 = totals rules s.2) ∧
    ∀ xs, Valid compatible rows xs →
      signature compatible earlier (totals rules xs,xs) ∈
        (suffixProfiles rules compatible rows earlier).map (signature compatible earlier) := by
  induction rows generalizing earlier with
  | nil =>
    constructor
    · simp [suffixProfiles,Valid,Picks]
    · intro xs ok
      cases xs <;> simp_all [suffixProfiles,Valid,Picks]
  | cons row rows ih =>
    specialize ih (row ++ earlier)
    rw [suffixProfiles]
    constructor
    · intro s mem
      obtain ⟨x,hx,more⟩ := List.mem_flatMap.mp (distinctFirstBy_subset _ _ mem)
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp more
      obtain ⟨inside,passes⟩ := List.mem_filter.mp ht
      obtain ⟨⟨picks,pairs⟩,eq⟩ := ih.1 t inside
      exact ⟨⟨⟨hx,picks⟩,List.pairwise_cons.mpr ⟨List.all_eq_true.mp passes,pairs⟩⟩,
        eq ▸ extendCounts_eq rules x t.2⟩
    · intro xs ok
      cases xs with
      | nil => exact False.elim (by cases ok.1)
      | cons x xs =>
        obtain ⟨⟨hx,picks⟩,pairs⟩ := ok
        obtain ⟨passes,tail⟩ := List.pairwise_cons.mp pairs
        obtain ⟨t,ht,eq⟩ := List.mem_map.mp (ih.2 xs ⟨picks,tail⟩)
        simp only [signature,Prod.mk.injEq,List.map_inj_left] at eq
        have allowed : t.2.all (compatible x) := by
          rw [eq.2 x (List.mem_append_left _ hx)]
          exact List.all_eq_true.mpr passes
        apply distinctFirstBy_cover
        refine List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨x,hx,
          List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,allowed⟩,rfl⟩⟩,?_⟩
        simp only [signature,Prod.mk.injEq,List.map_inj_left]
        refine ⟨(congrArg (extendCounts (matchesFor rules x)) eq.1).trans
          (extendCounts_eq rules x xs),fun y hy => ?_⟩
        rw [List.all_cons,List.all_cons,eq.2 y (List.mem_append_right _ hy)]

-- Each flag records whether one earlier candidate fits the whole suffix.
-- Keep flags in row order so repeated and function-valued candidates work.
private abbrev Cached (A : Type) := List Bool × List Nat × List A

private def decorate (earlier : List A) (s : List Nat × List A) : Cached A :=
  ((signature compatible earlier s).2,s)

private def cacheKey (s : Cached A) := (s.2.1,s.1)

private def extendCachedRow (row earlier : List A) (suffixes : List (Cached A)) :=
  row.zipIdx.flatMap fun (x,i) =>
    let hits := matchesFor rules x
    let allowed := earlier.map fun y => compatible y x
    (suffixes.filter fun s => s.1[i]?.getD false).map fun s =>
      (List.zipWith (· && ·) allowed (s.1.drop row.length),
       extendCounts hits s.2.1,x :: s.2.2)

private def cachedProfiles : List (List A) → List A → List (Cached A)
  | [], earlier => [(earlier.map (fun _ => true),totals rules [],[])]
  | row :: rows, earlier =>
    distinctFirstBy cacheKey
      (extendCachedRow rules compatible row earlier (cachedProfiles rows (row ++ earlier)))

private theorem flag_at (row earlier : List A) (s : List Nat × List A) (x : A) (i : Nat)
    (mem : (x,i) ∈ row.zipIdx) :
    ((decorate compatible (row ++ earlier) s).1[i]?).getD false = s.2.all (compatible x) := by
  have h : row[i]? = some x := List.mem_zipIdx_iff_getElem?.mp mem
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  simp only [decorate,signature,List.getElem?_map,List.getElem?_append_left lt,h]
  rfl

private theorem flatMap_zip {B : Type} {row : List A} {f : A × Nat → List B} {g : A → List B}
    (h : ∀ x i, (x,i) ∈ row.zipIdx → f (x,i) = g x) :
    row.zipIdx.flatMap f = row.flatMap g := by
  have eq : row.zipIdx.map f = row.zipIdx.map (g ∘ Prod.fst) :=
    List.map_congr_left fun (x,i) => h x i
  rw [List.flatMap_def,eq,← List.map_map,List.zipIdx_map_fst,List.flatMap_def]

private theorem cachedProfiles_eq (rows : List (List A)) (earlier : List A) :
    cachedProfiles rules compatible rows earlier =
      (suffixProfiles rules compatible rows earlier).map (decorate compatible earlier) := by
  induction rows generalizing earlier with
  | nil => rfl
  | cons row rows ih =>
    have mapped (xs : List (List Nat × List A)) :
        (distinctFirstBy (signature compatible earlier) xs).map (decorate compatible earlier) =
        distinctFirstBy cacheKey (xs.map (decorate compatible earlier)) :=
      (distinctFirstBy_map cacheKey (decorate compatible earlier) xs).symm
    rw [cachedProfiles,ih,suffixProfiles,mapped,List.map_flatMap,extendCachedRow]
    congr 1
    apply flatMap_zip
    intro x i mem
    dsimp only
    rw [List.filter_map,List.map_map,List.map_map]
    have test : (fun s : Cached A => s.1[i]?.getD false) ∘ decorate compatible (row ++ earlier) =
        (fun s => s.2.all (compatible x)) :=
      funext fun s => flag_at compatible row earlier s x i mem
    rw [test]
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply,decorate,signature,List.map_append]
    rw [List.drop_left' (List.length_map ..),List.zipWith_map,List.zipWith_self]
    simp only [List.all_cons]

/-- One selection per reachable count vector, testing every earlier choice
against every later one. The selected values need no equality instance. -/
def compatibleCountProfiles (rows : List (List A)) :=
  if rows.any List.isEmpty then [] else (cachedProfiles rules compatible rows []).map Prod.snd

private theorem compatibleCountProfiles_eq (rows : List (List A)) :
    compatibleCountProfiles rules compatible rows = suffixProfiles rules compatible rows [] := by
  unfold compatibleCountProfiles
  split
  · rename_i empty
    cases eq : suffixProfiles rules compatible rows [] with
    | nil => rfl
    | cons p ps =>
      have ok := ((suffixProfiles_spec rules compatible rows []).1 p (by simp [eq])).1
      simp [valid_nonempty compatible ok] at empty
  · simp [cachedProfiles_eq,Function.comp_def,decorate]

theorem compatibleCountProfiles_nodup (rows : List (List A)) :
    ((compatibleCountProfiles rules compatible rows).map Prod.fst).Nodup := by
  have unique : ((suffixProfiles rules compatible rows []).map (signature compatible [])).Nodup := by
    cases rows with
    | nil => simp [suffixProfiles]
    | cons => rw [suffixProfiles]; exact distinctFirstBy_nodup _ _
  simpa [List.Nodup,List.pairwise_map,signature,compatibleCountProfiles_eq] using unique

theorem compatibleCountProfiles_spec (rows : List (List A)) :
    (∀ s ∈ compatibleCountProfiles rules compatible rows,
      Valid compatible rows s.2 ∧ s.1 = rules.map fun r => s.2.countP r.test) ∧
    ∀ xs, Valid compatible rows xs →
      (rules.map fun r => xs.countP r.test) ∈
        (compatibleCountProfiles rules compatible rows).map Prod.fst := by
  rw [compatibleCountProfiles_eq]
  have spec := suffixProfiles_spec rules compatible rows []
  refine ⟨spec.1,fun xs ok => ?_⟩
  obtain ⟨s,h,eq⟩ := List.mem_map.mp (spec.2 xs ok)
  exact List.mem_map.mpr ⟨s,h,congrArg Prod.fst eq⟩

end Compatibility

private def within (ns : List Nat) :=
  (List.zipWith (fun r n => decide (r.count.contains n)) rules ns).all id

private theorem within_iff (xs : List A) :
    within rules (totals rules xs) ↔ ∀ r ∈ rules, r.accepts xs := by
  induction rules with
  | nil => simp [within,totals]
  | cons r rs ih =>
    simp only [within,totals,List.map_cons,List.zipWith_cons_cons,List.all_cons,
      Bool.and_eq_true,id_eq,List.forall_mem_cons] at *
    exact and_congr Iff.rfl ih

/-- Each side holds one example if that verdict is possible. Both are
absent exactly when no selection meets all required counts. -/
structure CountAudit (A : Type) where
  pass : Option (List A)
  fail : Option (List A)
  deriving Repr

namespace CountRule
variable (target : CountRule A) (rows : List (List A))

-- Only the premises constrain partial selections. Keep both target verdicts.
private def room (remaining : Nat) (ns : List Nat) :=
  (List.zipWith (fun r n => n ≤ r.count.last && r.count.first ≤ n + remaining) rules ns).all id

private theorem room_step (k : Nat) (x : A) (ns : List Nat)
    (ok : room rules k (extendCounts (matchesFor rules x) ns)) :
    room rules (k+1) ns := by
  induction rules generalizing ns with
  | nil => simp [room]
  | cons r rs ih =>
    cases ns with
    | nil => simp [room]
    | cons n ns =>
      simp only [room,extendCounts,matchesFor,List.map_cons,List.zipWith_cons_cons,
        List.all_cons,Bool.and_eq_true,id_eq,decide_eq_true_eq] at ok ⊢
      have step (m : Nat) (lo : n ≤ m) (hi : m ≤ n + 1)
          (h : m ≤ r.count.last ∧ r.count.first ≤ m + k) :
          n ≤ r.count.last ∧ r.count.first ≤ n + (k + 1) := by omega
      exact ⟨step _ (by split <;> simp) (by split <;> simp) ok.1,ih _ ok.2⟩

private def viable (k : Nat) (ns : List Nat) := room rules k ns.tail

private theorem viable_step (k : Nat) (x : A) (ns : List Nat)
    (ok : viable rules k (extendCounts (matchesFor (target :: rules) x) ns)) :
    viable rules (k+1) ns := by
  cases ns with
  | nil => simp [viable,room]
  | cons n ns => exact room_step rules k x ns ok

private theorem prune_map {S T : Type} (xs : List S) (f : S → T) (p : S → Bool)
    (q : T → Bool) (ok : ∀ s, q (f s) → p s) :
    ((xs.filter p).map f).filter q = (xs.map f).filter q := by
  rw [List.filter_map,List.filter_map,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro s _
  simp
  exact ok s

private def bounded : List (List A) → Nat → List (List Nat × List A)
  | [], k => [(totals (target :: rules) [],[])].filter (viable rules k ∘ Prod.fst)
  | row :: rows, k =>
    if row.isEmpty then [] else
    let choices := extendRow (target :: rules) row (bounded rows (k+1))
    distinctFirstBy Prod.fst (choices.filter (viable rules k ∘ Prod.fst))

private theorem bounded_eq (k : Nat) :
    target.bounded rules rows k =
      (countProfiles (target :: rules) rows).filter (viable rules k ∘ Prod.fst) := by
  induction rows generalizing k with
  | nil => rfl
  | cons row rows ih =>
    rw [bounded,countProfiles]
    split
    · rfl
    dsimp only
    rw [ih,← distinctFirstBy_filter]
    simp only [extendRow,List.filter_flatMap]
    congr 1
    simp only [List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro x _
    apply prune_map
    exact fun s => target.viable_step rules k x s.1

private def keepKey (k : Nat) (key : List Nat × List Bool) := viable rules k key.1

private def boundedCache (compatible : A → A → Bool) :
    List (List A) → List A → Nat → List (Cached A)
  | [], earlier, k =>
    [(earlier.map (fun _ => true),totals (target :: rules) [],[])].filter (keepKey rules k ∘ cacheKey)
  | row :: rows, earlier, k =>
    let choices := extendCachedRow (target :: rules) compatible row earlier
      (boundedCache compatible rows (row ++ earlier) (k+1))
    distinctFirstBy cacheKey (choices.filter (keepKey rules k ∘ cacheKey))

private theorem boundedCache_eq (compatible : A → A → Bool) (earlier : List A) (k : Nat) :
    target.boundedCache rules compatible rows earlier k =
      (cachedProfiles (target :: rules) compatible rows earlier).filter (keepKey rules k ∘ cacheKey) := by
  induction rows generalizing earlier k with
  | nil => rfl
  | cons row rows ih =>
    rw [boundedCache,cachedProfiles]
    rw [ih,← distinctFirstBy_filter]
    simp only [extendCachedRow,List.filter_flatMap]
    congr 1
    simp only [List.flatMap_def]
    congr 1
    apply List.map_congr_left
    rintro ⟨x,i⟩ _
    dsimp only
    have commute {B : Type} (a b : B → Bool) (xs : List B) :
        (xs.filter a).filter b = (xs.filter b).filter a := by
      simp only [List.filter_filter,Bool.and_comm]
    rw [commute]
    apply prune_map
    exact fun s => target.viable_step rules k x s.2.1

private def verdict (rules : List (CountRule A)) (b : Bool) : List Nat → Bool
  | [] => false
  | n :: ns => decide (target.count.contains n) == b && within rules ns

private theorem verdict_iff (b : Bool) (xs : List A) :
    target.verdict rules b (totals (target :: rules) xs) ↔
      target.accepts xs = b ∧ ∀ r ∈ rules, r.accepts xs := by
  change (decide (target.count.contains (xs.countP target.test)) == b &&
    within rules (totals rules xs)) = true ↔ _
  rw [Bool.and_eq_true,beq_iff_eq,within_iff]
  rfl

private def auditProfiles (profiles : List (List Nat × List A)) : CountAudit A :=
  let find := fun b => (profiles.find? fun p => target.verdict rules b p.1).map Prod.snd
  ⟨find true,find false⟩

private theorem viable_of_verdict (b : Bool) (ns : List Nat)
    (ok : target.verdict rules b ns) : viable rules 0 ns := by
  cases ns with
  | nil => contradiction
  | cons n ns =>
    have pass := (Bool.and_eq_true_iff.mp ok).2
    simpa [viable,room,within,Interval.contains, and_comm,Bool.and_comm] using pass

private theorem auditProfiles_filter (profiles : List (List Nat × List A)) :
    target.auditProfiles rules (profiles.filter (viable rules 0 ∘ Prod.fst)) =
      target.auditProfiles rules profiles := by
  have eq (b : Bool) : (profiles.filter (viable rules 0 ∘ Prod.fst)).find?
      (fun p => target.verdict rules b p.1) = profiles.find? (fun p => target.verdict rules b p.1) := by
    rw [List.find?_filter]
    congr 1
    funext p
    cases h : target.verdict rules b p.1
    · simp
    · simp [target.viable_of_verdict rules b _ h]
  simp only [auditProfiles,eq]

/-- Audit the target over all selections meeting the required counts.
Rows are independent. Additional compatibility or admission predicates
can exclude these examples. -/
def auditCounts (rows : List (List A)) (rules : List (CountRule A)) : CountAudit A :=
  target.auditProfiles rules (target.bounded rules rows 0)

/-- Audit a count under directed compatibility from each earlier row to
each later row. The pass and fail examples each meet every required count. -/
def auditCompatibleCounts (compatible : A → A → Bool) (rows : List (List A))
    (rules : List (CountRule A)) : CountAudit A :=
  target.auditProfiles rules (if rows.any List.isEmpty then [] else
    (target.boundedCache rules compatible rows [] 0).map Prod.snd)

private theorem auditCounts_eq :
    target.auditCounts rows rules =
      target.auditProfiles rules (countProfiles (target :: rules) rows) := by
  rw [auditCounts,bounded_eq,auditProfiles_filter]

private theorem auditCompatibleCounts_eq (compatible : A → A → Bool) :
    target.auditCompatibleCounts compatible rows rules =
      target.auditProfiles rules (compatibleCountProfiles (target :: rules) compatible rows) := by
  rw [auditCompatibleCounts,compatibleCountProfiles]
  split
  · rfl
  · rw [boundedCache_eq,← target.auditProfiles_filter rules
      ((cachedProfiles (target :: rules) compatible rows []).map Prod.snd),List.filter_map]
    rfl

/-- A witness meets the selection and count requirements. Its absence
rules out the requested verdict for every selection meeting them. -/
def RepresentsFor (eligible : List A → Prop) (b : Bool) (result : Option (List A)) : Prop :=
  let valid := fun xs => eligible xs ∧ ∀ r ∈ rules, r.accepts xs
  match result with
  | none => ∀ xs, valid xs → target.accepts xs ≠ b
  | some xs => valid xs ∧ target.accepts xs = b

/-- An absent example rules out this verdict on all admissible row choices. -/
def Represents (b : Bool) (result : Option (List A)) : Prop :=
  target.RepresentsFor rules (Picks rows) b result

private theorem auditProfiles_spec (eligible : List A → Prop) (profiles : List (List Nat × List A))
    (spec : (∀ p ∈ profiles, eligible p.2 ∧ p.1 = totals (target :: rules) p.2) ∧
      ∀ xs, eligible xs → totals (target :: rules) xs ∈ profiles.map Prod.fst) :
    let result := target.auditProfiles rules profiles
    target.RepresentsFor rules eligible true result.pass ∧
      target.RepresentsFor rules eligible false result.fail := by
  suffices both : ∀ b, target.RepresentsFor rules eligible b
      ((profiles.find? fun p => target.verdict rules b p.1).map Prod.snd) from
    ⟨both true,both false⟩
  intro b
  cases found : profiles.find? (fun p => target.verdict rules b p.1) with
  | none =>
    rintro xs ⟨picks,ok⟩ eq
    obtain ⟨p,mem,h⟩ := List.mem_map.mp (spec.2 xs picks)
    have miss := List.find?_eq_none.mp found p mem
    rw [h] at miss
    exact miss ((target.verdict_iff rules b xs).mpr ⟨eq,ok⟩)
  | some p =>
    obtain ⟨picks,h⟩ := spec.1 p (List.mem_of_find?_eq_some found)
    have hit := List.find?_some found
    change target.verdict rules b p.1 = true at hit
    rw [h] at hit
    obtain ⟨eq,ok⟩ := (target.verdict_iff rules b p.2).mp hit
    exact ⟨⟨picks,ok⟩,eq⟩

theorem auditCounts_spec :
    let result := target.auditCounts rows rules
    target.Represents rules rows true result.pass ∧
      target.Represents rules rows false result.fail := by
  rw [auditCounts_eq]
  exact target.auditProfiles_spec rules (Picks rows) _ (countProfiles_spec (target :: rules) rows)

theorem auditCompatibleCounts_spec (compatible : A → A → Bool) :
    let result := target.auditCompatibleCounts compatible rows rules
    target.RepresentsFor rules (Valid compatible rows) true result.pass ∧
      target.RepresentsFor rules (Valid compatible rows) false result.fail := by
  rw [auditCompatibleCounts_eq]
  exact target.auditProfiles_spec rules (Valid compatible rows) _
    (compatibleCountProfiles_spec (target :: rules) compatible rows)

section Admission
variable (compatible : A → A → Bool) (accept : List A → Bool)
  (forbidden : List (CountRule A))

private def findVerdict (b : Bool) :=
  if b then solveCountedExcept compatible rows (target :: rules) forbidden accept
  else solveCountedExcept compatible rows rules (target :: forbidden) accept

/-- Check both verdicts under directed compatibility, required counts,
forbidden counts and a final selection predicate. Each search returns
the first admitted example in row and candidate order. -/
def auditCountsWhere (compatible : A → A → Bool) (rows : List (List A))
    (rules : List (CountRule A)) (accept : List A → Bool)
    (forbidden : List (CountRule A) := []) : CountAudit A :=
  let find := target.findVerdict rules rows compatible accept forbidden
  ⟨find true,find false⟩

private theorem findVerdict_spec (b : Bool) :
    target.RepresentsFor rules (fun xs => Valid compatible rows xs ∧ accept xs ∧
      ∀ r ∈ forbidden, r.accepts xs = false) b
      (target.findVerdict rules rows compatible accept forbidden b) := by
  let check := fun xs => (target.accepts xs == b) && (rules.all fun r => r.accepts xs) &&
    (forbidden.all fun r => !r.accepts xs) && accept xs
  have eq : target.findVerdict rules rows compatible accept forbidden b =
      solveWhere compatible rows check := by
    unfold findVerdict
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,solveCountedExcept_eq] <;>
      congr 1 <;> funext xs <;> simp [check,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
  rw [eq]
  have spec := solveWhere_spec compatible rows check
  cases hit : solveWhere compatible rows check <;> rw [hit] at spec
  · rintro xs ⟨⟨valid,ok,no⟩,yes⟩ verdict
    have pass : check xs := by
      simp [check,verdict,ok,List.all_eq_true]
      exact ⟨yes,no⟩
    exact Bool.noConfusion (pass.symm.trans (spec xs valid))
  · obtain ⟨valid,pass⟩ := spec
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true'] at pass
    exact ⟨⟨⟨valid,pass.2,pass.1.2⟩,pass.1.1.2⟩,pass.1.1.1⟩

theorem auditCountsWhere_spec :
    let eligible := fun xs => Valid compatible rows xs ∧ accept xs ∧
      ∀ r ∈ forbidden, r.accepts xs = false
    let result := target.auditCountsWhere compatible rows rules accept forbidden
    target.RepresentsFor rules eligible true result.pass ∧
      target.RepresentsFor rules eligible false result.fail :=
  ⟨target.findVerdict_spec rules rows compatible accept forbidden true,
    target.findVerdict_spec rules rows compatible accept forbidden false⟩

end Admission
end CountRule
end Gamelib.Assignment
