import Gamelib.Time.TimedModifier.Audit

/-! Compile plans and decision logs in one pass after sorting. Freeze settled bookings in place. -/

namespace Gamelib.TimedEffect

variable {K A : Type} [DecidableEq K]

variable (rule : K → Rule)

-- A frozen run keeps its position between live bookings. Joining neighboring
-- runs composes their output functions without copying the underlying lists.
private structure Run (K A : Type) where
  emit : Plan K A → Plan K A
  law : ∀ tail, emit tail = emit [] ++ tail

private abbrev Row (K A : Type) := Booking Unit (TimedEffect K A)
private abbrev Part (K A : Type) := Sum (Row K A) (Run K A)

private def freeze (b : Row K A) : Run K A := ⟨(b :: ·),fun _ => rfl⟩
private def merge (f g : Run K A) : Run K A :=
  ⟨fun t => f.emit (g.emit t),fun t => by
    rw [f.law (g.emit t),g.law t,f.law (g.emit []),List.append_assoc]⟩

private def rows : Part K A → Plan K A
  | .inl b => [b]
  | .inr f => f.emit []

private def settled (t : Nat) (b : Row K A) :=
  b.slot.stop ≤ t || rule b.task.key == .stack

private def safe (t : Nat) (ps : List (Part K A)) :=
  ∀ f, Sum.inr f ∈ ps → ∀ b ∈ f.emit [], settled rule t b

private def push (f : Run K A) : List (Part K A) → List (Part K A)
  | .inr g :: ps => .inr (merge f g) :: ps
  | ps => .inr f :: ps

private def compact (t : Nat) (ps : List (Part K A)) : List (Part K A) :=
  ps.foldr (fun part tail => match part with
    | .inl b => if settled rule t b then push (freeze b) tail else .inl b :: tail
    | .inr f => push f tail) []

omit [DecidableEq K] in
private theorem push_rows (f : Run K A) (ps : List (Part K A)) :
    (push f ps).flatMap rows = f.emit [] ++ ps.flatMap rows := by
  match ps with
  | [] | .inl _ :: _ => rfl
  | .inr g :: ps =>
    simp only [push,List.flatMap_cons,rows,merge]
    rw [f.law (g.emit []),List.append_assoc]

omit [DecidableEq K] in
private theorem push_safe {t : Nat} {f : Run K A} {ps : List (Part K A)}
    (h : ∀ b ∈ f.emit [], settled rule t b) (ok : safe rule t ps) :
    safe rule t (push f ps) := by
  match ps with
  | [] | .inl _ :: _ =>
    intro g m
    rcases List.mem_cons.mp m with eq | mem
    · cases eq; exact h
    · exact ok g mem
  | .inr g :: ps =>
    intro x m
    rcases List.mem_cons.mp m with eq | mem
    · cases eq
      intro b hb
      simp only [merge] at hb
      rw [f.law (g.emit [])] at hb
      exact (List.mem_append.mp hb).elim (h b) (ok g (by simp) b)
    · exact ok x (List.mem_cons_of_mem _ mem)

omit [DecidableEq K] in
private theorem compact_spec (t : Nat) (ps : List (Part K A)) (ok : safe rule t ps) :
    (compact rule t ps).flatMap rows = ps.flatMap rows ∧ safe rule t (compact rule t ps) := by
  induction ps with
  | nil => exact ⟨rfl,ok⟩
  | cons a ps ih =>
    obtain ⟨eq,tail⟩ := ih (fun f m => ok f (List.mem_cons_of_mem _ m))
    cases a with
    | inl b =>
      rw [show compact rule t (.inl b :: ps) = if settled rule t b then
        push (freeze b) (compact rule t ps) else .inl b :: compact rule t ps from rfl]
      split
      · rename_i h
        exact ⟨by rw [push_rows,eq]; rfl,push_safe rule (by simpa [freeze] using h) tail⟩
      · exact ⟨by rw [List.flatMap_cons,eq]; rfl,fun f m => tail f (by simpa using m)⟩
    | inr f =>
      rw [show compact rule t (.inr f :: ps) = push f (compact rule t ps) from rfl]
      exact ⟨by rw [push_rows,eq]; rfl,push_safe rule (ok f (by simp)) tail⟩

private def shorten (e : TimedEffect K A) : Part K A → Option (Part K A)
  | .inl b => (clipAt? e.key e.slot.start b).map Sum.inl
  | .inr f => some (.inr f)

private def live : Part K A → Option (Row K A)
  | .inl b => some b
  | .inr _ => none

private def update (ps : List (Part K A)) (e : TimedEffect K A) :=
  let add := fun (xs : List (Part K A)) => xs ++ [.inl ⟨(),e,e.slot⟩]
  match rule e.key with
  | .stack => add ps
  | .replace => add (ps.filterMap (shorten e))
  | .limit n =>
    if count (ps.filterMap live) e.key e.slot.start < n then add ps else ps

private theorem shorten_rows (e : TimedEffect K A) (r : rule e.key = .replace)
    (ps : List (Part K A)) (ok : safe rule e.slot.start ps) :
    (ps.filterMap (shorten e)).flatMap rows =
      (ps.flatMap rows).filterMap (clipAt? e.key e.slot.start) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have tail := ih (fun f m => ok f (List.mem_cons_of_mem _ m))
    cases a with
    | inl b =>
      simp only [List.filterMap_cons,shorten,List.flatMap_cons,rows,List.singleton_append]
      cases clipAt? e.key e.slot.start b <;> simp [tail,rows]
    | inr f =>
      have keep : (f.emit []).filterMap (clipAt? e.key e.slot.start) = f.emit [] := by
        have stable := ok f (by simp)
        generalize f.emit [] = bs at stable ⊢
        induction bs with
        | nil => rfl
        | cons b bs recStep =>
          have same : clipAt? e.key e.slot.start b = some b := by
            by_cases eq : b.task.key = e.key
            · have le := stable b (by simp)
              simp [settled,eq,r] at le
              simp [clipAt?,eq,Nat.lt_of_lt_of_le b.slot.ordered le,Nat.min_eq_right le]
            · simp [clipAt?,eq]
          simp [same,recStep (fun x m => stable x (List.mem_cons_of_mem _ m))]
      simp [shorten,rows,List.filterMap_append,keep,tail]

private theorem live_group (e : TimedEffect K A) (r : rule e.key ≠ .stack)
    (ps : List (Part K A)) (ok : safe rule e.slot.start ps) :
    (active (ps.filterMap live) e.slot.start).filter (·.key == e.key) =
      (active (ps.flatMap rows) e.slot.start).filter (·.key == e.key) := by
  have skip (f : Run K A) (m : Sum.inr f ∈ ps) :
      (active (f.emit []) e.slot.start).filter (·.key == e.key) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x mx
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mx
    obtain ⟨hb,on⟩ := List.mem_filter.mp mb
    have := ok f m b hb
    simp [settled,Window.active] at this on
    simp
    grind
  clear ok
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have add (xs ys : Plan K A) :
        (active (xs ++ ys) e.slot.start).filter (·.key == e.key) =
          (active xs e.slot.start).filter (·.key == e.key) ++
          (active ys e.slot.start).filter (·.key == e.key) := by
      simp [active,Capacity.activeAt]
    have tail := ih (fun f m => skip f (List.mem_cons_of_mem _ m))
    cases a with
    | inr f =>
      simp only [List.flatMap_cons,rows,add,skip f (by simp),List.nil_append,List.filterMap_cons,live]
      exact tail
    | inl b =>
      rw [List.flatMap_cons,add,← tail]
      exact add [b] _

private theorem update_rows (e : TimedEffect K A) (ps : List (Part K A))
    (ok : safe rule e.slot.start ps) :
    (update rule ps e).flatMap rows = admit rule (ps.flatMap rows) e := by
  cases r : rule e.key with
  | stack => simp [update,admit,r,rows]
  | replace => simp [update,admit,r,rows,shorten_rows rule e r ps ok]
  | limit n =>
    simp only [update,admit,r,count,live_group rule e (by simp [r]) ps ok]
    split <;> simp [rows]

private theorem update_safe (t : Nat) (e : TimedEffect K A) (le : e.slot.start ≤ t)
    (ps : List (Part K A)) (ok : safe rule e.slot.start ps) :
    safe rule t (update rule ps e) := by
  intro f m b hb
  have old : Sum.inr f ∈ ps := by
    cases r : rule e.key with
    | stack => simpa [update,r] using m
    | limit n =>
      simp only [update,r] at m
      split at m <;> simpa using m
    | replace =>
      simp [update,r] at m
      obtain ⟨x,hx,eq⟩ := m
      cases x with
      | inl a =>
        cases h : clipAt? e.key e.slot.start a <;> simp [shorten,h] at eq
      | inr g =>
        simp [shorten] at eq
        exact eq ▸ hx
  have oldReady := ok f old b hb
  simp only [settled,Bool.or_eq_true,decide_eq_true_eq] at oldReady ⊢
  exact oldReady.imp_left (fun h => Nat.le_trans h le)

private def sweep (ps : List (Part K A)) : List (TimedEffect K A) → Plan K A
  | [] => ps.flatMap rows
  | e :: es => sweep (update rule (compact rule e.slot.start ps) e) es

private theorem sweep_eq (xs : List (TimedEffect K A)) (ps : List (Part K A))
    (sorted : xs.Pairwise (fun a b => a.slot.start ≤ b.slot.start))
    (ok : ∀ e ∈ xs, safe rule e.slot.start ps) :
    sweep rule ps xs = xs.foldl (admit rule) (ps.flatMap rows) := by
  induction xs generalizing ps with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨eq,safeNow⟩ := compact_spec rule _ ps (ok e (by simp))
    rw [sweep,ih _ rest (fun x m => update_safe rule _ e (first x m) _ safeNow),
      update_rows rule _ _ safeNow,eq,List.foldl_cons]

private def compileFast (requests : List (TimedEffect K A)) : Plan K A :=
  sweep rule [] (requests.mergeSort fun a b => a.slot.start ≤ b.slot.start)

@[csimp] private theorem compile_fast : @compile = @compileFast := by
  funext K A inst rule requests
  unfold compile compileFast
  rw [sweep_eq]
  · rfl
  · simpa using List.pairwise_mergeSort (le := fun a b : TimedEffect K A =>
      decide (a.slot.start ≤ b.slot.start)) (by simp; intros; omega) (by simp; intros; omega) requests
  · simp [safe]

private def auditSweep (ps : List (Part K (Nat × A))) (acc : List (Nat × Decision)) :
    List (TimedEffect K (Nat × A)) → Audit K A
  | [] => ⟨ps.flatMap rows,acc.reverse⟩
  | e :: es =>
    let ready := compact rule e.slot.start ps
    let result := decision rule (ready.filterMap live) e
    auditSweep (update rule ready e) ((e.payload.1,result) :: acc) es

private theorem auditSweep_eq (xs : List (TimedEffect K (Nat × A))) (ps : List (Part K (Nat × A)))
    (acc : List (Nat × Decision)) (sorted : xs.Pairwise (fun a b => a.slot.start ≤ b.slot.start))
    (ok : ∀ e ∈ xs, safe rule e.slot.start ps) :
    auditSweep rule ps acc xs =
      ⟨xs.foldl (admit rule) (ps.flatMap rows),acc.reverse ++ decisionsFrom rule (ps.flatMap rows) xs⟩ := by
  induction xs generalizing ps acc with
  | nil => simp [auditSweep,decisionsFrom]
  | cons e es ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨eq,safeNow⟩ := compact_spec rule _ ps (ok e (by simp))
    have same : decision rule ((compact rule e.slot.start ps).filterMap live) e =
        decision rule (ps.flatMap rows) e := by
      by_cases stack : rule e.key = .stack
      · simp [decision,stack]
      · simp only [decision,live_group rule e stack _ safeNow,eq]
    rw [auditSweep,ih _ _ rest (fun x m => update_safe rule _ e (first x m) _ safeNow),
      update_rows rule _ _ safeNow,same,eq]
    simp [decisionsFrom]

private def auditFast (requests : List (TimedEffect K A)) :=
  auditSweep rule [] [] ((numbered requests).mergeSort fun a b => a.slot.start ≤ b.slot.start)

@[csimp] private theorem audit_fast : @audit = @auditFast := by
  funext K A inst rule requests
  unfold auditFast
  rw [auditSweep_eq]
  · rfl
  · simpa using List.pairwise_mergeSort (le := fun a b : TimedEffect K (Nat × A) =>
      decide (a.slot.start ≤ b.slot.start)) (by simp; intros; omega) (by simp; intros; omega)
      (numbered requests)
  · simp [safe]

end Gamelib.TimedEffect
