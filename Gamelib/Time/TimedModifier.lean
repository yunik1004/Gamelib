import Gamelib.Core.Modifier
import Gamelib.Time.Admission
import Gamelib.Time.Capacity
import Gamelib.Time.RateTarget

namespace Gamelib

/-- The key identifies effects that share an admission rule. -/
structure TimedEffect (K A : Type) where
  key : K
  slot : Window
  payload : A
  deriving Repr

namespace TimedEffect

inductive Rule where
  | stack
  | replace
  | limit (count : Nat)
  deriving Repr, DecidableEq

variable {K A : Type} [DecidableEq K]

/-- Each booking records the effective lifetime and the original request. -/
abbrev Plan (K A : Type) := List (Booking Unit (TimedEffect K A))

def active (plan : Plan K A) (t : Nat) := Capacity.activeAt () plan t

private def clip (k : K) (t : Nat) (b : Booking Unit (TimedEffect K A)) :
    Option (Booking Unit (TimedEffect K A)) :=
  if b.task.key ≠ k then some b
  else if h : b.slot.start < t then
    some { b with slot := ⟨b.slot.start,min t b.slot.stop,by
      have := b.slot.ordered
      omega⟩ }
  else none

private theorem active_clip (plan : Plan K A) (k : K) (cut t : Nat) :
    active (plan.filterMap (clip k cut)) t =
      (active plan t).filter fun e => decide (t < cut ∨ e.key ≠ k) := by
  induction plan with
  | nil => rfl
  | cons b bs ih =>
    have step (x : Booking Unit (TimedEffect K A)) (xs : Plan K A) :
        active (x :: xs) t = if x.slot.active t then x.task :: active xs t else active xs t := by
      simp [active,Capacity.activeAt,List.filter_cons]
      split <;> rfl
    rw [List.filterMap_cons,step]
    by_cases eq : b.task.key = k
    · by_cases lt : b.slot.start < cut
      · rw [show clip k cut b = some { b with slot := ⟨b.slot.start,min cut b.slot.stop,
            by have := b.slot.ordered; omega⟩ } by simp [clip,eq,lt]]
        simp only [step,ih,Window.active,Bool.and_eq_true,decide_eq_true_eq]
        split <;> split <;> simp [eq,List.filter_cons] <;> grind
      · rw [show clip k cut b = none by simp [clip,eq,lt]]
        simp only [ih,Window.active,Bool.and_eq_true,decide_eq_true_eq]
        split <;> simp [eq,List.filter_cons] <;> grind
    · rw [show clip k cut b = some b by simp [clip,eq]]
      simp only [step,ih]
      split <;> simp [eq]

variable (rule : K → Rule)

/-- Process one request after all earlier starts. A full group drops the new request. -/
def admit (plan : Plan K A) (e : TimedEffect K A) : Plan K A :=
  let add := fun (xs : Plan K A) => xs ++ [⟨(),e,e.slot⟩]
  match rule e.key with
  | .stack => add plan
  | .replace => add (plan.filterMap (clip e.key e.slot.start))
  | .limit n =>
    if ((active plan e.slot.start).filter (·.key == e.key)).length < n then add plan else plan

/-- Sort by start time. Equal starts retain input order. -/
def compile (requests : List (TimedEffect K A)) : Plan K A :=
  (requests.mergeSort fun a b => a.slot.start ≤ b.slot.start).foldl (admit rule) []

omit [DecidableEq K] in
private theorem active_add (plan : Plan K A) (e : TimedEffect K A) (t : Nat) :
    active (plan ++ [⟨(),e,e.slot⟩]) t =
      active plan t ++ (if e.slot.active t then [e] else []) := by
  simp [active,Capacity.activeAt,List.filter_cons]
  split <;> simp

theorem active_replace (plan : Plan K A) (e : TimedEffect K A)
    (h : rule e.key = .replace) (t : Nat) :
    active (admit rule plan e) t =
      ((active plan t).filter fun x => decide (t < e.slot.start ∨ x.key ≠ e.key)) ++
        (if e.slot.active t then [e] else []) := by
  simp only [admit,h,active_add,active_clip]

theorem active_before (plan : Plan K A) (e : TimedEffect K A) {t : Nat}
    (h : t < e.slot.start) : active (admit rule plan e) t = active plan t := by
  have off : e.slot.active t = false := by simp [Window.active,Nat.not_le.mpr h]
  cases r : rule e.key with
  | replace => simp [active_replace rule plan e r,h,off]
  | stack => simp [admit,r,active_add,off]
  | limit n => simp only [admit,r]; split <;> simp [active_add,off]

def count (plan : Plan K A) (k : K) (t : Nat) :=
  ((active plan t).filter (·.key == k)).length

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
  | .inl b => (clip e.key e.slot.start b).map Sum.inl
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
      (ps.flatMap rows).filterMap (clip e.key e.slot.start) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have tail := ih (fun f m => ok f (List.mem_cons_of_mem _ m))
    cases a with
    | inl b =>
      simp only [List.filterMap_cons,shorten,List.flatMap_cons,rows,List.singleton_append]
      cases clip e.key e.slot.start b <;> simp [tail,rows]
    | inr f =>
      have keep : (f.emit []).filterMap (clip e.key e.slot.start) = f.emit [] := by
        have stable := ok f (by simp)
        generalize f.emit [] = bs at stable ⊢
        induction bs with
        | nil => rfl
        | cons b bs recStep =>
          have same : clip e.key e.slot.start b = some b := by
            by_cases eq : b.task.key = e.key
            · have le := stable b (by simp)
              simp [settled,eq,r] at le
              simp [clip,eq,Nat.lt_of_lt_of_le b.slot.ordered le,Nat.min_eq_right le]
            · simp [clip,eq]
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
        cases h : clip e.key e.slot.start a <;> simp [shorten,h] at eq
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

/-- Indices refer to the original input, starting at zero. -/
inductive Decision where
  | accepted
  | replaced (previous : List Nat)
  | blocked (limit : Nat) (occupants : List Nat)
  deriving Repr, DecidableEq

structure Audit (K A : Type) where
  plan : Plan K (Nat × A)
  entries : List (Nat × Decision)

def numbered (requests : List (TimedEffect K A)) :=
  requests.zipIdx.map fun (e,i) => TimedEffect.mk e.key e.slot (i,e.payload)

/-- Explain one admission using the group active immediately before it. -/
def decision (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A)) : Decision :=
  let group := (active plan e.slot.start).filter (·.key == e.key)
  match rule e.key with
  | .stack => .accepted
  | .replace => if group.isEmpty then .accepted else .replaced (group.map (·.payload.1))
  | .limit n => if group.length < n then .accepted else .blocked n (group.map (·.payload.1))

theorem blocked_iff (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A))
    (n : Nat) (ids : List Nat) :
    decision rule plan e = .blocked n ids ↔
      rule e.key = .limit n ∧ n ≤ count plan e.key e.slot.start ∧
      ids = ((active plan e.slot.start).filter (·.key == e.key)).map (·.payload.1) := by
  cases h : rule e.key <;> simp [decision,h,count] <;> split <;> simp_all <;> grind

theorem replaced_iff (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A))
    (ids : List Nat) :
    decision rule plan e = .replaced ids ↔
      rule e.key = .replace ∧ ids ≠ [] ∧
      ids = ((active plan e.slot.start).filter (·.key == e.key)).map (·.payload.1) := by
  unfold decision
  generalize (active plan e.slot.start).filter (·.key == e.key) = group
  cases h : rule e.key <;> cases group <;> simp <;> grind

theorem blocked_unchanged (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A))
    {n : Nat} {ids : List Nat} (h : decision rule plan e = .blocked n ids) :
    admit rule plan e = plan := by
  obtain ⟨limit,full,_⟩ := (blocked_iff rule plan e n ids).mp h
  unfold count at full
  simp [admit,limit,Nat.not_lt.mpr full]

private def logFrom (plan : Plan K (Nat × A)) :
    List (TimedEffect K (Nat × A)) → List (Nat × Decision)
  | [] => []
  | e :: es => (e.payload.1,decision rule plan e) :: logFrom (admit rule plan e) es

/-- Keep the effective bookings and a decision for every request in admission order. -/
def audit (requests : List (TimedEffect K A)) : Audit K A :=
  let xs := numbered requests
  ⟨compile rule xs,logFrom rule [] (xs.mergeSort fun a b => a.slot.start ≤ b.slot.start)⟩

theorem audit_sources (requests : List (TimedEffect K A)) :
    ((audit rule requests).entries.map Prod.fst).Perm (List.range requests.length) := by
  have keys (xs : List (TimedEffect K (Nat × A))) (plan : Plan K (Nat × A)) :
      (logFrom rule plan xs).map Prod.fst = xs.map (·.payload.1) := by
    induction xs generalizing plan with
    | nil => rfl
    | cons e es ih => simp [logFrom,ih]
  simp only [audit,keys]
  apply List.Perm.trans ((List.mergeSort_perm _ _).map _)
  simp [numbered,Function.comp_def,List.zipIdx_map_snd,List.range_eq_range']

theorem audit_entry (requests : List (TimedEffect K A))
    (before after : List (TimedEffect K (Nat × A))) (e : TimedEffect K (Nat × A))
    (order : (numbered requests).mergeSort (fun a b => a.slot.start ≤ b.slot.start) =
      before ++ e :: after) :
    (audit rule requests).entries[before.length]? =
      some (e.payload.1,decision rule (before.foldl (admit rule) []) e) := by
  simp only [audit,order]
  clear order
  generalize ([] : Plan K (Nat × A)) = plan
  induction before generalizing plan with
  | nil => simp [logFrom]
  | cons b bs ih => simp [logFrom,ih]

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
      ⟨xs.foldl (admit rule) (ps.flatMap rows),acc.reverse ++ logFrom rule (ps.flatMap rows) xs⟩ := by
  induction xs generalizing ps acc with
  | nil => simp [auditSweep,logFrom]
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
    simp [logFrom]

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

section Payload
variable {B : Type} (f : A → B)

def mapPayload (e : TimedEffect K A) : TimedEffect K B := ⟨e.key,e.slot,f e.payload⟩

private def mapRow (b : Row K A) : Row K B := ⟨b.owner,mapPayload f b.task,b.slot⟩

def mapPlan (plan : Plan K A) : Plan K B := plan.map (mapRow f)

omit [DecidableEq K] in
theorem active_mapPlan (plan : Plan K A) (t : Nat) :
    active (mapPlan f plan) t = (active plan t).map (mapPayload f) := by
  simp [active,Capacity.activeAt,mapPlan,List.filter_map,Function.comp_def,mapRow]

private theorem admit_map (plan : Plan K A) (e : TimedEffect K A) :
    admit rule (mapPlan f plan) (mapPayload f e) = mapPlan f (admit rule plan e) := by
  have clipped : (mapPlan f plan).filterMap (clip e.key e.slot.start) =
      mapPlan f (plan.filterMap (clip e.key e.slot.start)) := by
    rw [mapPlan,mapPlan,List.filterMap_map,List.map_filterMap]
    congr 1
    funext b
    by_cases same : b.task.key = e.key <;> by_cases lt : b.slot.start < e.slot.start <;>
      simp [clip,mapRow,mapPayload,same,lt]
  have same : count (mapPlan f plan) e.key e.slot.start = count plan e.key e.slot.start := by
    simp [count,active_mapPlan,List.filter_map,Function.comp_def,mapPayload]
  have add (bs : Plan K A) : mapPlan f (bs ++ [⟨(),e,e.slot⟩]) =
      mapPlan f bs ++ [⟨(),mapPayload f e,e.slot⟩] := by simp [mapPlan,mapRow]
  cases h : rule e.key with
  | stack => simp [admit,mapPayload,h,add]
  | replace => simp [admit,mapPayload,h,clipped,add]
  | limit n =>
    unfold count at same
    simp only [admit,mapPayload,h,same]
    split <;> simp [add,mapPayload]

theorem compile_map (requests : List (TimedEffect K A)) :
    compile rule (requests.map (mapPayload f)) = mapPlan f (compile rule requests) := by
  have eq (xs : List (TimedEffect K A)) (plan : Plan K A) :
      (xs.map (mapPayload f)).foldl (admit rule) (mapPlan f plan) =
        mapPlan f (xs.foldl (admit rule) plan) := by
    induction xs generalizing plan with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons,List.foldl_cons,admit_map,ih]
  unfold compile
  rw [← List.map_mergeSort (r := fun a b : TimedEffect K A => decide (a.slot.start ≤ b.slot.start))
    (f := mapPayload f) (s := fun a b : TimedEffect K B => decide (a.slot.start ≤ b.slot.start))
    (fun _ _ _ _ => rfl)]
  exact eq _ []

end Payload

theorem audit_plan (requests : List (TimedEffect K A)) :
    mapPlan Prod.snd (audit rule requests).plan = compile rule requests := by
  simp only [audit,← compile_map]
  have eq : (numbered requests).map (mapPayload Prod.snd) = requests := by
    rw [numbered,List.map_map]
    exact List.zipIdx_map_fst _ requests
  rw [eq]

private theorem count_later (plan : Plan K A) (k : K) {s t : Nat}
    (started : ∀ b ∈ plan, b.slot.start ≤ s) (le : s ≤ t) :
    count plan k t ≤ count plan k s := by
  induction plan with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have bound := ih (fun x m => started x (List.mem_cons_of_mem _ m))
    have := started b (by simp)
    have step (u : Nat) : count (b :: bs) k u =
        (if b.slot.active u && b.task.key == k then 1 else 0) + count bs k u := by
      simp [count,active,Capacity.activeAt,List.filter_cons]
      split <;> split <;> simp [List.filter_cons] <;> grind
    rw [step,step]
    apply Nat.add_le_add _ bound
    simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
    split <;> split <;> grind

private theorem count_step (plan : Plan K A) (e : TimedEffect K A)
    (started : ∀ b ∈ plan, b.slot.start ≤ e.slot.start)
    (k : K) (n : Nat) (h : rule k = .limit n) (t : Nat) (bound : count plan k t ≤ n) :
    count (admit rule plan e) k t ≤ n := by
  by_cases same : e.key = k
  · simp only [admit,same,h]
    split
    · rename_i free
      change count plan k e.slot.start < n at free
      unfold count
      rw [active_add]
      split
      · rename_i on
        have le := count_later plan k started (t := t) (by simp [Window.active] at on; exact on.1)
        simp [same]
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt le free)
      · simpa [count] using bound
    · exact bound
  · have add (xs : Plan K A) :
        count (xs ++ [⟨(),e,e.slot⟩]) k t = count xs k t := by
      unfold count
      rw [active_add]
      split <;> simp [same]
    cases r : rule e.key with
    | stack => simpa only [admit,r,add] using bound
    | limit m => simp only [admit,r]; split <;> simpa only [add] using bound
    | replace =>
      simp only [admit,r,add]
      simp only [count,active_clip] at bound ⊢
      exact Nat.le_trans ((List.filter_sublist ..).filter _).length_le bound

private theorem starts (plan : Plan K A) (e : TimedEffect K A)
    (started : ∀ b ∈ plan, b.slot.start ≤ e.slot.start) :
    ∀ b ∈ admit rule plan e, b.slot.start ≤ e.slot.start := by
  intro b m
  unfold admit at m
  split at m
  · simp at m
    rcases m with old | rfl
    · exact started b old
    · exact Nat.le_refl _
  · simp only [List.mem_append,List.mem_singleton,List.mem_filterMap] at m
    rcases m with ⟨a,ma,eq⟩ | rfl
    · have := started a ma
      unfold clip at eq
      split at eq
      · cases eq; exact this
      · split at eq <;> cases eq
        exact this
    · exact Nat.le_refl _
  · split at m
    · simp at m
      rcases m with old | rfl
      · exact started b old
      · exact Nat.le_refl _
    · exact started b m

theorem count_limit (requests : List (TimedEffect K A)) (k : K) (n : Nat)
    (h : rule k = .limit n) (t : Nat) : count (compile rule requests) k t ≤ n := by
  suffices aux : ∀ (xs : List (TimedEffect K A)) (plan : Plan K A),
      xs.Pairwise (fun x y => x.slot.start ≤ y.slot.start) →
      (∀ b ∈ plan, ∀ x ∈ xs, b.slot.start ≤ x.slot.start) →
      count plan k t ≤ n → count (xs.foldl (admit rule) plan) k t ≤ n by
    apply aux
    · simpa using List.pairwise_mergeSort (le := fun a b : TimedEffect K A =>
        decide (a.slot.start ≤ b.slot.start)) (by simp; intros; omega) (by simp; intros; omega) requests
    · simp
    · exact Nat.zero_le _
  intro xs
  induction xs with
  | nil => exact fun _ _ _ bound => bound
  | cons e xs ih =>
    intro plan sorted prior bound
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have early := fun b m => prior b m e (by simp)
    exact ih _ rest (fun b m x mx => Nat.le_trans (starts rule plan e early b m) (first x mx))
      (count_step rule plan e early k n h t bound)

/-- Count all requests covering a tick before any admission decisions. -/
def demand (requests : List (TimedEffect K A)) (key : K) (t : Nat) :=
  requests.countP fun e => e.key == key && e.slot.active t

private def slots (requests : List (TimedEffect K A)) : List (Booking K Unit) :=
  requests.map fun e => ⟨e.key,(),e.slot⟩

private def unitCost : Capacity Unit := { limit := 0 }

private theorem load_demand (requests : List (TimedEffect K A)) (key : K) (t : Nat) :
    unitCost.loadAt key (slots requests) t = demand requests key t := by
  simp [Capacity.loadAt,Capacity.load,Capacity.activeAt,unitCost,slots,demand,List.filter_map,
    List.map_const',List.sum_replicate_nat,List.countP_eq_length_filter,Function.comp_def]

/-- Earliest tick of maximum requested overlap, or zero for an unused key. -/
def peakTick (requests : List (TimedEffect K A)) (key : K) :=
  unitCost.peakTime key (slots requests)

/-- Smallest stack limit that can accommodate every request for this key. -/
def requiredLimit (requests : List (TimedEffect K A)) (key : K) :=
  unitCost.peak key (slots requests)

theorem peakTick_spec (requests : List (TimedEffect K A)) (key : K) :
    demand requests key (peakTick requests key) = requiredLimit requests key ∧
    ∀ t, demand requests key t ≤ requiredLimit requests key ∧
      (demand requests key t = requiredLimit requests key → peakTick requests key ≤ t) := by
  refine ⟨(load_demand requests key _).symm,fun t => ?_⟩
  rw [← load_demand]
  exact unitCost.peak_spec key (slots requests) t

/-- Original indices covering the earliest maximum, in input order. -/
def peakSources (requests : List (TimedEffect K A)) (key : K) :=
  let t := peakTick requests key
  (requests.zipIdx.filter fun (e,_) => e.key == key && e.slot.active t).map Prod.snd

theorem peakSources_length (requests : List (TimedEffect K A)) (key : K) :
    (peakSources requests key).length = requiredLimit requests key := by
  rw [← (peakTick_spec requests key).1]
  unfold demand
  conv => rhs; rw [← List.zipIdx_map_fst 0 requests,List.countP_map,List.countP_eq_length_filter]
  simp only [peakSources,List.length_map,List.zipIdx_map_fst]
  rfl

theorem mem_peakSources (requests : List (TimedEffect K A)) (key : K) (i : Nat) :
    i ∈ peakSources requests key ↔ ∃ e, requests[i]? = some e ∧
      e.key = key ∧ e.slot.active (peakTick requests key) := by
  simp only [peakSources,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨e,j⟩,⟨m,h⟩,rfl⟩
    have info := List.mem_zipIdx m
    simp only [Nat.zero_add,Nat.sub_zero] at info
    exact ⟨e,List.getElem?_eq_some_iff.mpr ⟨info.2.1,info.2.2.symm⟩,h⟩
  · rintro ⟨e,m,h⟩
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp m
    have idx := List.getElem_mem (l := requests.zipIdx) (n := i) (by simpa using hi)
    rw [List.getElem_zipIdx,Nat.zero_add] at idx
    exact ⟨_,⟨idx,h⟩,rfl⟩

theorem requiredLimit_le_iff (requests : List (TimedEffect K A)) (key : K) (n : Nat) :
    requiredLimit requests key ≤ n ↔ ∀ t, demand requests key t ≤ n := by
  obtain ⟨peak,bound⟩ := peakTick_spec requests key
  exact ⟨fun le t => Nat.le_trans (bound t).1 le,fun ok => peak ▸ ok (peakTick requests key)⟩

/-- Offline selection for one group. Only requests with the given key participate. -/
def selectKey (requests : List (TimedEffect K A)) (key : K) (limit : Nat) :=
  Window.select TimedEffect.slot limit (requests.filter (·.key == key))

theorem selectKey_optimal (requests : List (TimedEffect K A)) (key : K) (limit : Nat) :
    (selectKey requests key limit).Sublist (requests.filter (·.key == key)) ∧
    requiredLimit (selectKey requests key limit) key ≤ limit ∧
    ∀ ys, ys.Sublist (requests.filter (·.key == key)) →
      requiredLimit ys key ≤ limit → ys.length ≤ (selectKey requests key limit).length := by
  have fits (xs : List (TimedEffect K A)) (inc : xs.Sublist (requests.filter (·.key == key))) :
      requiredLimit xs key ≤ limit ↔ Window.Fits TimedEffect.slot limit xs := by
    rw [requiredLimit_le_iff]
    have eq (t : Nat) : demand xs key t = xs.countP (fun e => e.slot.active t) := by
      apply Nat.le_antisymm
      · apply List.countP_mono_left
        intro e _ on
        simp only [Bool.and_eq_true] at on
        exact on.2
      · apply List.countP_mono_left
        intro e m on
        simp only [Bool.and_eq_true]
        exact ⟨(List.mem_filter.mp (inc.subset m)).2,on⟩
    simp only [Window.Fits,eq]
  obtain ⟨sub,cap,best⟩ := Window.select_optimal TimedEffect.slot limit
    (requests.filter (·.key == key))
  exact ⟨sub,(fits _ sub).mpr cap,fun ys inc h => best ys inc ((fits ys inc).mp h)⟩

def Decision.admitted : Decision → Bool
  | .blocked .. => false
  | _ => true

/-- A replacement counts as an admission, even when it ends another effect. -/
def Audit.noBlocks (report : Audit K A) :=
  report.entries.all (fun entry => entry.2.admitted)

private theorem admitted_iff (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A)) :
    (decision rule plan e).admitted ↔
      ∀ n, rule e.key = .limit n → count plan e.key e.slot.start < n := by
  cases h : rule e.key with
  | stack => simp [decision,h,Decision.admitted]
  | replace => simp [decision,h]; split <;> rfl
  | limit n => simp [decision,h,count]; split <;> simp_all [Decision.admitted]

private theorem count_admitted (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A))
    (ok : (decision rule plan e).admitted) (k : K) (n : Nat) (lim : rule k = .limit n) (t : Nat) :
    count (admit rule plan e) k t =
      count plan k t + if e.key == k && e.slot.active t then 1 else 0 := by
  have add (bs : Plan K (Nat × A)) :
      count (bs ++ [⟨(),e,e.slot⟩]) k t =
        count bs k t + if e.key == k && e.slot.active t then 1 else 0 := by
    unfold count
    rw [active_add]
    cases e.slot.active t <;> by_cases eq : e.key = k <;> simp [eq]
  cases h : rule e.key with
  | stack => simp only [admit,h,add]
  | limit m =>
    have free := (admitted_iff rule plan e).mp ok m h
    unfold count at free
    simp only [admit,h,free,ite_true,add]
  | replace =>
    have ne : e.key ≠ k := by intro eq; rw [eq,lim] at h; contradiction
    unfold count
    rw [active_replace rule plan e h t,List.filter_append,List.filter_filter]
    have same : (fun x : TimedEffect K (Nat × A) =>
        x.key == k && decide (t < e.slot.start ∨ x.key ≠ e.key)) = (fun x => x.key == k) := by
      funext x
      by_cases eq : x.key = k <;> simp [eq,Ne.symm ne]
    rw [same]
    cases e.slot.active t <;> simp [ne]

private theorem log_fits (xs : List (TimedEffect K (Nat × A))) (plan : Plan K (Nat × A)) :
    (∀ k n, rule k = .limit n → ∀ t, count plan k t + demand xs k t ≤ n) ↔
      (logFrom rule plan xs).all (fun x => x.2.admitted) ∧
      ∀ k n, rule k = .limit n → ∀ t, count (xs.foldl (admit rule) plan) k t ≤ n := by
  induction xs generalizing plan with
  | nil => simp [logFrom,demand]
  | cons e es ih =>
    simp only [logFrom,List.all_cons,Bool.and_eq_true,List.foldl_cons,and_assoc,← ih]
    have transfer (ok : (decision rule plan e).admitted) (k : K) (n : Nat)
        (lim : rule k = .limit n) (t : Nat) :
        count plan k t + demand (e :: es) k t =
          count (admit rule plan e) k t + demand es k t := by
      rw [count_admitted rule plan e ok k n lim]
      simp only [demand,List.countP_cons]
      omega
    constructor
    · intro fits
      have ok : (decision rule plan e).admitted := by
        apply (admitted_iff rule plan e).mpr
        intro n lim
        have bound := fits e.key n lim e.slot.start
        simp [demand,Window.active,e.slot.ordered] at bound
        omega
      exact ⟨ok,fun k n lim t => (transfer ok k n lim t) ▸ fits k n lim t⟩
    · rintro ⟨ok,bound⟩ k n lim t
      rw [transfer ok k n lim t]
      exact bound k n lim t

/-- All limited groups must have enough slots for their original requests.
Stacking and replacement policies impose no capacity requirement. -/
theorem noBlocks_iff (requests : List (TimedEffect K A)) :
    (audit rule requests).noBlocks ↔
      ∀ k n, rule k = .limit n → requiredLimit requests k ≤ n := by
  let xs := numbered requests
  let cmp := fun a b : TimedEffect K (Nat × A) => decide (a.slot.start ≤ b.slot.start)
  have same (k : K) (t : Nat) : demand (xs.mergeSort cmp) k t = demand requests k t := by
    unfold demand
    rw [(List.mergeSort_perm xs cmp).countP_eq]
    have eq : xs.map (mapPayload Prod.snd) = requests := by
      rw [show xs = numbered requests from rfl,numbered,List.map_map]
      exact List.zipIdx_map_fst _ requests
    conv => rhs; rw [← eq,List.countP_map]
    rfl
  have final : ∀ k n, rule k = .limit n → ∀ t,
      count ((xs.mergeSort cmp).foldl (admit rule) []) k t ≤ n :=
    fun k n lim => count_limit rule xs k n lim
  have eq := log_fits rule (xs.mergeSort cmp) []
  rw [and_iff_left final] at eq
  change (logFrom rule [] (xs.mergeSort cmp)).all (fun x => x.2.admitted) ↔ _
  rw [← eq]
  simp only [same,requiredLimit_le_iff]
  simp [count,active,Capacity.activeAt]

section Stats
omit [DecidableEq K]

/-- Apply active effects to a base stat in list order. -/
def evaluate (base : Rat) (xs : List (TimedEffect K (List Modifier))) :=
  Modifier.run base (xs.flatMap (·.payload))

variable (plan : Plan K (List Modifier)) (base : Rat) (ok : Rat → Bool)

/-- Recompute from the base in admission order, including each active stack. -/
def value (t : Nat) := evaluate base (active plan t)

/-- Sum the stat as a per-tick rate over [start,start+duration). -/
def total (start duration : Nat) :=
  Capacity.integralRatOn () plan start duration (evaluate base)

theorem total_eq (start duration : Nat) :
    total plan base start duration =
      ((List.range' start duration).map (value plan base)).sum :=
  Capacity.integralRatOn_eq () plan start duration (evaluate base)

theorem total_split (start a b : Nat) :
    total plan base start (a+b) =
      total plan base start a + total plan base (start+a) b :=
  Capacity.integralRatOn_split () plan (evaluate base) start a b

/-- Return elapsed ticks to accumulate at least the goal from zero at start. -/
def timeTo? (start : Nat) (goal : Rat) :=
  Capacity.firstTotal? () plan (evaluate base) start goal

theorem timeTo_spec (start : Nat) (goal : Rat) :
    match timeTo? plan base start goal with
    | none => ∀ d, total plan base start d < goal
    | some d => goal ≤ total plan base start d ∧ ∀ k < d, total plan base start k < goal := by
  have h := Capacity.firstTotal_spec () plan (evaluate base) start goal
  unfold timeTo?
  cases e : Capacity.firstTotal? () plan (evaluate base) start goal <;> rw [e] at h <;> exact h

/-- Count ticks satisfying a stat condition on [0,stop). -/
def uptime (stop : Nat) :=
  Capacity.integralBy () plan stop (fun xs => if ok (evaluate base xs) then 1 else 0)

theorem uptime_eq (stop : Nat) :
    uptime plan base ok stop =
      ((List.range stop).filter fun t => ok (value plan base t)).length := by
  rw [uptime,Capacity.integralBy_eq]
  generalize List.range stop = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
    change (if ok (value plan base t) then 1 else 0) + _ = _
    split <;> simp [Nat.add_comm]

private def failure (xs : List (TimedEffect K (List Modifier))) : Nat :=
  if ok (evaluate base xs) then 0 else 1

/-- Check the entire timeline, including the base value after the last expiry. -/
def firstFailure? : Option Nat :=
  let t := Capacity.peakTimeBy () plan (failure base ok)
  if ok (value plan base t) then none else some t

theorem firstFailure_spec :
    match firstFailure? plan base ok with
    | none => ∀ t, ok (value plan base t) = true
    | some t => ok (value plan base t) = false ∧ ∀ u < t, ok (value plan base u) = true := by
  let t := Capacity.peakTimeBy () plan (failure base ok)
  have peak (u : Nat) :
      (if ok (value plan base u) then 0 else 1 : Nat) ≤
        (if ok (value plan base t) then 0 else 1 : Nat) ∧
      ((if ok (value plan base u) then 0 else 1 : Nat) =
        (if ok (value plan base t) then 0 else 1 : Nat) → t ≤ u) :=
    Capacity.peakBy_spec () plan (failure base ok) u
  unfold firstFailure?
  change match (if ok (value plan base t) then none else some t) with
    | none => ∀ u, ok (value plan base u) = true
    | some u => ok (value plan base u) = false ∧ ∀ v < u, ok (value plan base v) = true
  cases h : ok (value plan base t) with
  | true =>
    simp only [ite_true]
    intro u
    have := (peak u).1
    simpa [h] using this
  | false =>
    simp only [Bool.false_eq_true,ite_false,h,true_and]
    intro u lt
    have := (peak u).2
    cases hu : ok (value plan base u)
    · exact False.elim (Nat.not_le.mpr lt (this (by simp [h,hu])))
    · rfl

end Stats
end TimedEffect
end Gamelib
