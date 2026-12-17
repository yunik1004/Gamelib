import Gamelib.Simulation.Dynamics.Basic
import Std.Data.HashMap

namespace Gamelib

/-- Retain the first accepted value for each caller-defined request key. -/
structure ReceiptBook (K V : Type) [DecidableEq K] [Hashable K] where
  entries : Std.HashMap K V := ∅

namespace ReceiptBook

inductive Event (K V : Type) where
  | rejected (key : K)
  | accepted (key : K) (value : V)
  | replayed (key : K) (value : V)
  deriving Repr, DecidableEq

variable {K A V : Type}

def Event.key : Event K V → K
  | .accepted k _ | .replayed k _ | .rejected k => k

def Event.fresh : Event K V → Option (K × V)
  | .accepted k v => some (k,v)
  | _ => none

variable [DecidableEq K] [Hashable K] (book : ReceiptBook K V) (check : K → A → Option V)

def lookup (k : K) := book.entries[k]?

/-- A retry returns the stored value without evaluating the new payload. -/
def submit (x : K × A) : ReceiptBook K V × Event K V :=
  match book.lookup x.1 with
  | some v => (book,.replayed x.1 v)
  | none =>
    match check x.1 x.2 with
    | some v => (⟨book.entries.insert x.1 v⟩,.accepted x.1 v)
    | none => (book,.rejected x.1)

theorem replayed {k : K} {v : V} (stored : book.lookup k = some v) (a : A) :
    book.submit check (k,a) = (book,.replayed k v) := by
  simp [submit,stored]

def system : System (ReceiptBook K V) (K × A) (Event K V) :=
  ⟨book,fun b x => let (next,event) := b.submit check x; some ⟨next,[event]⟩⟩

private def scan (b : ReceiptBook K V) (rev : List (Event K V)) : List (K × A) → Change (ReceiptBook K V) (Event K V)
  | [] => ⟨b,rev.reverse⟩
  | x :: xs =>
    let (next,event) := b.submit check x
    scan next (event :: rev) xs

/-- Process a batch in order, emitting one outcome per request. -/
def run (xs : List (K × A)) := book.scan check [] xs

private theorem scan_prior (prior : List (Event K V)) (xs : List (K × A)) :
    book.scan check prior xs =
      ⟨(book.run check xs).state,prior.reverse ++ (book.run check xs).signals⟩ := by
  induction xs generalizing book prior with
  | nil => simp [run,scan]
  | cons x xs ih =>
    simp only [run,scan]
    rw [ih _ (_ :: prior),ih _ [_]]
    simp

theorem run_cons (x : K × A) (xs : List (K × A)) :
    book.run check (x :: xs) =
      let (next,event) := book.submit check x
      let tail := next.run check xs
      ⟨tail.state,event :: tail.signals⟩ := by
  unfold run
  rw [scan]
  cases book.submit check x
  dsimp only
  rw [scan_prior]
  simp [run]

theorem reply_keys (xs : List (K × A)) :
    (book.run check xs).signals.map Event.key = xs.map Prod.fst := by
  induction xs generalizing book with
  | nil => rfl
  | cons x xs ih =>
    rw [run_cons]
    simp only [submit]
    split
    · simp [Event.key,ih]
    · split <;> simp [Event.key,ih]

theorem run_append (xs ys : List (K × A)) :
    book.run check (xs ++ ys) =
      let first := book.run check xs
      let second := first.state.run check ys
      ⟨second.state,first.signals ++ second.signals⟩ := by
  induction xs generalizing book with
  | nil => simp [run,scan]
  | cons x xs ih => simp [run_cons,ih]

theorem system_run (xs : List (K × A)) :
    (book.system check).runFrom book xs = some (book.run check xs) := by
  suffices ∀ b, (book.system check).runFrom b xs = some (b.run check xs) from this book
  induction xs with
  | nil => intro b; rfl
  | cons x xs ih =>
    intro b
    rw [System.runFrom,run_cons]
    simp only [system] at ih ⊢
    simp [ih]

/-- The initial receipt takes priority. Otherwise use the first valid
request with this key, skipping any earlier rejected attempts. -/
theorem lookup_run (xs : List (K × A)) (k : K) :
    (book.run check xs).state.lookup k = (book.lookup k).or
      (xs.findSome? fun x => if x.1 = k then check x.1 x.2 else none) := by
  induction xs generalizing book with
  | nil => cases h : book.lookup k <;> simp [run,scan,h,Option.or,List.findSome?]
  | cons x xs ih =>
    rw [run_cons]
    simp only [submit,List.findSome?_cons]
    split
    · rename_i seen
      rw [ih]
      by_cases eq : x.1 = k
      · subst k; simp [seen,Option.or]
      · simp [eq]
    · rename_i unseen
      split
      · rename_i ok
        rw [ih]
        simp only [lookup,Std.HashMap.getElem?_insert,beq_iff_eq]
        by_cases eq : x.1 = k
        · subst k; simp [lookup] at unseen; simp [unseen,ok,Option.or]
        · simp [eq]
      · rename_i bad
        rw [ih]
        simp [bad]

/-- Only these entries should trigger a new effect, in acceptance order. -/
def fresh (xs : List (K × A)) := (book.run check xs).signals.filterMap Event.fresh

theorem mem_fresh (xs : List (K × A)) (k : K) (v : V) :
    (k,v) ∈ book.fresh check xs ↔
      book.lookup k = none ∧ (book.run check xs).state.lookup k = some v := by
  induction xs generalizing book with
  | nil => simp [fresh,run,scan]; grind
  | cons x xs ih =>
    unfold fresh at *
    rw [run_cons]
    simp only [submit]
    split
    · simp only [List.filterMap_cons,Event.fresh,ih]
    · rename_i empty
      split
      · rename_i w good
        let next : ReceiptBook K V := ⟨book.entries.insert x.1 w⟩
        have get : next.lookup k = if x.1 = k then some w else book.lookup k := by
          simp [next,lookup,Std.HashMap.getElem?_insert]
        by_cases eq : x.1 = k
        · subst k
          have stays : (next.run check xs).state.lookup x.1 = some w := by
            rw [lookup_run,get]; simp [Option.or]
          simp only [List.filterMap_cons,Event.fresh,List.mem_cons,ih,empty]
          unfold next at stays get
          simp [stays,get,eq_comm]
        · simp only [List.filterMap_cons,Event.fresh,List.mem_cons,ih]
          simp [Ne.symm eq,lookup,Std.HashMap.getElem?_insert,eq]
      · simp only [List.filterMap_cons,Event.fresh,ih]

theorem fresh_nodup (xs : List (K × A)) : ((book.fresh check xs).map Prod.fst).Nodup := by
  induction xs generalizing book with
  | nil => simp [fresh,run,scan]
  | cons x xs ih =>
    rw [fresh,run_cons]
    simp only [submit]
    split
    · exact ih _
    · split
      · rename_i w good
        let next : ReceiptBook K V := ⟨book.entries.insert x.1 w⟩
        change (x.1 :: (next.fresh check xs).map Prod.fst).Nodup
        refine List.nodup_cons.mpr ⟨?_,ih next⟩
        intro mem
        obtain ⟨⟨k,v⟩,hk,eq⟩ := List.mem_map.mp mem
        have := ((next.mem_fresh check xs k v).mp hk).1
        simp [next,lookup,show k = x.1 from eq] at this
      · exact ih _

theorem retry (xs : List (K × A)) :
    (book.run check xs).state.fresh check xs = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨k,v⟩ mem
  obtain ⟨noneYet,now⟩ := (mem_fresh _ _ _ _ _).mp mem
  rw [lookup_run] at noneYet
  rw [lookup_run,lookup_run] at now
  cases h : book.lookup k <;> simp [h,Option.or] at noneYet now
  grind

theorem fresh_append (xs ys : List (K × A)) :
    book.fresh check (xs ++ ys) =
      book.fresh check xs ++ (book.run check xs).state.fresh check ys := by
  simp [fresh,run_append]

theorem unchanged {xs : List (K × A)} (noneNew : book.fresh check xs = []) :
    (book.run check xs).state = book := by
  induction xs generalizing book with
  | nil => rfl
  | cons x xs ih =>
    rw [fresh,run_cons] at noneNew
    rw [run_cons]
    cases h : book.lookup x.1 with
    | some v =>
      simp [submit,h,Event.fresh] at noneNew ⊢
      apply ih book
      simpa [fresh,Event.fresh] using noneNew
    | none =>
      cases hit : check x.1 x.2 with
      | some v => simp [submit,h,hit,Event.fresh] at noneNew
      | none =>
        simp [submit,h,hit,Event.fresh] at noneNew ⊢
        apply ih book
        simpa [fresh,Event.fresh] using noneNew

theorem retry_state (xs : List (K × A)) :
    ((book.run check xs).state.run check xs).state = (book.run check xs).state :=
  unchanged _ _ (book.retry check xs)

structure Conflict (K V : Type) where
  key : K
  existing : V
  incoming : V
  deriving Repr, DecidableEq

variable [DecidableEq V] (other : ReceiptBook K V)

/-- Collect every key with two different accepted values. Hash table
traversal determines the order of the reported conflicts. -/
def conflicts : List (Conflict K V) :=
  other.entries.toList.filterMap fun (k,v) =>
    match book.lookup k with
    | some u => if u = v then none else some ⟨k,u,v⟩
    | none => none

theorem mem_conflicts (k : K) (u v : V) :
    ⟨k,u,v⟩ ∈ book.conflicts other ↔
      book.lookup k = some u ∧ other.lookup k = some v ∧ u ≠ v := by
  rw [conflicts,List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,w⟩,mem,hit⟩
    have stored := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
    dsimp only at hit
    split at hit
    · split at hit
      · contradiction
      · cases hit
        exact ⟨by assumption,stored,by assumption⟩
    · contradiction
  · rintro ⟨left,right,ne⟩
    exact ⟨(k,v),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr right,by simp [left,ne]⟩

def Compatible : Prop :=
  ∀ k u v, book.lookup k = some u → other.lookup k = some v → u = v

theorem conflicts_empty : book.conflicts other = [] ↔ book.Compatible other := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro clean k u v left right
    by_cases eq : u = v
    · exact eq
    · exact False.elim (clean _ ((book.mem_conflicts other k u v).mpr ⟨left,right,eq⟩))
  · rintro ok ⟨k,u,v⟩ mem
    obtain ⟨left,right,ne⟩ := (book.mem_conflicts other k u v).mp mem
    exact ne (ok k u v left right)

/-- Reject the whole merge on conflict. On success, signals contain only
new receipts, in hash table order. -/
def merge : Except (List (Conflict K V)) (Change (ReceiptBook K V) (K × V)) :=
  match book.conflicts other with
  | [] => .ok ⟨⟨book.entries ∪ other.entries⟩,
      other.entries.toList.filter fun x => (book.lookup x.1).isNone⟩
  | issues => .error issues

theorem merge_iff : (∃ out, book.merge other = .ok out) ↔ book.Compatible other := by
  rw [← conflicts_empty,merge]
  cases book.conflicts other <;> simp

theorem merge_error_iff (issues : List (Conflict K V)) :
    book.merge other = .error issues ↔ issues = book.conflicts other ∧ issues ≠ [] := by
  rw [merge]
  cases book.conflicts other <;> simp <;> grind

variable {book other} {out : Change (ReceiptBook K V) (K × V)}

theorem lookup_merge (ok : book.merge other = .ok out) (k : K) :
    out.state.lookup k = (book.lookup k).or (other.lookup k) ∧
    out.state.lookup k = (other.lookup k).or (book.lookup k) := by
  have agrees := (book.merge_iff other).mp ⟨out,ok⟩
  rw [merge,(book.conflicts_empty other).mpr agrees] at ok
  cases ok
  simp only [lookup,Std.HashMap.getElem?_union] at *
  cases a : book.entries[k]? <;> cases b : other.entries[k]? <;> simp [Option.or]
  exact (agrees k _ _ a b).symm

theorem mem_merge (ok : book.merge other = .ok out) (k : K) (v : V) :
    (k,v) ∈ out.signals ↔ book.lookup k = none ∧ other.lookup k = some v := by
  rw [merge] at ok
  split at ok <;> try contradiction
  cases ok
  simp [Std.HashMap.mem_toList_iff_getElem?_eq_some,lookup,and_comm]

theorem merge_nodup (ok : book.merge other = .ok out) :
    (out.signals.map Prod.fst).Nodup := by
  rw [merge] at ok
  split at ok <;> try contradiction
  cases ok
  apply List.pairwise_map.mpr
  exact List.Pairwise.filter _ (Std.HashMap.distinct_keys_toList.imp (by simp))

theorem merge_runs {xs ys : List (K × A)}
    (ok : (book.run check xs).state.merge (book.run check ys).state = .ok out) (k : K) :
    out.state.lookup k = (book.run check (xs ++ ys)).state.lookup k ∧
    out.state.lookup k = (book.run check (ys ++ xs)).state.lookup k := by
  have both := lookup_merge ok k
  simp only [lookup_run,List.findSome?_append] at both ⊢
  cases h : book.lookup k <;> simp [h,Option.or] at both ⊢ <;> exact both

/-- For two batches starting from the same book, order independence of the
stored values is necessary and sufficient. Replies may differ between orders. -/
theorem merge_runs_iff (book : ReceiptBook K V) (xs ys : List (K × A)) :
    (∃ result, (book.run check xs).state.merge (book.run check ys).state = .ok result) ↔
      ∀ k, (book.run check (xs ++ ys)).state.lookup k =
        (book.run check (ys ++ xs)).state.lookup k := by
  constructor
  · rintro ⟨result,ok⟩ k
    obtain ⟨left,right⟩ := merge_runs check ok k
    exact left.symm.trans right
  · intro same
    apply (merge_iff _ _).mpr
    intro k u v left right
    specialize same k
    simp only [lookup_run,List.findSome?_append] at left right same
    cases h : book.lookup k <;> simp [h] at left right same
    · simpa [left,right] using same
    · exact left.symm.trans right

/-- Importing the same book again emits no further new receipts. -/
theorem merge_retry (ok : book.merge other = .ok out) :
    ∃ again, out.state.merge other = .ok again ∧ again.signals = [] := by
  have stored (k : K) (v : V) (h : other.lookup k = some v) :
      out.state.lookup k = some v := by
    rw [(lookup_merge ok k).2,h]
    rfl
  have agree : out.state.Compatible other := by
    intro k u v a b
    exact Option.some.inj (a.symm.trans (stored k v b))
  obtain ⟨again,hit⟩ := (merge_iff _ _).mpr agree
  refine ⟨again,hit,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  rintro ⟨k,v⟩ mem
  obtain ⟨absent,present⟩ := (mem_merge hit k v).mp mem
  rw [stored k v present] at absent
  contradiction

end ReceiptBook
end Gamelib
