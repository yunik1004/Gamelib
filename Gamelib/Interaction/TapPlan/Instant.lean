import Gamelib.Core.Foundation.Types
import Gamelib.Interaction.TapPlan.Basic
import Gamelib.Time.Coverage
import Gamelib.Time.PausePlan

namespace Gamelib.InputCue

variable {K : Type} [DecidableEq K]

namespace TapPlan.Internal

abbrev Blocks (K : Type) := K → List Window

def rests (cs : List (InputCue K)) : Blocks K := fun k =>
  cs.filterMap fun
    | .press _ => none
    | .rest key s => if key = k then some ⟨s.first,s.last+1,by have := s.ordered; omega⟩ else none

def Free (bs : Blocks K) (xs : Timeline Nat K) : Prop :=
  ∀ x ∈ xs, ∀ w ∈ bs x.event, ¬w.active x.atTime

theorem free_rests (cs : List (InputCue K)) (xs : Timeline Nat K) :
    Free (rests cs) xs ↔ ∀ x ∈ xs, ∀ s, rest x.event s ∈ cs → ¬s.contains x.atTime := by
  constructor
  · intro free x mem s row hit
    have := s.ordered
    let w : Window := ⟨s.first,s.last+1,by omega⟩
    have inList : w ∈ rests cs x.event := List.mem_filterMap.mpr
      ⟨.rest x.event s,row,by simp [w]⟩
    exact free x mem w inList (by simpa [w,Window.active,Interval.contains,Nat.lt_succ_iff] using hit)
  · intro legal x mem w hw active
    obtain ⟨c,row,eq⟩ := List.mem_filterMap.mp hw
    cases c with
    | press _ => contradiction
    | rest key s =>
      simp only at eq
      split at eq <;> try contradiction
      rename_i h
      subst key
      cases eq
      exact legal x mem s row (by simpa [Window.active,Interval.contains,Nat.lt_succ_iff] using active)

end TapPlan.Internal

open TapPlan.Internal

private def reserve (bs : Blocks K) (p : Prompt K) (t : Nat) : Blocks K := fun k =>
  if h : k = p.key ∧ p.start < t then ⟨p.start,t,h.2⟩ :: bs k else bs k

private theorem free_reserve (bs : Blocks K) (p : Prompt K) (t : Nat) (xs : Timeline Nat K) :
    Free (reserve bs p t) xs ↔ Free bs xs ∧
      ∀ x ∈ xs, x.event = p.key → p.start ≤ x.atTime → t ≤ x.atTime := by
  constructor
  · intro free
    constructor
    · intro x m w hw
      apply free x m
      unfold reserve
      split <;> simp [hw]
    · intro x m same lo
      apply Nat.le_of_not_gt
      intro bad
      have lt : p.start < t := by omega
      exact free x m ⟨p.start,t,lt⟩ (by simp [reserve,same,lt])
        (by simp [Window.active,lo,bad])
  · rintro ⟨free,after⟩ x m w hw
    unfold reserve at hw
    split at hw
    · rename_i h
      rcases List.mem_cons.mp hw with rfl | old
      · have := after x m h.1
        simp [Window.active]
        omega
      exact free x m w old
    exact free x m w hw

private def solve (bs : Blocks K) (row : Nat) :
    List (InputCue K) → Except Nat (Timeline Nat K)
  | [] => .ok []
  | .rest .. :: cs => solve bs (row+1) cs
  | .press p :: cs =>
    let t := Window.coveredUntil (bs p.key) p.target.first
    if t ≤ p.target.last then
      match solve (reserve bs p t) (row+1) cs with
      | .ok xs => .ok (⟨t,p.key⟩ :: xs)
      | .error i => .error i
    else .error row

-- Moving a chosen tap earlier shortens the interval it reserves against later rows.
private theorem earliest (bs : Blocks K) (p : Prompt K) (cs : List (InputCue K))
    (xs : Timeline Nat K) (ok : Matches (.press p :: cs) xs) (free : Free bs xs) :
    let t := Window.coveredUntil (bs p.key) p.target.first
    t ≤ p.target.last ∧ Matches cs xs.tail ∧ Free (reserve bs p t) xs.tail := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨same,⟨lo,hi⟩,after,tail⟩ := ok
    obtain ⟨_,cover,_⟩ := Window.coveredUntil_spec (bs p.key) p.target.first
    have le : Window.coveredUntil (bs p.key) p.target.first ≤ x.atTime := by
      apply Nat.le_of_not_gt
      intro earlier
      obtain ⟨w,m,h⟩ := cover x.atTime lo earlier
      exact free x (by simp) w (by rw [same]; exact m) h
    exact ⟨Nat.le_trans le hi,tail,(free_reserve ..).mpr
      ⟨fun y m => free y (List.mem_cons_of_mem _ m),
       fun y m key start => Nat.le_trans le (after y m key start)⟩⟩

private theorem solve_spec (bs : Blocks K) (row : Nat) (cs : List (InputCue K)) :
    match solve bs row cs with
    | .ok xs => Matches cs xs ∧ Free bs xs
    | .error i => row ≤ i ∧ i < row + cs.length ∧ ∀ xs, Matches cs xs → ¬Free bs xs := by
  induction cs generalizing bs row with
  | nil => simp [solve,Matches,Free]
  | cons c cs ih =>
    cases c with
    | rest k s =>
      have tail := ih bs (row+1)
      rw [solve]
      cases h : solve bs (row+1) cs <;> rw [h] at tail <;> simp only [Matches,List.length_cons]
      · exact ⟨by omega,by omega,tail.2.2⟩
      · exact tail
    | press p =>
      let t := Window.coveredUntil (bs p.key) p.target.first
      have tail := ih (reserve bs p t) (row+1)
      rw [solve]
      by_cases hi : t ≤ p.target.last
      · rw [ite_eq_left hi]
        cases h : solve (reserve bs p t) (row+1) cs with
        | error i =>
          rw [h] at tail
          simp only [List.length_cons]
          refine ⟨by omega,by omega,?_⟩
          intro xs valid free
          obtain ⟨_,ok,allowed⟩ := earliest bs p cs xs valid free
          exact tail.2.2 _ ok allowed
        | ok xs =>
          rw [h] at tail
          simp only [Matches]
          obtain ⟨lo,_,outside⟩ := Window.coveredUntil_spec (bs p.key) p.target.first
          obtain ⟨free,after⟩ := (free_reserve ..).mp tail.2
          refine ⟨⟨trivial,⟨lo,hi⟩,after,tail.1⟩,?_⟩
          intro y m
          rcases List.mem_cons.mp m with rfl | mem
          · exact outside
          exact free y mem
      · rw [ite_eq_right hi]
        simp only [List.length_cons]
        exact ⟨by omega,by omega,fun xs ok free => hi (earliest bs p cs xs ok free).1⟩

/-- Plan taps in chart order, or report the zero-based press row that runs out of ticks. -/
def plan (cs : List (InputCue K)) := solve (rests cs) 0 cs

theorem plan_spec (cs : List (InputCue K)) :
    match plan cs with
    | .ok xs => Fits cs xs
    | .error i => i < cs.length ∧ ∀ xs, ¬ Fits cs xs := by
  have h := solve_spec (rests cs) 0 cs
  unfold plan
  cases eq : solve (rests cs) 0 cs <;> rw [eq] at h
  · exact ⟨by simpa using h.2.1,fun xs fit => h.2.2 xs fit.1 ((free_rests ..).mpr fit.2)⟩
  · exact ⟨h.1,(free_rests ..).mp h.2⟩

theorem plan_iff (cs : List (InputCue K)) :
    (plan cs).toOption.isSome ↔ ∃ xs, Fits cs xs := by
  have spec := plan_spec cs
  cases h : plan cs with
  | error i =>
    rw [h] at spec
    simp [Except.toOption,spec.2]
  | ok xs =>
    rw [h] at spec
    exact iff_of_true rfl ⟨xs,spec⟩

theorem plan_fits {cs : List (InputCue K)} {xs : Timeline Nat K}
    (ok : plan cs = .ok xs) : Fits cs xs := by
  have spec := plan_spec cs
  rw [ok] at spec
  exact spec

private abbrev Gates (K : Type) := List (K × Nat)

private def ready (gs : Gates K) (k : K) := (gs.lookup k).getD 0

private def update (k : K) (t : Nat) : Gates K → Gates K
  | [] => [(k,t)]
  | (a,v)::gs => if a = k then (k,t)::gs else (a,v)::update k t gs

private theorem ready_cons (gs : Gates K) (k : K) (t : Nat) (a : K) :
    ready ((k,t)::gs) a = if a = k then t else ready gs a := by
  by_cases h : a = k
  · subst a; simp [ready]
  simp [ready,List.lookup_cons,beq_eq_false_iff_ne.mpr h,h]

private theorem ready_update (gs : Gates K) (k : K) (t : Nat) (a : K) :
    ready (update k t gs) a = if a = k then t else ready gs a := by
  induction gs with
  | nil => exact ready_cons ..
  | cons x gs ih =>
    obtain ⟨b,v⟩ := x
    rw [update]
    split
    · subst b
      simp only [ready_cons]
      split <;> rfl
    · simp only [ready_cons,ih]
      grind

private def advance (floor : Gates K) (p : Prompt K) :=
  update p.key (max (ready floor p.key) p.start) floor

-- For each key, a later target must start at or after all earlier observation starts.
private def forward (floor : Gates K) : List (InputCue K) → Bool
  | [] => true
  | .rest .. :: cs => forward floor cs
  | .press p :: cs => ready floor p.key ≤ p.target.first && forward (advance floor p) cs

private theorem forward_bound (floor : Gates K) (cs : List (InputCue K)) (ok : forward floor cs)
    (xs : Timeline Nat K) (hit : Matches cs xs) : ∀ x ∈ xs, ready floor x.event ≤ x.atTime := by
  induction cs generalizing floor xs with
  | nil => simp [Matches] at hit; simp [hit]
  | cons c cs ih =>
    cases c with
    | rest => exact ih floor ok xs hit
    | press p =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        simp only [forward,Bool.and_eq_true,decide_eq_true_eq] at ok
        intro y mem
        rcases List.mem_cons.mp mem with rfl | m
        · rw [hit.1]
          exact Nat.le_trans ok.1 hit.2.1.1
        have h := ih _ ok.2 xs hit.2.2.2 y m
        rw [advance,ready_update] at h
        split at h
        · rename_i same
          rw [same]
          omega
        exact h

private def Available (gs : Gates K) (xs : Timeline Nat K) :=
  ∀ x ∈ xs, ready gs x.event ≤ x.atTime

private def sweep (gap : K → Nat) (next : K → Nat → Nat) (gs : Gates K) :
    List (InputCue K) → Option (Timeline Nat K)
  | [] => some []
  | .rest .. :: cs => sweep gap next gs cs
  | .press p :: cs =>
    let t := next p.key (max p.target.first (ready gs p.key))
    if t ≤ p.target.last then
      (sweep gap next (update p.key (t+gap p.key) gs) cs).map (⟨t,p.key⟩ :: ·)
    else none

private def Valid (gap : K → Nat) (bs : Blocks K) (gs : Gates K)
    (cs : List (InputCue K)) (xs : Timeline Nat K) :=
  Matches cs xs ∧ Free bs xs ∧ Spaced gap xs ∧ Available gs xs

private theorem sweep_spec (gap : K → Nat) (bs : Blocks K) (gs : Gates K)
    (floor : Gates K) (cs : List (InputCue K)) (ok : forward floor cs) :
    match sweep gap (fun k => Window.coveredUntil (bs k)) gs cs with
    | some xs => Valid gap bs gs cs xs
    | none => ∀ xs, ¬Valid gap bs gs cs xs := by
  induction cs generalizing floor gs with
  | nil => simp [sweep,Valid,Matches,Free,Spaced,Available]
  | cons c cs ih =>
    cases c with
    | rest =>
      rw [sweep]
      have h := ih gs floor ok
      cases eq : sweep gap (fun k => Window.coveredUntil (bs k)) gs cs <;> rw [eq] at h <;> exact h
    | press p =>
      simp only [forward,Bool.and_eq_true,decide_eq_true_eq] at ok
      let t := Window.coveredUntil (bs p.key) (max p.target.first (ready gs p.key))
      let gs' := update p.key (t+gap p.key) gs
      obtain ⟨lo,cover,free⟩ := Window.coveredUntil_spec (bs p.key)
        (max p.target.first (ready gs p.key))
      have necessary (xs : Timeline Nat K) (valid : Valid gap bs gs (.press p :: cs) xs) :
          t ≤ p.target.last ∧ Valid gap bs gs' cs xs.tail := by
        cases xs with
        | nil => exact False.elim valid.1
        | cons x xs =>
          obtain ⟨⟨key,target,priority,tail⟩,allowed,space,above⟩ := valid
          obtain ⟨dist,sep⟩ := List.pairwise_cons.mp space
          have avail := above x (by simp)
          rw [key] at avail dist
          have first : t ≤ x.atTime := by
            apply Nat.le_of_not_gt
            intro bad
            obtain ⟨w,m,h⟩ := cover _ (Nat.max_le.mpr ⟨target.1,avail⟩) bad
            exact allowed x (by simp) w (by rw [key]; exact m) h
          refine ⟨Nat.le_trans first target.2,tail,fun y m => allowed y (List.mem_cons_of_mem _ m),sep,?_⟩
          intro y mem
          unfold gs'
          rw [ready_update]
          split
          · rename_i same
            have prior := forward_bound _ _ ok.2 xs tail y mem
            rw [advance,ready_update,ite_eq_left same] at prior
            have := priority y mem same (by omega)
            have := dist y mem same
            omega
          exact above y (List.mem_cons_of_mem _ mem)
      rw [sweep]
      by_cases hi : t ≤ p.target.last
      · rw [ite_eq_left hi]
        have tail := ih gs' _ ok.2
        cases eq : sweep gap (fun k => Window.coveredUntil (bs k)) gs' cs <;> rw [eq] at tail
        · exact fun xs h => tail _ (necessary xs h).2
        · rename_i xs
          obtain ⟨matchTail,clean,sep,avail⟩ := tail
          have after (y : Timed Nat K) (m : y ∈ xs) : (if y.event = p.key then t+gap p.key
              else ready gs y.event) ≤ y.atTime := by
            rw [← ready_update]
            exact avail y m
          refine ⟨⟨rfl,⟨Nat.le_trans (Nat.le_max_left ..) lo,hi⟩,?_,matchTail⟩,?_,
            List.pairwise_cons.mpr ⟨?_,sep⟩,?_⟩
          · intro y m same _
            have := after y m
            rw [ite_eq_left same] at this
            exact Nat.le_trans (Nat.le_add_right ..) this
          · intro y mem
            rcases List.mem_cons.mp mem with rfl | m
            · exact free
            exact clean y m
          · intro y m same
            exact Or.inl (by simpa only [ite_eq_left same] using after y m)
          · intro y mem
            rcases List.mem_cons.mp mem with rfl | m
            · exact Nat.le_trans (Nat.le_max_right ..) lo
            have := after y m
            split at this
            · rename_i same
              rw [same]
              omega
            exact this
      · rw [ite_eq_right hi]
        exact fun xs h => hi (necessary xs h).1

private abbrev Calendar (K : Type) := List (K × (Nat → Nat))

private def calendars (bs : Blocks K) (keys : List K) : Calendar K :=
  keys.map fun k =>
    let idx := (PausePlan.prepare (bs k)).index
    (k,idx.nextFree)

private def availableAt (bs : Blocks K) (cache : Calendar K) (k : K) (t : Nat) : Nat :=
  match cache.lookup k with
  | some next => next t
  | none => Window.coveredUntil (bs k) t

private theorem availableAt_eq (bs : Blocks K) (keys : List K) :
    availableAt bs (calendars bs keys) = fun k => Window.coveredUntil (bs k) := by
  funext k t
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : k = x
    · subst x
      simp [availableAt,calendars,PausePlan.Index.nextFree_eq]
    · simp only [availableAt,calendars,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr h]
      exact ih

def TapPlan.Internal.pressKeys (cs : List (InputCue K)) :=
  (cs.filterMap fun
    | .press p => some p.key
    | .rest .. => none).eraseDups

-- Above the latest observation start, earlier reservations form a single lower bound.
private def Summarizes (base current : Blocks K) (floor gs : Gates K) : Prop :=
  ∀ k t, ready floor k ≤ t →
    ((∃ w ∈ current k, w.active t) ↔ t < ready gs k ∨ ∃ w ∈ base k, w.active t)

private theorem Summarizes.next {base current : Blocks K} {floor gs : Gates K}
    (h : Summarizes base current floor gs) (k : K) (a : Nat) (lo : ready floor k ≤ a) :
    Window.coveredUntil (current k) a =
      Window.coveredUntil (base k) (max a (ready gs k)) := by
  apply Nat.le_antisymm
  · apply (Window.coveredUntil_iff ..).mpr
    intro t low high
    have hit := (Window.coveredUntil_spec (current k) a).2.1 t (by omega) high
    exact ((h k t (by omega)).mp hit).resolve_left (by omega)
  · apply (Window.coveredUntil_iff ..).mpr
    intro t low high
    apply (h k t (by omega)).mpr
    by_cases early : t < ready gs k
    · exact Or.inl early
    exact Or.inr ((Window.coveredUntil_spec (base k) _).2.1 t (by omega) high)

private theorem Summarizes.step {base current : Blocks K} {floor gs : Gates K}
    (h : Summarizes base current floor gs) (p : Prompt K) (u : Nat)
    (le : ready gs p.key ≤ u) :
    Summarizes base (reserve current p u) (advance floor p) (update p.key u gs) := by
  intro k t lo
  simp only [advance,ready_update] at lo
  rw [ready_update]
  by_cases same : k = p.key
  · subst k
    simp only [↓reduceIte] at lo ⊢
    have old := h p.key t (by omega)
    by_cases lt : p.start < u
    · simp only [reserve,lt,and_self,↓reduceDIte,List.mem_cons,or_and_right,exists_or,
        exists_eq_left,old]
      simp only [Window.active]
      grind
    simp only [reserve,lt,and_false,↓reduceDIte,old]
    grind
  simp only [reserve,same,false_and,↓reduceDIte,↓reduceIte] at lo ⊢
  exact h k t lo

private def collect (gap : K → Nat) (next : K → Nat → Nat) (gs : Gates K) (row : Nat)
    (acc : Timeline Nat K) : List (InputCue K) → Except Nat (Timeline Nat K)
  | [] => .ok acc.reverse
  | .rest .. :: cs => collect gap next gs (row+1) acc cs
  | .press p :: cs =>
    let t := next p.key (max p.target.first (ready gs p.key))
    if t ≤ p.target.last then
      collect gap next (update p.key (t+gap p.key) gs) (row+1) (⟨t,p.key⟩ :: acc) cs
    else .error row

-- Both ordered planners accumulate taps in reverse so each press takes a tail call.
private theorem collect_sweep (gap : K → Nat) (next : K → Nat → Nat) (gs : Gates K)
    (row : Nat) (acc : Timeline Nat K) (cs : List (InputCue K)) :
    (collect gap next gs row acc cs).toOption =
      (sweep gap next gs cs).map (acc.reverse ++ ·) := by
  induction cs generalizing gs row acc with
  | nil => simp [collect,sweep,Except.toOption]
  | cons c cs ih =>
    cases c with
    | rest => exact ih gs (row+1) acc
    | press p =>
      rw [collect,sweep]
      split
      · rw [ih]
        simp [Function.comp_def]
      rfl

private theorem collect_eq (base current : Blocks K) (floor gs : Gates K) (row : Nat)
    (acc : Timeline Nat K) (cs : List (InputCue K)) (ok : forward floor cs)
    (h : Summarizes base current floor gs) :
    collect (fun _ => 0) (fun k => Window.coveredUntil (base k)) gs row acc cs =
      (solve current row cs).map (acc.reverse ++ ·) := by
  induction cs generalizing current floor gs row acc with
  | nil => simp [collect,solve,Except.map]
  | cons c cs ih =>
    cases c with
    | rest k s => exact ih current floor gs (row+1) acc ok h
    | press p =>
      simp only [forward,Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [collect,solve,h.next _ _ ok.1]
      let t := Window.coveredUntil (base p.key) (max p.target.first (ready gs p.key))
      have le : ready gs p.key ≤ t :=
        Nat.le_trans (Nat.le_max_right ..) (Window.coveredUntil_spec ..).1
      by_cases hi : t ≤ p.target.last
      · rw [ite_eq_left hi,ite_eq_left hi,Nat.add_zero,ih _ _ _ _ _ ok.2 (h.step p t le)]
        cases solve (reserve current p t) (row+1) cs <;> simp [Except.map]
      rw [ite_eq_right hi,ite_eq_right hi]
      rfl

private def planFast (cs : List (InputCue K)) :=
  if forward [] cs then
    let bs := rests cs
    collect (fun _ => 0) (availableAt bs (calendars bs (pressKeys cs))) [] 0 [] cs
  else solve (rests cs) 0 cs

@[csimp] private theorem plan_eq : @plan = @planFast := by
  funext K inst cs
  unfold planFast
  split
  · rename_i ok
    have h : Summarizes (rests cs) (rests cs) [] [] := by
      intro k t _
      simp [ready]
    simp only [availableAt_eq,collect_eq _ _ _ _ _ _ _ ok h,plan]
    cases solve (rests cs) 0 cs <;> rfl
  rfl

namespace TapPlan.Internal

def ordered (cs : List (InputCue K)) := forward [] cs

def inOrder (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K)) :=
  let cache := calendars bs (pressKeys cs)
  (collect gap (availableAt bs cache) [] 0 [] cs).toOption

theorem inOrder_spec (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K))
    (h : ordered cs) :
    match inOrder gap bs cs with
    | some xs => Matches cs xs ∧ Free bs xs ∧ Spaced gap xs
    | none => ∀ xs, Matches cs xs → Free bs xs → ¬Spaced gap xs := by
  simp [inOrder,availableAt_eq,collect_sweep]
  have spec := sweep_spec gap bs [] [] cs h
  cases eq : sweep gap (fun k => Window.coveredUntil (bs k)) [] cs <;> rw [eq] at spec
  · exact fun xs ok free sep => spec xs ⟨ok,free,sep,fun _ _ => Nat.zero_le _⟩
  · exact ⟨spec.1,spec.2.1,spec.2.2.1⟩

end TapPlan.Internal

end Gamelib.InputCue
