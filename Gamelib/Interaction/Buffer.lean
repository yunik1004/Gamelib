import Gamelib.Simulation.Dynamics.Basic
import Gamelib.Time.Spacetime.Basic

namespace Gamelib.InputBuffer

inductive Input (A : Type) where
  | submit (action : A)
  | tick
  | cancel
  deriving Repr, DecidableEq

structure State (S A : Type) where
  game : S
  now : Nat := 0
  pending : Timeline Nat A := []
  deriving Repr

inductive Outcome (E : Type) where
  | executed (signals : List E)
  | expired
  | overflow
  | cancelled
  deriving Repr, DecidableEq

structure Report (A E : Type) where
  request : Timed Nat A
  atTime : Nat
  outcome : Outcome E
  deriving Repr

variable {S A E : Type} (game : System S (Timed Nat A) E)
  (lifetime : A → Nat) (capacity : Nat)

/-- Project the actions the game received, with execution timestamps. -/
def Report.action? (r : Report A E) : Option (Timed Nat A) :=
  match r.outcome with
  | .executed _ => some ⟨r.atTime,r.request.event⟩
  | _ => none

def Report.signals (r : Report A E) : List E :=
  match r.outcome with
  | .executed events => events
  | _ => []

def submitted (input : Timed Nat (Input A)) : Option (Timed Nat A) :=
  match input.event with
  | .submit a => some ⟨input.atTime,a⟩
  | _ => none

/-- Select the first accepted action, retaining blocked requests in arrival order. -/
def select (s : S) (t : Nat) :
    Timeline Nat A → Option (Timed Nat A × Change S E) × Timeline Nat A
  | [] => (none,[])
  | x :: xs =>
    match game.step s ⟨t,x.event⟩ with
    | some out => (some (x,out),xs)
    | none =>
      let rest := select s t xs
      (rest.1,x :: rest.2)

-- A blocked prefix may span the entire queue. Keep it reversed until selection ends.
private def selectLoop (s : S) (t : Nat) (blocked : Timeline Nat A) :
    Timeline Nat A → Option (Timed Nat A × Change S E) × Timeline Nat A
  | [] => (none,blocked.reverse)
  | x :: xs =>
    match game.step s ⟨t,x.event⟩ with
    | some out => (some (x,out),blocked.reverseAux xs)
    | none => selectLoop s t (x :: blocked) xs

private def selectTR (s : S) (t : Nat) := selectLoop game s t []

@[csimp] private theorem select_fast : @select = @selectTR := by
  funext S A E game s t xs
  have loop (blocked : Timeline Nat A) :
      selectLoop game s t blocked xs =
        ((select game s t xs).1,blocked.reverse ++ (select game s t xs).2) := by
    induction xs generalizing blocked with
    | nil => simp [selectLoop,select]
    | cons x xs ih =>
      rw [selectLoop,select]
      cases game.step s ⟨t,x.event⟩ <;> simp [ih]
  simpa [selectTR] using (loop []).symm

theorem select_spec (s : S) (t : Nat) (xs : Timeline Nat A) :
    let result := select game s t xs
    match result.1 with
    | none => result.2 = xs ∧ ∀ x ∈ xs, game.step s ⟨t,x.event⟩ = none
    | some (x,out) =>
      ∃ before after, xs = before ++ x :: after ∧ result.2 = before ++ after ∧
        (∀ y ∈ before, game.step s ⟨t,y.event⟩ = none) ∧ game.step s ⟨t,x.event⟩ = some out := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    rw [select]
    cases h : game.step s ⟨t,x.event⟩ with
    | some out => exact ⟨[],xs,rfl,rfl,by simp,h⟩
    | none =>
      obtain ⟨found,rest,eq⟩ : ∃ f r, select game s t xs = (f,r) :=
        ⟨_,_,rfl⟩
      rw [eq] at ih ⊢
      cases found with
      | none =>
        obtain ⟨rfl,all⟩ := ih
        exact ⟨rfl,List.forall_mem_cons.mpr ⟨h,all⟩⟩
      | some pair =>
        obtain ⟨y,out⟩ := pair
        obtain ⟨pre,post,rfl,rfl,all,hit⟩ := ih
        exact ⟨x :: pre,post,rfl,rfl,List.forall_mem_cons.mpr ⟨h,all⟩,hit⟩

private def live (t : Nat) (x : Timed Nat A) := decide (t ≤ x.atTime + lifetime x.event)

private def dropped (t : Nat) (why : Outcome E) (xs : Timeline Nat A) :=
  xs.map fun x => (⟨x,t,why⟩ : Report A E)

-- Classify each request once, preserving the order of both lists.
private def classify (t : Nat) (xs : Timeline Nat A) :=
  (xs.filter (live lifetime t), xs.filter fun x => !live lifetime t x)

private def classifyTR (t : Nat) (xs : Timeline Nat A) :=
  xs.partition (live lifetime t)

@[csimp] private theorem classify_eq : @classify = @classifyTR := by
  funext A lifetime t xs
  rw [classifyTR, List.partition_eq_filter_filter]
  rfl

/-- Expire old requests first. Execute at most one action, then keep the oldest
remaining requests up to capacity. Zero capacity still allows immediate actions. -/
def dispatch (s : S) (t : Nat) (xs : Timeline Nat A) : Change (State S A) (Report A E) :=
  let (current,expired) := classify lifetime t xs
  let (hit,rest) := select game s t current
  let (next,ran) : S × List (Report A E) := match hit with
    | some (x,out) => (out.state,[⟨x,t,.executed out.signals⟩])
    | none => (s,[])
  ⟨⟨next,t,rest.take capacity⟩,
    dropped t .expired expired ++ ran ++ dropped t .overflow (rest.drop capacity)⟩

/-- Each submission or tick offers a single opportunity to execute an action.
Cancel clears the queue without trying any action. -/
def system : System (State S A) (Timed Nat (Input A)) (Report A E) where
  initial := {game := game.initial}
  step s input :=
    if input.atTime < s.now then none else
    match input.event with
    | .cancel => some ⟨⟨s.game,input.atTime,[]⟩,dropped input.atTime .cancelled s.pending⟩
    | _ => some (dispatch game lifetime capacity s.game input.atTime
        (s.pending ++ (submitted input).toList))

private theorem partition (p : Timed Nat A → Bool) (xs : Timeline Nat A) :
    ((xs.filter fun x => !p x) ++ xs.filter p).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h]
    · exact ih
    · exact List.perm_middle.trans (ih.cons x)

theorem dispatch_accounts (s : S) (t : Nat) (xs : Timeline Nat A) :
    let out := dispatch game lifetime capacity s t xs
    (out.signals.map Report.request ++ out.state.pending).Perm xs := by
  let fresh := xs.filter (live lifetime t)
  let expired := xs.filter fun x => !live lifetime t x
  have spec := select_spec game s t fresh
  have reorder (rest : Timeline Nat A) :
      (rest.drop capacity ++ rest.take capacity).Perm rest :=
    List.perm_append_comm.trans (by rw [List.take_append_drop])
  simp only [dispatch, classify]
  obtain ⟨hit,rest,eq⟩ : ∃ h r, select game s t fresh = (h,r) := ⟨_,_,rfl⟩
  rw [eq] at spec ⊢
  apply List.Perm.trans _ (partition (live lifetime t) xs)
  cases hit with
  | none =>
    obtain ⟨rfl,_⟩ := spec
    simpa [dropped,List.map_map,Function.comp_def] using (reorder fresh).append_left expired
  | some pair =>
    obtain ⟨x,out⟩ := pair
    obtain ⟨pre,post,source,left,_⟩ := spec
    have perm : (x :: (rest.drop capacity ++ rest.take capacity)).Perm fresh := by
      rw [source]
      exact ((reorder rest).cons x).trans (by dsimp only at left; rw [left]; exact List.perm_middle.symm)
    simpa [dropped,List.map_map,Function.comp_def] using perm.append_left expired

private theorem dropped_actions (xs : Timeline Nat A) (t : Nat) (why : Outcome E)
    (h : ∀ es, why ≠ .executed es) :
    (dropped t why xs).filterMap Report.action? = [] ∧
    (dropped t why xs).flatMap Report.signals = [] := by
  cases why <;> simp_all [dropped,List.filterMap_map,Report.action?,Report.signals,
    Function.comp_def,List.flatMap_map]

private theorem dispatch_game (s : S) (t : Nat) (xs : Timeline Nat A) :
    let out := dispatch game lifetime capacity s t xs
    game.runFrom s (out.signals.filterMap Report.action?) =
      some ⟨out.state.game,out.signals.flatMap Report.signals⟩ := by
  let fresh := xs.filter (live lifetime t)
  have spec := select_spec game s t fresh
  simp only [dispatch, classify]
  obtain ⟨hit,rest,eq⟩ : ∃ h r, select game s t fresh = (h,r) := ⟨_,_,rfl⟩
  rw [eq] at spec ⊢
  have pre := dropped_actions (E := E) (xs.filter fun x => !live lifetime t x) t .expired (by simp)
  have post := dropped_actions (E := E) (rest.drop capacity) t .overflow (by simp)
  cases hit with
  | none => simp [pre,post,System.runFrom]
  | some pair =>
    obtain ⟨x,out⟩ := pair
    obtain ⟨_,_,_,_,_,h⟩ := spec
    simp [pre,post,Report.action?,Report.signals,System.runFrom,h]

/-- Each submitted occurrence is either reported once or still pending.
Replaying the execution timestamps reproduces both game state and game events. -/
structure Correct (s : State S A) (inputs : Timeline Nat (Input A))
    (out : Change (State S A) (Report A E)) : Prop where
  accounted : (out.signals.map Report.request ++ out.state.pending).Perm
    (s.pending ++ inputs.filterMap submitted)
  replay : game.runFrom s.game (out.signals.filterMap Report.action?) =
    some ⟨out.state.game,out.signals.flatMap Report.signals⟩

private theorem step_correct {s : State S A} {input : Timed Nat (Input A)}
    {out : Change (State S A) (Report A E)}
    (h : (system game lifetime capacity).step s input = some out) :
    Correct game s [input] out := by
  have run (x : Timed Nat (Input A)) :
      Correct game s [x] (dispatch game lifetime capacity s.game x.atTime
        (s.pending ++ (submitted x).toList)) := by
    constructor
    · have eq : [x].filterMap submitted = (submitted x).toList := by
        cases x with
        | mk t e => cases e <;> rfl
      rw [eq]
      exact dispatch_accounts ..
    · exact dispatch_game ..
  simp only [system] at h
  split at h
  · contradiction
  split at h
  · rename_i cancel
    cases h
    have none : submitted input = none := by simp [submitted,cancel]
    have no := dropped_actions (E := E) s.pending input.atTime .cancelled (by simp)
    constructor
    · simp [none,dropped,List.map_map,Function.comp_def]
    · simp [no,System.runFrom]
  · cases h
    exact run input

theorem run_correct {s : State S A} {inputs : Timeline Nat (Input A)}
    {out : Change (State S A) (Report A E)}
    (h : (system game lifetime capacity).runFrom s inputs = some out) :
    Correct game s inputs out := by
  induction inputs generalizing s out with
  | nil =>
    cases h
    constructor <;> simp [System.runFrom]
  | cons x xs ih =>
    rw [System.runFrom] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨first,step,last,tail,rfl⟩ := h
    have one := step_correct game lifetime capacity step
    have rest := ih tail
    constructor
    · simp only [List.map_append,List.append_assoc]
      apply List.Perm.trans (rest.accounted.append_left _)
      have p := one.accounted.append_right (xs.filterMap submitted)
      rw [show x :: xs = [x] ++ xs from rfl,List.filterMap_append]
      simpa only [List.append_assoc] using p
    · simp only [List.filterMap_append,List.flatMap_append,System.run_append,one.replay,
        Option.bind_eq_bind,Option.bind_some,rest.replay]
      rfl

theorem replay_correct {inputs : Timeline Nat (Input A)}
    {out : Change (State S A) (Report A E)}
    (h : (system game lifetime capacity).replay inputs = some out) :
    (out.signals.map Report.request ++ out.state.pending).Perm (inputs.filterMap submitted) ∧
    game.replay (out.signals.filterMap Report.action?) =
      some ⟨out.state.game,out.signals.flatMap Report.signals⟩ :=
  let ok := run_correct game lifetime capacity h
  ⟨ok.accounted,ok.replay⟩

/-- Every reported expiration is overdue. Executed, retained and overflow
requests still meet their individual deadlines at dispatch. -/
theorem dispatch_timing (s : S) (t : Nat) (xs : Timeline Nat A) :
    let out := dispatch game lifetime capacity s t xs
    out.state.pending.length ≤ capacity ∧
    (∀ x ∈ out.state.pending, t ≤ x.atTime + lifetime x.event) ∧
    ∀ r ∈ out.signals, r.atTime = t ∧
      (r.outcome = .expired ↔ r.request.atTime + lifetime r.request.event < t) := by
  let fresh := xs.filter (live lifetime t)
  have valid (x) (m : x ∈ fresh) : t ≤ x.atTime + lifetime x.event :=
    of_decide_eq_true (List.mem_filter.mp m).2
  let ok := fun r : Report A E => r.atTime = t ∧
    (r.outcome = .expired ↔ r.request.atTime + lifetime r.request.event < t)
  have expired : ∀ r ∈ dropped t (.expired : Outcome E) (xs.filter fun x => !live lifetime t x),
      ok r := by
    rw [dropped,List.forall_mem_map]
    simp [ok,live]
  have spec := select_spec game s t fresh
  simp only [dispatch, classify]
  obtain ⟨hit,rest,eq⟩ : ∃ h r, select game s t fresh = (h,r) := ⟨_,_,rfl⟩
  rw [eq] at spec ⊢
  have sub : rest ⊆ fresh := by
    cases hit with
    | none => exact fun _ h => (show rest = fresh from spec.1) ▸ h
    | some pair =>
      obtain ⟨x,out⟩ := pair
      obtain ⟨pre,post,src,remain,_⟩ := spec
      dsimp only at remain
      rw [src,remain]
      intro y m
      simp at m ⊢
      grind
  have overflow : ∀ r ∈ dropped t (.overflow : Outcome E) (rest.drop capacity), ok r := by
    rw [dropped,List.forall_mem_map]
    intro x m
    exact ⟨rfl,iff_of_false (by simp) (Nat.not_lt_of_ge (valid x (sub (List.mem_of_mem_drop m))))⟩
  have wait : ∀ x ∈ rest.take capacity, t ≤ x.atTime + lifetime x.event :=
    fun x m => valid x (sub (List.mem_of_mem_take m))
  cases hit with
  | none =>
    exact ⟨by simp [Nat.min_le_left],wait,List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨expired,by simp⟩,overflow⟩⟩
  | some pair =>
    obtain ⟨x,out⟩ := pair
    obtain ⟨pre,post,src,_⟩ := spec
    have good := valid x (by rw [src]; simp)
    have ran : ok ⟨x,t,.executed out.signals⟩ :=
      ⟨rfl,iff_of_false (by simp) (Nat.not_lt_of_ge good)⟩
    exact ⟨by simp [Nat.min_le_left],wait,List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨expired,by simpa only [List.forall_mem_singleton,ok] using ran⟩,overflow⟩⟩

def Report.overflowed (r : Report A E) :=
  match r.outcome with
  | .overflow => true
  | _ => false

private theorem dispatch_size (s : S) (t : Nat) (xs : Timeline Nat A) :
    let out := dispatch game lifetime capacity s t xs
    out.state.pending.length ≤ capacity ∧
    (out.signals.any Report.overflowed → out.state.pending.length = capacity) := by
  simp only [dispatch, classify]
  generalize select _ _ _ _ = pair
  obtain ⟨hit,rest⟩ := pair
  have no (h : rest.length ≤ capacity) : rest.drop capacity = [] := List.drop_eq_nil_of_le h
  by_cases h : rest.length ≤ capacity
  · cases hit with
    | none => simp [no h,dropped,List.any_map,Report.overflowed,Nat.min_le_left,Function.comp_def]
    | some p =>
      obtain ⟨x,out⟩ := p
      simp [no h,dropped,List.any_map,Report.overflowed,Nat.min_le_left,Function.comp_def]
  · cases hit <;> simp [Nat.min_eq_left (Nat.le_of_not_ge h)]

/-- Exact conditions for preserving the entire dispatch, including queue contents
and reports. An overflow fixes capacity at the retained count. -/
theorem dispatch_eq_iff (s : S) (t : Nat) (xs : Timeline Nat A) (other : A → Nat) (cap : Nat) :
    let out := dispatch game lifetime capacity s t xs
    dispatch game other cap s t xs = out ↔
      (out.state.pending.length ≤ cap ∧
        (out.signals.any Report.overflowed → out.state.pending.length = cap)) ∧
      (∀ x ∈ out.state.pending, t ≤ x.atTime + other x.event) ∧
      ∀ r ∈ out.signals, (r.outcome = .expired ↔ r.request.atTime + other r.request.event < t) := by
  intro out
  constructor
  · intro eq
    rw [← eq]
    have timing := dispatch_timing game other cap s t xs
    exact ⟨dispatch_size ..,timing.2.1,fun r m => (timing.2.2 r m).2⟩
  rintro ⟨⟨size,full⟩,wait,reported⟩
  have timing := dispatch_timing game lifetime capacity s t xs
  have same (x) (m : x ∈ xs) : live other t x = live lifetime t x := by
    have mem := (dispatch_accounts game lifetime capacity s t xs).mem_iff.mpr m
    rcases List.mem_append.mp mem with done | kept
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp done
      have eq := (reported r hr).symm.trans (timing.2.2 r hr).2
      simp only [live,decide_eq_decide]
      omega
    · simp [live,wait x kept,timing.2.1 x kept]
  have eq : dispatch game other cap s t xs = dispatch game lifetime cap s t xs := by
    simp only [dispatch, classify]
    rw [List.filter_congr same,List.filter_congr
      (p := fun x => !live other t x) (q := fun x => !live lifetime t x)
      (l := xs) (fun x m => by rw [same x m])]
  rw [eq]
  have old := (dispatch_size game lifetime capacity s t xs).2
  by_cases overflow : out.signals.any Report.overflowed
  · rw [← full overflow,old overflow]
  have empty : ((select game s t (xs.filter (live lifetime t))).2.drop capacity) = [] := by
    unfold out dispatch classify at overflow
    dsimp only at overflow
    generalize select _ _ _ _ = pair at *
    obtain ⟨hit,rest⟩ := pair
    apply Classical.byContradiction
    intro bad
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ bad
    apply overflow
    rw [List.any_eq_true]
    exact ⟨⟨x,t,.overflow⟩,List.mem_append.mpr (.inr (List.mem_map_of_mem hx)),rfl⟩
  unfold out dispatch classify at size ⊢
  dsimp only at size ⊢
  generalize select _ _ _ _ = pair at *
  obtain ⟨hit,rest⟩ := pair
  have h := List.take_append_drop capacity rest
  change rest.drop capacity = [] at empty
  rw [empty,List.append_nil] at h
  change (rest.take capacity).length ≤ cap at size
  rw [h] at size
  simp only [h,empty,List.drop_eq_nil_of_le size,List.take_of_length_le size]

end Gamelib.InputBuffer
