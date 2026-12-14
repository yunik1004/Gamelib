import Gamelib.Core.Foundation
import Gamelib.Core.Pareto
import Gamelib.Verification.Reachability
import Gamelib.Simulation.Exchange

namespace Gamelib

inductive ProductionResult (K : Type) where
  | bounded (upper : Stock K)
  | growth (kind : K) (setup cycle : List (Exchange K))
  | stateLimit
  | invalidCertificate

namespace Exchange
variable {K : Type} [DecidableEq K]

/-- All kinds mentioned by costs or outputs, including zero entries. -/
def kinds (rules : List (Exchange K)) :=
  (rules.flatMap fun e => (e.costs ++ e.outputs).map Prod.fst).eraseDups

private theorem absent {entries : List (K × Nat)} {k : K}
    (h : ∀ x ∈ entries, x.1 ≠ k) : amount entries k = 0 := by
  have empty : entries.filter (fun x => x.1 == k) = [] :=
    List.filter_eq_nil_iff.mpr (by simpa using h)
  simp [amount,empty]

theorem unchanged {s out : Stock K} {steps : List (Exchange K)} {k : K}
    (h : run s steps = some out) (outside : k ∉ kinds steps) : out k = s k := by
  induction steps generalizing s with
  | nil => simp [run] at h; rw [h]
  | cons e es ih =>
    cases first : e.settle s with
    | none => simp [run,first] at h
    | some next =>
      simp [run,first] at h
      simp only [kinds,List.flatMap_cons,List.mem_eraseDups,List.mem_append,
        List.mem_map,not_or] at outside
      have c : amount e.costs k = 0 :=
        absent fun x hx eq => outside.1 ⟨x,.inl hx,eq⟩
      have o : amount e.outputs k = 0 :=
        absent fun x hx eq => outside.1 ⟨x,.inr hx,eq⟩
      rw [ih h (by simpa only [kinds,List.mem_eraseDups] using outside.2)]
      simpa [c,o] using e.balance _ _ first k

private def covers (keys : List K) (upper lower : Stock K) :=
  keys.all fun k => lower k ≤ upper k

/-- Check that the setup funds one cycle, which grows the chosen kind and
returns every other kind at or above its starting quantity. -/
def grows (rules : List (Exchange K)) (initial : Stock K) (k : K)
    (setup cycle : List (Exchange K)) :=
  (setup ++ cycle).all rules.contains && (run initial setup).any fun before =>
    (run before cycle).any fun after =>
      before k < after k && covers (kinds cycle) after before

private theorem repeat_run {s : Stock K} {cycle : List (Exchange K)} (gain : Stock K)
    (step : run s cycle = some (fun k => s k + gain k)) (n : Nat) :
    run s (List.replicate n cycle).flatten = some (fun k => s k + n * gain k) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,run_append,step,Option.bind_some,run_add ih gain]
    simp [Nat.succ_mul,Nat.add_assoc]

theorem grows_sound {rules setup cycle : List (Exchange K)} {initial : Stock K} {k : K}
    (h : grows rules initial k setup cycle) :
    (∀ e ∈ setup ++ cycle, e ∈ rules) ∧
    ∃ before gain : Stock K, 0 < gain k ∧ ∀ n : Nat,
      run initial (setup ++ (List.replicate n cycle).flatten) =
        some (fun i => before i + n * gain i) := by
  simp only [grows,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Option.any_eq_true,decide_eq_true_eq,covers] at h
  obtain ⟨allowed,before,first,after,step,inc,other⟩ := h
  have le (i : K) : before i ≤ after i := by
    by_cases hi : i ∈ kinds cycle
    · exact other i hi
    · rw [unchanged step hi]
      exact Nat.le_refl _
  let gain := fun i => after i - before i
  refine ⟨allowed,before,gain,by unfold gain; omega,fun n => ?_⟩
  rw [run_append,first,Option.bind_some]
  apply repeat_run
  rw [step]
  congr 1
  funext i
  exact (Nat.add_sub_of_le (le i)).symm

private theorem cover_step {rules : List (Exchange K)} {e : Exchange K}
    (mem : e ∈ rules) {lo hi result : Stock K} (ge : covers (kinds rules) hi lo)
    (paid : e.settle lo = some result) :
    ∃ next, e.settle hi = some next ∧ covers (kinds rules) next result := by
  have enough : e.costs.all (fun x => amount e.costs x.1 ≤ lo x.1) := by
    unfold settle at paid
    split at paid
    · assumption
    · contradiction
  have more : e.costs.all (fun x => amount e.costs x.1 ≤ hi x.1) := by
    apply List.all_eq_true.mpr
    intro x hx
    have key : x.1 ∈ kinds rules := List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨e,mem,List.mem_map.mpr ⟨x,List.mem_append_left _ hx,rfl⟩⟩)
    have h := of_decide_eq_true (List.all_eq_true.mp ge x.1 key)
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp enough x hx)) h)
  have step : e.settle hi = some (fun k => hi k - amount e.costs k + amount e.outputs k) :=
    by simp [settle,more]
  refine ⟨_,step,List.all_eq_true.mpr fun k hk => ?_⟩
  have := of_decide_eq_true (List.all_eq_true.mp ge k hk)
  have := e.balance _ _ paid k
  apply decide_eq_true
  dsimp only
  omega

/-- A finite collection of stocks covers the initial inventory and every
enabled successor of each stock. Different successors may use different bounds. -/
def closed (rules : List (Exchange K)) (initial : Stock K) (region : List (Stock K)) :=
  let keys := kinds rules
  let inside := fun s => region.any fun u => covers keys u s
  inside initial && region.all fun u => rules.all fun e => (e.settle u).all inside

private theorem closed_run {rules : List (Exchange K)} {initial : Stock K}
    {region : List (Stock K)} (ok : closed rules initial region)
    {steps : List (Exchange K)} (allowed : ∀ e ∈ steps, e ∈ rules)
    {out : Stock K} (run : Exchange.run initial steps = some out) :
    ∃ u ∈ region, covers (kinds rules) u out := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at ok
  obtain ⟨start,stable⟩ := ok
  induction steps generalizing initial with
  | nil => simp [Exchange.run] at run; rwa [← run]
  | cons e es ih =>
    cases first : e.settle initial with
    | none => simp [Exchange.run,first] at run
    | some next =>
      obtain ⟨u,hu,ge⟩ := start
      have mem := allowed e (by simp)
      obtain ⟨v,step,dominates⟩ := cover_step mem ge first
      have inside := stable u hu e mem
      rw [step] at inside
      obtain ⟨w,hw,upper⟩ := List.any_eq_true.mp (show region.any (fun z =>
        covers (kinds rules) z v) from inside)
      simp [Exchange.run,first] at run
      apply ih (fun r hr => allowed r (by simp [hr])) run
      refine ⟨w,hw,List.all_eq_true.mpr fun k hk => ?_⟩
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp dominates k hk))
        (of_decide_eq_true (List.all_eq_true.mp upper k hk)))

/-- Per-kind upper bounds. The maxima need not occur in a single inventory. -/
def ceiling (initial : Stock K) (region : List (Stock K)) : Stock K :=
  fun k => region.foldr (fun s n => max (s k) n) (initial k)

omit [DecidableEq K] in
private theorem ceiling_ge (initial : Stock K) (region : List (Stock K)) (k : K) :
    initial k ≤ ceiling initial region k ∧ ∀ u ∈ region, u k ≤ ceiling initial region k := by
  induction region with
  | nil => simp [ceiling]
  | cons s ss ih =>
    simp only [ceiling,List.foldr_cons] at *
    exact ⟨Nat.le_trans ih.1 (Nat.le_max_right ..),fun u hu => by
      rcases List.mem_cons.mp hu with rfl | h
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih.2 _ h) (Nat.le_max_right ..)⟩

theorem closed_sound {rules : List (Exchange K)} {initial : Stock K} {region : List (Stock K)}
    (ok : closed rules initial region) {steps : List (Exchange K)}
    (allowed : ∀ e ∈ steps, e ∈ rules) {out : Stock K} (paid : run initial steps = some out)
    (k : K) : out k ≤ ceiling initial region k := by
  have cap := ceiling_ge initial region k
  by_cases key : k ∈ kinds rules
  · obtain ⟨u,mem,ge⟩ := closed_run ok allowed paid
    exact Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp ge k key)) (cap.2 _ mem)
  · have absent : k ∉ kinds steps := by
      intro hk
      obtain ⟨e,he,h⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hk)
      exact key (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨e,allowed e he,h⟩))
    rw [unchanged paid absent]
    exact cap.1

private inductive Search (K : Type) where
  | region (stocks : List (Stock K))
  | gain (kind : K) (setup cycle : List (Exchange K))
  | exhausted

private def search (rules : List (Exchange K)) (initial : Stock K) (limit : Nat) :
    Search K := Id.run do
  if limit == 0 then return .exhausted
  let keys := kinds rules
  let mut queue : Array (Stock K × List (Stock K × Exchange K)) := #[(initial,[])]
  let mut region := [initial]
  for i in [:limit] do
    let some (s,path) := queue[i]? | break
    for e in rules do
      let some out := e.settle s | continue
      -- Materialize amounts before creating the lookup function. A nested
      -- stock function would recompute the full history at each lookup.
      let values := keys.map fun k => (k,out k)
      let next := fun k => (values.lookup k).getD (initial k)
      if region.any (covers keys · next) then continue
      let longer := (s,e)::path
      let (segment,rest) := longer.span (fun x => !covers keys next x.1)
      if let first::setup := rest then
        if let some k := keys.find? (fun k => first.1 k < next k) then
          return .gain k (setup.reverse.map Prod.snd) ((segment ++ [first]).reverse.map Prod.snd)
      if queue.size ≥ limit then return .exhausted
      region := next::region.filter (fun u => !covers keys next u)
      queue := queue.push (next,longer)
  return .region region

/-- Check unlimited reuse of the listed recipes. The budget counts queued
inventories, including the starting inventory. -/
def audit (rules : List (Exchange K)) (initial : Stock K) (limit : Nat) : ProductionResult K :=
  match search rules initial limit with
  | .exhausted => .stateLimit
  | .gain k setup cycle =>
    if grows rules initial k setup cycle then .growth k setup cycle else .invalidCertificate
  | .region stocks =>
    if closed rules initial stocks then .bounded (ceiling initial stocks) else .invalidCertificate

theorem audit_bounded {rules steps : List (Exchange K)} {initial upper out : Stock K} {limit : Nat}
    (h : audit rules initial limit = .bounded upper)
    (allowed : ∀ e ∈ steps, e ∈ rules) (paid : run initial steps = some out)
    (k : K) : out k ≤ upper k := by
  unfold audit at h
  split at h
  · contradiction
  · split at h <;> contradiction
  · split at h
    · rename_i checked
      cases h
      exact closed_sound checked allowed paid k
    · contradiction

theorem audit_growth {rules setup cycle : List (Exchange K)} {initial : Stock K}
    {limit : Nat} {k : K} (h : audit rules initial limit = .growth k setup cycle) :
    grows rules initial k setup cycle := by
  unfold audit at h
  split at h
  · contradiction
  · split at h
    · cases h
      assumption
    · contradiction
  · split at h <;> contradiction

theorem audit_unbounded {rules setup cycle : List (Exchange K)} {initial : Stock K}
    {limit : Nat} {k : K} (h : audit rules initial limit = .growth k setup cycle) (cap : Nat) :
    ∃ steps out, (∀ e ∈ steps, e ∈ rules) ∧ run initial steps = some out ∧ cap < out k := by
  obtain ⟨allowed,before,gain,positive,repeatable⟩ := grows_sound (audit_growth h)
  refine ⟨_,_,?_,repeatable (cap+1),?_⟩
  · intro e he
    rcases List.mem_append.mp he with first | repeated
    · exact allowed e (List.mem_append_left _ first)
    obtain ⟨xs,member,hx⟩ := List.mem_flatten.mp repeated
    have eq := (List.mem_replicate.mp member).2
    exact allowed e (List.mem_append_right _ (eq ▸ hx))
  · have := Nat.mul_le_mul_left (cap+1) (show 1 ≤ gain k from positive)
    omega

section Craft
variable (goal : List (K × Nat))

/-- Minimum opening stock for a fixed sequence that must leave the goal quantities intact. -/
def requiredFor (steps : List (Exchange K)) : Stock K :=
  required (steps ++ [⟨goal,[]⟩])

theorem requiredFor_iff (initial : Stock K) (steps : List (Exchange K)) :
    sufficient initial (requiredFor goal steps) ↔
      ∃ out, run initial steps = some out ∧ sufficient out (amount goal) := by
  unfold requiredFor
  rw [← run_iff,run_append]
  cases h : run initial steps with
  | none => simp
  | some out =>
    rw [Option.bind_some,run_iff]
    simp [sufficient,required,amount]

-- Materialize a finite stock once so comparisons never replay the recipe sequence.
private def readStock (table : List (K × Nat)) : Stock K :=
  fun k => (table.lookup k).getD 0

private def tabulate (keys : List K) (s : Stock K) :=
  keys.map fun k => (k,s k)

private theorem tabulate_eq (keys : List K) (s : Stock K) (outside : ∀ k ∉ keys, s k = 0) :
    readStock (tabulate keys s) = s := by
  funext k
  suffices readStock (tabulate keys s) k = if k ∈ keys then s k else 0 by
    rw [this]
    split
    · rfl
    · exact (outside k ‹_›).symm
  clear outside
  induction keys with
  | nil => simp [readStock,tabulate]
  | cons a keys ih =>
    by_cases h : k = a
    · subst k; simp [readStock,tabulate]
    · simpa [readStock,tabulate,List.lookup,h,beq_eq_false_iff_ne.mpr h] using ih

private def costKeys (steps : List (Exchange K)) :=
  ((steps.flatMap (·.costs)).map Prod.fst).eraseDups

private theorem required_outside (steps : List (Exchange K)) :
    ∀ k ∉ costKeys steps, required steps k = 0 := by
  induction steps with
  | nil => simp [required]
  | cons e es ih =>
    intro k h
    simp only [costKeys,List.flatMap_cons,List.map_append,List.mem_eraseDups,
      List.mem_append,not_or] at h
    have cost : amount e.costs k = 0 := absent fun x hx eq => h.1 (List.mem_map.mpr ⟨x,hx,eq⟩)
    simp [required,cost,ih k (by simpa only [costKeys,List.mem_eraseDups] using h.2)]

private structure Candidate where
  steps : List (Exchange K)
  table : List (K × Nat)
  correct : table = tabulate (costKeys (steps ++ [⟨goal,[]⟩])) (requiredFor goal steps)

private def prepare (steps : List (Exchange K)) : Candidate goal :=
  ⟨steps,tabulate (costKeys (steps ++ [⟨goal,[]⟩])) (requiredFor goal steps),rfl⟩

private theorem prepare_steps (p : Candidate goal) : prepare goal p.steps = p := by
  cases p with
  | mk steps table correct => subst table; rfl

private theorem read_candidate (p : Candidate goal) :
    readStock p.table = requiredFor goal p.steps := by
  rw [p.correct,requiredFor,tabulate_eq _ _ (required_outside _)]

-- Only the new recipe changes the requirements of the cached suffix.
private def prepend (e : Exchange K) (p : Candidate goal) : Candidate goal :=
  let keys := costKeys (e :: (p.steps ++ [⟨goal,[]⟩]))
  let need := fun k => amount e.costs k + (readStock p.table k - amount e.outputs k)
  ⟨e :: p.steps,tabulate keys need,by
    dsimp only [need]
    rw [read_candidate]
    rfl⟩

private def pays (s : Stock K) (p : Candidate goal) :=
  p.table.all fun (k,n) => n ≤ s k

private theorem pays_iff (s : Stock K) (p : Candidate goal) :
    pays goal s p ↔ sufficient s (requiredFor goal p.steps) := by
  simp only [pays,p.correct,tabulate,List.all_map,List.all_eq_true,Function.comp_apply,
    decide_eq_true_eq]
  constructor
  · intro h k
    by_cases mem : k ∈ costKeys (p.steps ++ [⟨goal,[]⟩])
    · exact h k mem
    · rw [requiredFor,required_outside _ k mem]; exact Nat.zero_le _
  · exact fun h k _ => h k

private def cheaper (x y : Candidate goal) := pays goal (readStock y.table) x

private theorem cheaper_iff (x y : Candidate goal) :
    cheaper goal x y ↔ ∀ k, requiredFor goal x.steps k ≤ requiredFor goal y.steps k := by
  rw [cheaper,pays_iff,read_candidate]
  rfl

private theorem cheaper_refl (xs : Candidate goal) : cheaper goal xs xs :=
  (cheaper_iff ..).mpr fun _ => Nat.le_refl _

private theorem cheaper_trans {xs ys zs : Candidate goal}
    (xy : cheaper goal xs ys) (yz : cheaper goal ys zs) : cheaper goal xs zs :=
  (cheaper_iff ..).mpr fun k => Nat.le_trans ((cheaper_iff ..).mp xy k) ((cheaper_iff ..).mp yz k)

private theorem cheaper_cons (e : Exchange K) {xs ys : Candidate goal}
    (h : cheaper goal xs ys) : cheaper goal (prepare goal (e :: xs.steps)) (prepare goal (e :: ys.steps)) := by
  apply (cheaper_iff ..).mpr
  intro k
  dsimp only [prepare]
  have le := (cheaper_iff ..).mp h k
  simp only [requiredFor,List.cons_append,required] at le ⊢
  omega

private abbrev Plans := List (Candidate goal)

private abbrev trim := Pareto.frontier (cheaper goal)

private def Represents (ps : Plans goal) (p : List (Exchange K)) :=
  ∃ q ∈ ps, cheaper goal q (prepare goal p)

private theorem trim_spec (ps : Plans goal) :
    trim goal ps ⊆ ps ∧ ∀ p ∈ ps, Represents goal (trim goal ps) p.steps := by
  refine ⟨Pareto.subset _ _,?_⟩
  intro p h
  rw [Represents,prepare_steps]
  exact Pareto.covers _ (cheaper_refl goal) (cheaper_trans goal) ps p h

variable (rules : List (Exchange K))

private def expandPlans (ps : Plans goal) : Plans goal :=
  prepare goal [] :: rules.flatMap fun e => ps.map (prepend goal e)

private def Layer (depth : Nat) (ps : Plans goal) :=
  (∀ p ∈ ps, p.steps ⊆ rules ∧ p.steps.length ≤ depth) ∧
  ∀ p, p ⊆ rules → p.length ≤ depth → Represents goal ps p

private theorem extend_represents {ps : Plans goal} {p : List (Exchange K)} {e : Exchange K}
    (use : e ∈ rules) (ok : Represents goal ps p) :
    Represents goal (expandPlans goal rules ps) (e :: p) := by
  obtain ⟨q,mem,le⟩ := ok
  exact ⟨prepare goal (e :: q.steps),List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨e,use,List.mem_map.mpr ⟨q,mem,(prepare_steps goal (prepend goal e q)).symm⟩⟩),cheaper_cons goal e le⟩

private theorem transfer_plan {ps qs : Plans goal} {p : List (Exchange K)}
    (sub : ∀ q ∈ ps, Represents goal qs q.steps) (ok : Represents goal ps p) :
    Represents goal qs p := by
  obtain ⟨q,member,le⟩ := ok
  obtain ⟨r,mem,lt⟩ := sub q member
  rw [prepare_steps] at lt
  exact ⟨r,mem,cheaper_trans goal lt le⟩

private theorem next_layer {depth : Nat} {ps : Plans goal} (h : Layer goal rules depth ps) :
    Layer goal rules (depth+1) (trim goal (expandPlans goal rules ps)) := by
  obtain ⟨sub,cover⟩ := trim_spec goal (expandPlans goal rules ps)
  constructor
  · intro p m
    rcases List.mem_cons.mp (sub m) with rfl | add
    · simp [prepare]
    obtain ⟨e,use,mem⟩ := List.mem_flatMap.mp add
    obtain ⟨q,prior,rfl⟩ := List.mem_map.mp mem
    obtain ⟨allowed,len⟩ := h.1 q prior
    exact ⟨List.cons_subset.mpr ⟨use,allowed⟩,Nat.succ_le_succ len⟩
  · intro p allowed len
    apply transfer_plan goal cover
    cases p with
    | nil => exact ⟨prepare goal [],by simp [expandPlans],cheaper_refl ..⟩
    | cons e p =>
      obtain ⟨use,rest⟩ := List.cons_subset.mp allowed
      exact extend_represents goal rules use (h.2 p rest (Nat.le_of_succ_le_succ len))

/-- Every recipe is available and the final inventory covers the whole goal. -/
def Produces (rules : List (Exchange K)) (initial : Stock K) (goal : List (K × Nat))
    (steps : List (Exchange K)) : Prop :=
  steps ⊆ rules ∧ ∃ out, run initial steps = some out ∧ sufficient out (amount goal)

private theorem stable_layer {depth : Nat} {ps : Plans goal} (layer : Layer goal rules depth ps)
    (stable : (expandPlans goal rules ps).all (fun p => ps.any (cheaper goal · p))) :
    ∀ p, p ⊆ rules → Represents goal ps p := by
  have transfer : ∀ q ∈ expandPlans goal rules ps, Represents goal ps q.steps :=
    fun q h => by simpa only [Represents,prepare_steps] using
      List.any_eq_true.mp (List.all_eq_true.mp stable q h)
  have all : ∀ p, p ⊆ rules → Represents goal ps p := by
    intro p
    induction p with
    | nil => exact fun _ => layer.2 [] (by simp) (Nat.zero_le _)
    | cons e p ih =>
      intro h
      obtain ⟨use,rest⟩ := List.cons_subset.mp h
      exact transfer_plan goal transfer (extend_represents goal rules use (ih rest))
  exact all

private def planFrom (initial : Stock K) (ps : Plans goal) (fuel : Nat) : RouteResult (Exchange K) :=
  match ps.find? (pays goal initial) with
  | some p => .found p.steps
  | none =>
    let expanded := expandPlans goal rules ps
    if expanded.all (fun p => ps.any (cheaper goal · p)) then .unreachable
    else match fuel with
      | 0 => .cutoff
      | n+1 => planFrom initial (trim goal expanded) n

private theorem planFrom_spec (initial : Stock K) (ps : Plans goal) (depth fuel : Nat)
    (layer : Layer goal rules depth ps)
    (earlier : ∀ p, Produces rules initial goal p → depth ≤ p.length) :
    RouteResult.Spec (Produces rules initial goal) (depth+fuel)
      (planFrom goal rules initial ps fuel) := by
  rw [planFrom]
  split
  · rename_i p hit
    obtain ⟨legal,len⟩ := layer.1 p (List.mem_of_find?_eq_some hit)
    exact ⟨⟨legal,(requiredFor_iff goal initial p.steps).mp
      ((pays_iff goal initial p).mp (List.find?_some hit))⟩,
      by omega,fun q h => Nat.le_trans len (earlier q h)⟩
  · rename_i miss
    have exclude (p) (good : Produces rules initial goal p) (repr : Represents goal ps p) : False := by
      obtain ⟨q,mem,le⟩ := repr
      have fund := (requiredFor_iff goal initial p).mpr good.2
      have ok := (pays_iff goal initial q).mpr
        (fun k => Nat.le_trans ((cheaper_iff ..).mp le k) (fund k))
      have no := List.find?_eq_none.mp miss q mem
      simp [ok] at no
    dsimp only
    split
    · rename_i stable
      have all := stable_layer goal rules layer stable
      exact fun p good => exclude p good (all p good.1)
    · have farther (p) (good : Produces rules initial goal p) : depth < p.length :=
        Nat.lt_of_not_ge fun short => exclude p good (layer.2 p good.1 short)
      cases fuel with
      | zero => exact farther
      | succ n =>
        rw [show depth+(n+1)=depth+1+n by omega]
        exact planFrom_spec initial _ (depth+1) n (next_layer goal rules layer) farther
termination_by fuel

/-- Search backwards for a shortest sequence that leaves at least the requested quantities. -/
def plan (rules : List (Exchange K)) (initial : Stock K) (goal : List (K × Nat))
    (limit : Nat) : RouteResult (Exchange K) :=
  planFrom goal rules initial [prepare goal []] limit

private theorem base_layer : Layer goal rules 0 [prepare goal []] := by
  constructor
  · simp [prepare]
  · intro p _ len
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    subst p
    exact ⟨prepare goal [],by simp,cheaper_refl ..⟩

theorem plan_spec (rules : List (Exchange K)) (initial : Stock K) (goal : List (K × Nat))
    (limit : Nat) : RouteResult.Spec (Produces rules initial goal) limit
      (plan rules initial goal limit) := by
  simpa only [Nat.zero_add,plan] using
    planFrom_spec goal rules initial [prepare goal []] 0 limit (base_layer goal rules) (fun _ _ => Nat.zero_le _)

-- When step count matters, retain earlier layers before a cheaper, longer route displaces them.
private def layersFrom (keep : Bool) (depth : Nat) (ps : Plans goal) : Nat → Plans goal
  | 0 => ps
  | n+1 =>
    let expanded := expandPlans goal rules ps
    if expanded.all (fun p => ps.any (cheaper goal · p)) then ps
    else
      let rest := layersFrom keep (depth+1) (trim goal expanded) n
      if keep then ps ++ rest.filter (fun q => depth < q.steps.length) else rest

private def Layers (keep : Bool) (depth limit : Nat) (ps : Plans goal) :=
  (∀ p ∈ ps, p.steps ⊆ rules ∧ p.steps.length ≤ depth + limit) ∧
  ∀ p, p ⊆ rules → p.length ≤ depth + limit →
    ∃ q ∈ ps, cheaper goal q (prepare goal p) ∧ (keep → q.steps.length ≤ max depth p.length)

private theorem layersFrom_spec (keep : Bool) {depth : Nat} {ps : Plans goal}
    (layer : Layer goal rules depth ps) (limit : Nat) :
    Layers goal rules keep depth limit (layersFrom goal rules keep depth ps limit) := by
  induction limit generalizing depth ps
  all_goals
    have prior (p) (h : Represents goal ps p) :
        ∃ q ∈ ps, cheaper goal q (prepare goal p) ∧ (keep → q.steps.length ≤ max depth p.length) := by
      obtain ⟨q,m,le⟩ := h
      exact ⟨q,m,le,fun _ => Nat.le_trans (layer.1 q m).2 (Nat.le_max_left ..)⟩
  case zero =>
    exact ⟨layer.1,fun p use len => prior p (layer.2 p use len)⟩
  case succ n ih =>
    rw [layersFrom]
    split
    · rename_i stable
      exact ⟨fun p m => ⟨(layer.1 p m).1,Nat.le_trans (layer.1 p m).2 (Nat.le_add_right _ _)⟩,
        fun p use _ => prior p (stable_layer goal rules layer stable p use)⟩
    · have next := next_layer goal rules layer
      obtain ⟨legal,cover⟩ := ih next
      constructor
      · intro p m
        split at m
        · rcases List.mem_append.mp m with h | h
          · exact ⟨(layer.1 p h).1,Nat.le_trans (layer.1 p h).2 (Nat.le_add_right _ _)⟩
          · obtain ⟨use,len⟩ := legal p (List.mem_filter.mp h).1
            exact ⟨use,by omega⟩
        · obtain ⟨use,len⟩ := legal p m
          exact ⟨use,by omega⟩
      · intro p use len
        by_cases short : keep ∧ p.length ≤ depth
        · obtain ⟨q,m,h⟩ := prior p (layer.2 p use short.2)
          exact ⟨q,by simp only [ite_eq_left short.1]; exact List.mem_append_left _ m,h⟩
        obtain ⟨q,m,le,bound⟩ := cover p use (by omega)
        by_cases old : keep ∧ q.steps.length ≤ depth
        · obtain ⟨r,mem,less⟩ := layer.2 q.steps (legal q m).1 old.2
          rw [prepare_steps] at less
          refine ⟨r,?_,cheaper_trans goal less le,fun _ =>
            Nat.le_trans (layer.1 r mem).2 (Nat.le_max_left ..)⟩
          rw [ite_eq_left old.1]
          exact List.mem_append_left _ mem
        refine ⟨q,?_,le,fun yes => ?_⟩
        · split
          · rename_i yes
            exact List.mem_append_right _ (List.mem_filter.mpr
              ⟨m,decide_eq_true (Nat.lt_of_not_ge fun h => old ⟨yes,h⟩)⟩)
          · exact m
        · have lengthBound := bound yes
          have longer : ¬p.length ≤ depth := fun h => short ⟨yes,h⟩
          omega

private def layers (keep : Bool) := layersFrom goal rules keep 0 [prepare goal []]

private theorem layers_spec (keep : Bool) (limit : Nat) :
    Layers goal rules keep 0 limit (layers goal rules keep limit) :=
  layersFrom_spec goal rules keep (base_layer goal rules) limit

/-- A one-time grant before crafting, with a sequence that uses the resulting stock. -/
structure SupplyPlan (Kind : Type) where
  extra : List (Kind × Nat)
  steps : List (Exchange Kind)
  deriving DecidableEq, Repr

private def grant (initial : Stock K) (p : Candidate goal) : SupplyPlan K :=
  let missing := fun k => readStock p.table k - initial k
  let keys := (costKeys (p.steps ++ [⟨goal,[]⟩])).filter (fun k => 0 < missing k)
  ⟨tabulate keys missing,p.steps⟩

private theorem amount_tabulate (keys : List K) (s : Stock K) (unique : keys.Nodup)
    (k : K) : amount (tabulate keys s) k = if k ∈ keys then s k else 0 := by
  induction keys with
  | nil => simp [tabulate,amount]
  | cons a keys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    by_cases h : a = k
    · subst a
      have zero := ih rest
      simp [fresh] at zero
      simp [amount,tabulate] at zero ⊢
      exact zero
    · simpa [tabulate,amount,h,Ne.symm h] using ih rest

private theorem grant_amount (initial : Stock K) (p : Candidate goal) (k : K) :
    amount (grant goal initial p).extra k = requiredFor goal p.steps k - initial k := by
  simp only [grant,read_candidate]
  have unique : (costKeys (p.steps ++ [⟨goal,[]⟩])).Nodup := eraseDups_nodup _
  rw [amount_tabulate _ _ (unique.filter _)]
  simp only [List.mem_filter,decide_eq_true_eq]
  split
  · rfl
  · rename_i no
    by_cases mem : k ∈ costKeys (p.steps ++ [⟨goal,[]⟩])
    · exact (Nat.eq_zero_of_not_pos (fun pos => no ⟨mem,pos⟩)).symm
    · simp [requiredFor,required_outside _ k mem]

/-- Compare grants by quantity of each kind, regardless of the number of steps. -/
def SupplyPlan.noMore (x y : SupplyPlan K) : Bool :=
  x.extra.all fun entry => amount x.extra entry.1 ≤ amount y.extra entry.1

theorem SupplyPlan.noMore_iff (x y : SupplyPlan K) :
    x.noMore y ↔ ∀ k, amount x.extra k ≤ amount y.extra k :=
  affordable_iff ⟨x.extra,[]⟩ (amount y.extra)

/-- Require both a componentwise grant bound and a recipe count bound. -/
def SupplyPlan.dominates (x y : SupplyPlan K) : Bool :=
  x.noMore y && x.steps.length ≤ y.steps.length

private def compareSupply (keep : Bool) : SupplyPlan K → SupplyPlan K → Bool :=
  if keep then SupplyPlan.dominates else SupplyPlan.noMore

private theorem compareSupply_iff (keep : Bool) (x y : SupplyPlan K) :
    compareSupply keep x y ↔ (∀ k, amount x.extra k ≤ amount y.extra k) ∧
      (keep → x.steps.length ≤ y.steps.length) := by
  cases keep <;> simp [compareSupply,SupplyPlan.dominates,SupplyPlan.noMore_iff]

private def choices (keep : Bool) (initial : Stock K) (limit : Nat) :=
  Pareto.frontier (compareSupply keep) ((layers goal rules keep limit).map (grant goal initial))

/-- All minimal grants that make the goal possible within the recipe limit.
Grants may include the goal items themselves. Each grant has one witness sequence. -/
def supplies (rules : List (Exchange K)) (initial : Stock K) (goal : List (K × Nat))
    (limit : Nat) : List (SupplyPlan K) :=
  choices goal rules false initial limit

/-- Trade off extra resources against recipe count. Every retained sequence is shortest
for its grant, including when a longer sequence would need fewer supplies. -/
def supplyFrontier (rules : List (Exchange K)) (initial : Stock K) (goal : List (K × Nat))
    (limit : Nat) : List (SupplyPlan K) :=
  choices goal rules true initial limit

variable (initial : Stock K) (limit : Nat)

private theorem choices_sound (keep : Bool) {x : SupplyPlan K}
    (h : x ∈ choices goal rules keep initial limit) :
    Produces rules (fun k => initial k + amount x.extra k) goal x.steps ∧
      x.steps.length ≤ limit := by
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp (Pareto.subset (compareSupply keep)
    ((layers goal rules keep limit).map (grant goal initial)) h)
  obtain ⟨legal,len⟩ := (layers_spec goal rules keep limit).1 p m
  refine ⟨⟨legal,(requiredFor_iff goal _ p.steps).mp ?_⟩,by simpa [grant] using len⟩
  intro k
  dsimp only
  rw [grant_amount]
  omega

private theorem choices_cover (keep : Bool) (extra : Stock K) {steps : List (Exchange K)}
    (good : Produces rules (fun k => initial k + extra k) goal steps)
    (len : steps.length ≤ limit) :
    ∃ x ∈ choices goal rules keep initial limit, (∀ k, amount x.extra k ≤ extra k) ∧
      (keep → x.steps.length ≤ steps.length) := by
  obtain ⟨p,m,le,bound⟩ := (layers_spec goal rules keep limit).2 steps good.1 (by omega)
  have fund := (requiredFor_iff goal _ steps).mpr good.2
  have cover := Pareto.covers (compareSupply (K := K) keep)
    (fun _ => (compareSupply_iff ..).mpr ⟨fun _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩)
    (by
      intro a b c h g
      obtain ⟨h₁,h₂⟩ := (compareSupply_iff ..).mp h
      obtain ⟨g₁,g₂⟩ := (compareSupply_iff ..).mp g
      exact (compareSupply_iff ..).mpr ⟨fun k => Nat.le_trans (h₁ k) (g₁ k),
        fun yes => Nat.le_trans (h₂ yes) (g₂ yes)⟩)
  obtain ⟨x,hx,better⟩ := cover ((layers goal rules keep limit).map (grant goal initial))
    _ (List.mem_map.mpr ⟨p,m,rfl⟩)
  obtain ⟨less,faster⟩ := (compareSupply_iff ..).mp better
  refine ⟨x,hx,fun k => Nat.le_trans (less k) ?_,fun yes => Nat.le_trans (faster yes) ?_⟩
  · rw [grant_amount]
    have need : requiredFor goal p.steps k ≤ requiredFor goal steps k := (cheaper_iff ..).mp le k
    have enough := fund k
    dsimp only at enough
    omega
  · simpa [grant] using bound yes

theorem supplies_sound {x : SupplyPlan K} (h : x ∈ supplies rules initial goal limit) :
    Produces rules (fun k => initial k + amount x.extra k) goal x.steps ∧
      x.steps.length ≤ limit :=
  choices_sound goal rules initial limit false h

theorem supplies_cover (extra : Stock K) {steps : List (Exchange K)}
    (good : Produces rules (fun k => initial k + extra k) goal steps)
    (len : steps.length ≤ limit) :
    ∃ x ∈ supplies rules initial goal limit, ∀ k, amount x.extra k ≤ extra k := by
  obtain ⟨x,m,le,_⟩ := choices_cover goal rules initial limit false extra good len
  exact ⟨x,m,le⟩

theorem supplyFrontier_sound {x : SupplyPlan K} (h : x ∈ supplyFrontier rules initial goal limit) :
    Produces rules (fun k => initial k + amount x.extra k) goal x.steps ∧
      x.steps.length ≤ limit :=
  choices_sound goal rules initial limit true h

theorem supplyFrontier_cover (extra : Stock K) {steps : List (Exchange K)}
    (good : Produces rules (fun k => initial k + extra k) goal steps)
    (len : steps.length ≤ limit) :
    ∃ x ∈ supplyFrontier rules initial goal limit, (∀ k, amount x.extra k ≤ extra k) ∧
      x.steps.length ≤ steps.length := by
  obtain ⟨x,m,le,short⟩ := choices_cover goal rules initial limit true extra good len
  exact ⟨x,m,le,short rfl⟩

/-- No other feasible plan can reduce any grant quantity or the length without a tradeoff. -/
theorem supplyFrontier_minimal {x : SupplyPlan K} (hx : x ∈ supplyFrontier rules initial goal limit)
    (extra : Stock K) (le : ∀ k, extra k ≤ amount x.extra k) {steps : List (Exchange K)}
    (good : Produces rules (fun k => initial k + extra k) goal steps)
    (len : steps.length ≤ x.steps.length) :
    extra = amount x.extra ∧ steps.length = x.steps.length := by
  have cap := (supplyFrontier_sound goal rules initial limit hx).2
  obtain ⟨y,hy,small,short⟩ := supplyFrontier_cover goal rules initial limit extra good
    (Nat.le_trans len cap)
  have better := (compareSupply_iff true y x).mpr
    ⟨fun k => Nat.le_trans (small k) (le k),fun _ => Nat.le_trans short len⟩
  have eq := Pareto.eq_of_better (compareSupply true) hy hx better
  subst y
  exact ⟨funext fun k => Nat.le_antisymm (le k) (small k),Nat.le_antisymm len short⟩

theorem supplyFrontier_pairwise :
    (supplyFrontier rules initial goal limit).Pairwise
      (fun x y => ¬x.dominates y ∧ ¬y.dominates x) :=
  Pareto.pairwise SupplyPlan.dominates _

/-- Reducing a returned grant in any kind requires increasing some other kind. -/
theorem supplies_minimal {x : SupplyPlan K} (hx : x ∈ supplies rules initial goal limit)
    (extra : Stock K) (le : ∀ k, extra k ≤ amount x.extra k) {steps : List (Exchange K)}
    (good : Produces rules (fun k => initial k + extra k) goal steps)
    (len : steps.length ≤ limit) : extra = amount x.extra := by
  obtain ⟨y,hy,small⟩ := supplies_cover goal rules initial limit extra good len
  have better := (SupplyPlan.noMore_iff y x).mpr fun k => Nat.le_trans (small k) (le k)
  have eq := Pareto.eq_of_better SupplyPlan.noMore hy hx better
  subst y
  exact funext fun k => Nat.le_antisymm (le k) (small k)

theorem supplies_pairwise :
    (supplies rules initial goal limit).Pairwise (fun x y => ¬x.noMore y ∧ ¬y.noMore x) :=
  Pareto.pairwise _ _

/-- A budget of zero for a kind excludes grants of that kind. -/
def SupplyPlan.fits (x : SupplyPlan K) (budget : Stock K) : Bool :=
  x.extra.all fun entry => amount x.extra entry.1 ≤ budget entry.1

theorem SupplyPlan.produces_of_fits (x : SupplyPlan K) {rules : List (Exchange K)}
    {initial budget : Stock K} {goal : List (K × Nat)}
    (good : Produces rules (fun k => initial k + amount x.extra k) goal x.steps)
    (fit : x.fits budget) :
    Produces rules (fun k => initial k + budget k) goal x.steps := by
  have bound := (affordable_iff ⟨x.extra,[]⟩ budget).mp fit
  have need := (requiredFor_iff goal _ x.steps).mpr good.2
  exact ⟨good.1,(requiredFor_iff goal _ x.steps).mp
    (fun k => Nat.le_trans (need k) (Nat.add_le_add_left (bound k) _))⟩

theorem supplies_fit_iff (budget : Stock K) :
    (supplies rules initial goal limit).any (·.fits budget) ↔
      ∃ steps, Produces rules (fun k => initial k + budget k) goal steps ∧ steps.length ≤ limit := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x,hx,fit⟩
    obtain ⟨ok,len⟩ := supplies_sound goal rules initial limit hx
    exact ⟨x.steps,x.produces_of_fits ok fit,len⟩
  · rintro ⟨steps,good,len⟩
    obtain ⟨x,hx,le⟩ := supplies_cover goal rules initial limit budget good len
    exact ⟨x,hx,(affordable_iff ⟨x.extra,[]⟩ budget).mpr le⟩

/-- Reuse the same frontier for every smaller step limit and every grant budget. -/
theorem supplyFrontier_fit_iff (budget : Stock K) (deadline : Nat) (within : deadline ≤ limit) :
    (supplyFrontier rules initial goal limit).any
      (fun x => x.fits budget && x.steps.length ≤ deadline) ↔
      ∃ steps, Produces rules (fun k => initial k + budget k) goal steps ∧
        steps.length ≤ deadline := by
  simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,fit,len⟩
    exact ⟨x.steps,x.produces_of_fits (supplyFrontier_sound goal rules initial limit hx).1 fit,len⟩
  · rintro ⟨steps,good,len⟩
    obtain ⟨x,hx,le,short⟩ := supplyFrontier_cover goal rules initial limit budget good
      (Nat.le_trans len within)
    exact ⟨x,hx,(affordable_iff ⟨x.extra,[]⟩ budget).mpr le,Nat.le_trans short len⟩

end Craft
end Exchange
end Gamelib
