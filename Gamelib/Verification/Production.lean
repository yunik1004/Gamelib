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

end Exchange
end Gamelib
