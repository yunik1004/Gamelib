import Gamelib.Time.Transition

namespace Gamelib

/-- Check shared capacity while the prepared resources are resident.
Already active keys count once, including duplicate entries in `keys`. -/
def Capacity.roomFor {I K : Type} [DecidableEq I] [DecidableEq K]
    (pool : Capacity K) (owner : I) (scene : List (Booking I K)) (keys : List K) :
    TransitionRule where
  test t := decide (pool.sharedLoad (Capacity.activeAt owner scene t ++ keys) ≤ pool.limit)
  breaks := (Capacity.boundaries owner scene).map (· - 1)
  mono := by
    intro a b le stable ok
    have same := Capacity.activeAt_stable owner scene (t := a) (u := b) (by
      intro n mem
      have := stable _ (List.mem_map.mpr ⟨n,mem,rfl⟩)
      omega)
    rwa [← same]

namespace TransitionRule

variable (request storage : TransitionRule) (duration : Interval Nat) (hold : Nat)

private def available (start stop : Nat) :=
  if start < stop then (storage.tolerate (stop-start-1)).test start else true

private theorem available_iff (start stop : Nat) :
    storage.available start stop ↔ ∀ u, start ≤ u → u < stop → storage.test u := by
  unfold available
  split
  · rw [tolerate_iff]
    exact ⟨fun ok u a b => ok u a (by omega),fun ok u a b => ok u a (by omega)⟩
  · exact iff_of_true rfl (fun _ _ _ => by omega)

private def requests (t : Nat) : TransitionRule where
  test r := request.test r && storage.available (r+duration.first) t
  breaks := request.breaks
  mono := by
    intro a b le stable ok
    simp only [Bool.and_eq_true,available_iff] at ok ⊢
    exact ⟨request.mono a b le stable ok.1,fun u l h => ok.2 u (by omega) h⟩

private def seek (t : Nat) :=
  if h : duration.last ≤ duration.first + hold then
    (requests request storage duration t).requestFor? ⟨duration.last,duration.first+hold,h⟩ t
  else none

private def Ready (t r : Nat) :=
  request.test r ∧ r + duration.last ≤ t ∧ t ≤ r + duration.first + hold ∧
    ∀ u, r + duration.first ≤ u → u < t → storage.test u

private theorem seek_spec (t : Nat) :
    match seek request storage duration hold t with
    | none => ∀ r, ¬ Ready request storage duration hold t r
    | some r => Ready request storage duration hold t r ∧
        ∀ s, Ready request storage duration hold t s → r ≤ s := by
  unfold seek
  by_cases h : duration.last ≤ duration.first + hold
  · rw [dite_eq_left h]
    let lead : Interval Nat := ⟨duration.last,duration.first+hold,h⟩
    have spec := (requests request storage duration t).requestFor_spec lead t
    cases eq : (requests request storage duration t).requestFor? lead t <;> rw [eq] at spec
    · rintro r ⟨pass,a,b,ok⟩
      exact spec r (Bool.and_eq_true_iff.mpr ⟨pass,(storage.available_iff ..).mpr ok⟩)
        ⟨a,by simpa [lead,Nat.add_assoc] using b⟩
    · obtain ⟨pass,a,b,first⟩ := spec
      simp only [requests,Bool.and_eq_true,available_iff] at pass
      refine ⟨⟨pass.1,a,by simpa [lead,Nat.add_assoc] using b,pass.2⟩,?_⟩
      rintro s ⟨on,l,u,ok⟩
      exact first s (Bool.and_eq_true_iff.mpr ⟨on,(storage.available_iff ..).mpr ok⟩) l
        (by simpa [lead,Nat.add_assoc] using u)
  · rw [dite_eq_right h]
    rintro r ⟨_,_,_,_⟩
    omega

private theorem can_seek (t : Nat) :
    (seek request storage duration hold t).isSome ↔ ∃ r, Ready request storage duration hold t r := by
  have spec := seek_spec request storage duration hold t
  cases eq : seek request storage duration hold t <;> rw [eq] at spec
  · exact iff_of_false (by simp) (fun ⟨r,h⟩ => spec r h)
  · exact iff_of_true rfl ⟨_,spec.1⟩

/-- Cuts with a request that can retain the prepared result until the cut.
Storage is required from the earliest completion up to but excluding the cut. -/
def withStorage : TransitionRule where
  test t := (seek request storage duration hold t).isSome
  breaks := request.breaks.map (· + duration.first) ++
    request.breaks.map (· + duration.first + hold) ++ storage.breaks.map (· + 1)
  mono := by
    intro a b le stable ok
    simp only [List.forall_mem_append] at stable
    obtain ⟨r,pass,early,late,room⟩ := (can_seek ..).mp ok
    apply (can_seek ..).mpr
    have ord := duration.ordered
    by_cases immediate : r + duration.first = a
    · refine ⟨b-duration.first,?_,by omega,by omega,fun _ _ _ => by omega⟩
      apply request.mono r _ (by omega) _ pass
      intro n mem
      have := stable.1.1 _ (List.mem_map.mpr ⟨n,mem,rfl⟩)
      omega
    · let s := max r (b-(duration.first+hold))
      refine ⟨s,?_,by unfold s; omega,by unfold s; omega,?_⟩
      · apply request.mono r _ (by unfold s; omega) _ pass
        intro n mem
        have := stable.1.2 _ (List.mem_map.mpr ⟨n,mem,rfl⟩)
        unfold s
        omega
      · intro u l h
        by_cases old : u < a
        · exact room u (by unfold s at l; omega) old
        apply storage.mono (a-1) u (by omega) _ (room _ (by omega) (by omega))
        intro n mem
        have := stable.2 _ (List.mem_map.mpr ⟨n,mem,rfl⟩)
        omega

theorem withStorage_iff (t : Nat) :
    (request.withStorage storage duration hold).test t ↔
      ∃ r, request.test r ∧ r + duration.last ≤ t ∧ t ≤ r + duration.first + hold ∧
        ∀ u, r + duration.first ≤ u → u < t → storage.test u :=
  can_seek request storage duration hold t

end TransitionRule

namespace TransitionRule
variable (request cut storage : TransitionRule) (duration : Interval Nat)
  (cycles : List Cycle) (lo hi hold : Nat)

/-- For every possible completion, the result can wait in storage until the cut. -/
def Stored (p : Plan) :=
  request.Buffered cut duration cycles lo hi hold p ∧
  ∀ d, duration.contains d → ∀ u, p.request + d ≤ u → u < p.cut → storage.test u

private theorem stored_iff (p : Plan) :
    Stored request cut storage duration cycles lo hi hold p ↔
      lo ≤ p.cut ∧ p.cut ≤ hi ∧ (∀ c ∈ cycles, c.Occurs p.cut) ∧ cut.test p.cut ∧
        Ready request storage duration hold p.cut p.request := by
  rw [Stored,buffered_iff]
  constructor
  · rintro ⟨⟨a,b,c,on,pass,l,h⟩,room⟩
    exact ⟨a,b,c,on,pass,l,h,room duration.first ⟨Nat.le_refl _,duration.ordered⟩⟩
  · rintro ⟨a,b,c,on,pass,l,h,room⟩
    refine ⟨⟨a,b,c,on,pass,l,h⟩,?_⟩
    intro d inside u low high
    exact room u (Nat.le_trans (Nat.add_le_add_left inside.1 _) low) high

/-- Earliest aligned cut and then earliest request that can keep the result
ready, with storage checked at every waiting tick. -/
def storedPlan? : Option Plan :=
  ((all [cut,request.withStorage storage duration hold]).earliestAligned? cycles lo hi).bind
    fun t => (seek request storage duration hold t).map fun r => ⟨r,t⟩

theorem storedPlan_spec :
    match request.storedPlan? cut storage duration cycles lo hi hold with
    | none => ∀ p, ¬ request.Stored cut storage duration cycles lo hi hold p
    | some p => request.Stored cut storage duration cycles lo hi hold p ∧
        ∀ q, request.Stored cut storage duration cycles lo hi hold q →
          p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request) := by
  let both := all [cut,request.withStorage storage duration hold]
  have pass (t : Nat) : both.test t ↔ cut.test t ∧ ∃ r, Ready request storage duration hold t r := by
    unfold both
    rw [all_iff,List.forall_mem_cons,List.forall_mem_singleton,withStorage_iff]
    rfl
  have spec := both.earliestAligned_spec cycles lo hi
  unfold storedPlan?
  cases eq : (all [cut,request.withStorage storage duration hold]).earliestAligned? cycles lo hi with
  | none =>
    rw [show both.earliestAligned? cycles lo hi = none from eq] at spec
    intro p ok
    obtain ⟨l,h,on,test,ready⟩ := (stored_iff ..).mp ok
    exact spec _ l h on ((pass _).mpr ⟨test,_,ready⟩)
  | some t =>
    rw [show both.earliestAligned? cycles lo hi = some t from eq] at spec
    obtain ⟨l,h,on,test,first⟩ := spec
    obtain ⟨ok,ready⟩ := (pass _).mp test
    obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp ((can_seek ..).mpr ready)
    have found := seek_spec request storage duration hold t
    rw [hit] at found
    simp only [Option.bind_some,hit,Option.map_some]
    refine ⟨(stored_iff ..).mpr ⟨l,h,on,ok,found.1⟩,?_⟩
    intro q valid
    obtain ⟨a,b,aligned,legal,req⟩ := (stored_iff ..).mp valid
    exact ⟨first _ a b aligned ((pass _).mpr ⟨legal,_,req⟩),
      fun same => found.2 q.request (by change t = q.cut at same; rwa [same])⟩

end TransitionRule

namespace TransitionRule.Plan
variable {I K : Type} (p : Plan) (owner : I) (keys : List K) (elapsed : Nat)

/-- Book the waiting period after preparation finishes. Use the shortest
duration to reserve enough time for every completion. -/
def reserve : List (Booking I K) :=
  if h : p.request + elapsed < p.cut then
    keys.map fun k => ⟨owner,k,⟨p.request+elapsed,p.cut,h⟩⟩
  else []

theorem activeAt_reserve [DecidableEq I] (t : Nat) :
    Capacity.activeAt owner (p.reserve owner keys elapsed) t =
      if p.request+elapsed ≤ t ∧ t < p.cut then keys else [] := by
  unfold reserve
  split
  · by_cases h : p.request+elapsed ≤ t ∧ t < p.cut <;>
      simp [Capacity.activeAt,List.filter_map,Function.comp_def,Window.active,h]
  · rw [ite_eq_right (by omega)]
    rfl

end TransitionRule.Plan

theorem TransitionRule.Stored.reserve_fits {I K : Type} [DecidableEq I] [DecidableEq K]
    {pool : Capacity K} {owner : I} {scene : List (Booking I K)} {keys : List K}
    {request cut : TransitionRule} {duration : Interval Nat} {cycles : List Cycle}
    {lo hi hold : Nat} {p : TransitionRule.Plan}
    (valid : request.Stored cut (pool.roomFor owner scene keys) duration cycles lo hi hold p)
    (base : ∀ t, pool.sharedLoad (Capacity.activeAt owner scene t) ≤ pool.limit)
    {elapsed : Nat} (inside : duration.contains elapsed) (t : Nat) :
    pool.sharedLoad (Capacity.activeAt owner (scene ++ p.reserve owner keys elapsed) t) ≤
      pool.limit := by
  have append : ∀ bs, Capacity.activeAt owner (scene ++ bs) t =
      Capacity.activeAt owner scene t ++ Capacity.activeAt owner bs t := by
    simp [Capacity.activeAt]
  rw [append,Plan.activeAt_reserve]
  split
  · rename_i h
    exact of_decide_eq_true (valid.2 elapsed inside t h.1 h.2)
  · simpa using base t

namespace TransitionRule

/-- Shared resources used during preparation, while waiting and for a fixed
number of ticks starting at the cut. Each list describes the entire phase. -/
structure Resources (K : Type) where
  preparing : List K := []
  waiting : List K := []
  playing : List K := []
  playTicks : Nat := 0

namespace Resources
variable {I K : Type} (use : Resources K) (owner : I)

/-- Book the three half-open phases for one realized preparation time. -/
def bookings (p : Plan) (elapsed : Nat) : List (Booking I K) :=
  (Plan.mk p.request (p.request+elapsed)).reserve owner use.preparing 0 ++
  p.reserve owner use.waiting elapsed ++
  (Plan.mk p.cut (p.cut+use.playTicks)).reserve owner use.playing 0

variable [DecidableEq I]

theorem activeAt_bookings (p : Plan) (elapsed t : Nat) (ready : p.request + elapsed ≤ p.cut) :
    Capacity.activeAt owner (use.bookings owner p elapsed) t =
      if p.request ≤ t ∧ t < p.request+elapsed then use.preparing
      else if p.request+elapsed ≤ t ∧ t < p.cut then use.waiting
      else if p.cut ≤ t ∧ t < p.cut+use.playTicks then use.playing
      else [] := by
  have app (xs ys : List (Booking I K)) : Capacity.activeAt owner (xs ++ ys) t =
      Capacity.activeAt owner xs t ++ Capacity.activeAt owner ys t := by
    simp [Capacity.activeAt]
  simp only [bookings,app,Plan.activeAt_reserve,Nat.add_zero]
  repeat' first | omega | split
  all_goals simp

private def throughout (r : TransitionRule) (length : Nat) :=
  if length = 0 then all [] else r.tolerate (length-1)

private theorem throughout_iff (r : TransitionRule) (length t : Nat) :
    (throughout r length).test t ↔ ∀ u, t ≤ u → u < t+length → r.test u := by
  unfold throughout
  split
  · exact iff_of_true rfl (fun _ _ _ => by omega)
  · rw [tolerate_iff]
    exact ⟨fun ok u a b => ok u a (by omega),fun ok u a b => ok u a (by omega)⟩

variable [DecidableEq K] (scene : List (Booking I K)) (pool : Capacity K)
  (request cut : TransitionRule) (duration : Interval Nat) (cycles : List Cycle) (lo hi hold : Nat)

/-- Every possible phase schedule must fit alongside the existing scene. -/
def Fits (p : Plan) :=
  request.Buffered cut duration cycles lo hi hold p ∧
    ∀ d, duration.contains d → ∀ t,
      pool.sharedLoad (Capacity.activeAt owner (scene ++ use.bookings owner p d) t) ≤ pool.limit

private def startRule :=
  all [request,throughout (pool.roomFor owner scene use.preparing) duration.last]

private def playRule :=
  all [cut,throughout (pool.roomFor owner scene use.playing) use.playTicks]

private theorem fits_iff (p : Plan)
    (base : ∀ t, pool.sharedLoad (Capacity.activeAt owner scene t) ≤ pool.limit) :
    use.Fits owner scene pool request cut duration cycles lo hi hold p ↔
      (use.startRule owner scene pool request duration).Stored
        (use.playRule owner scene pool cut) (pool.roomFor owner scene use.waiting)
        duration cycles lo hi hold p := by
  rw [Fits,buffered_iff,stored_iff]
  unfold Ready startRule playRule
  rw [all_iff,List.forall_mem_cons,List.forall_mem_singleton,throughout_iff,
    all_iff,List.forall_mem_cons,List.forall_mem_singleton,throughout_iff]
  have ord := duration.ordered
  have append (d t : Nat) (ready : p.request+d ≤ p.cut) :
      Capacity.activeAt owner (scene ++ use.bookings owner p d) t =
        Capacity.activeAt owner scene t ++
        (if p.request ≤ t ∧ t < p.request+d then use.preparing
         else if p.request+d ≤ t ∧ t < p.cut then use.waiting
         else if p.cut ≤ t ∧ t < p.cut+use.playTicks then use.playing else []) := by
    rw [← use.activeAt_bookings owner p d t ready]
    simp [Capacity.activeAt]
  constructor
  · rintro ⟨⟨l,h,on,pass,req,early,late⟩,fits⟩
    refine ⟨l,h,on,⟨pass,?_⟩,⟨req,?_⟩,early,late,?_⟩
    · intro t a b
      have ok := fits duration.last ⟨ord,Nat.le_refl _⟩ t
      rw [append _ _ early,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_left ⟨a,b⟩] at ok
      exact decide_eq_true ok
    · intro t a b
      have ok := fits duration.last ⟨ord,Nat.le_refl _⟩ t
      rw [append _ _ early,ite_eq_left ⟨a,b⟩] at ok
      exact decide_eq_true ok
    · intro t a b
      have ok := fits duration.first ⟨Nat.le_refl _,ord⟩ t
      rw [append _ _ (by omega),ite_eq_right (by omega),ite_eq_left ⟨a,b⟩] at ok
      exact decide_eq_true ok
  · rintro ⟨l,h,on,⟨pass,playing⟩,⟨req,prep⟩,early,late,wait⟩
    refine ⟨⟨l,h,on,pass,req,early,late⟩,?_⟩
    intro d inside t
    unfold Interval.contains at inside
    rw [append _ _ (by omega)]
    split
    · exact of_decide_eq_true (prep t (by omega) (by omega))
    split
    · exact of_decide_eq_true (wait t (by omega) (by omega))
    split
    · exact of_decide_eq_true (playing t (by omega) (by omega))
    · simpa using base t

/-- Minimize the aligned cut tick and then the request tick. A scene that
already exceeds the shared limit admits no plan. -/
def plan? : Option Plan :=
  if Capacity.peakBy owner scene pool.sharedLoad ≤ pool.limit then
    (use.startRule owner scene pool request duration).storedPlan?
      (use.playRule owner scene pool cut) (pool.roomFor owner scene use.waiting)
      duration cycles lo hi hold
  else none

theorem plan_spec :
    match use.plan? owner scene pool request cut duration cycles lo hi hold with
    | none => ∀ p, ¬ use.Fits owner scene pool request cut duration cycles lo hi hold p
    | some p => use.Fits owner scene pool request cut duration cycles lo hi hold p ∧
        ∀ q, use.Fits owner scene pool request cut duration cycles lo hi hold q →
          p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request) := by
  unfold plan?
  by_cases base : Capacity.peakBy owner scene pool.sharedLoad ≤ pool.limit
  · rw [ite_eq_left base]
    have same := fun p => use.fits_iff owner scene pool request cut duration cycles lo hi hold p
      ((pool.sharedPeak_le_iff owner scene).mp base)
    have spec := (use.startRule owner scene pool request duration).storedPlan_spec
      (use.playRule owner scene pool cut) (pool.roomFor owner scene use.waiting)
      duration cycles lo hi hold
    split <;> rename_i eq <;> rw [eq] at spec <;> simpa only [same] using spec
  · rw [ite_eq_right base]
    intro p ok
    apply base
    apply (pool.sharedPeak_le_iff owner scene).mpr
    intro t
    apply Nat.le_trans _ (ok.2 duration.first ⟨Nat.le_refl _,duration.ordered⟩ t)
    apply sum_le_of_nodup_subset pool.cost (eraseDups_nodup _)
    intro key mem
    simp only [List.mem_eraseDups,Capacity.activeAt,List.filter_append,List.map_append,
      List.mem_append] at mem ⊢
    exact .inl mem

end Resources
end TransitionRule
end Gamelib
