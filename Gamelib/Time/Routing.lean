import Gamelib.Core.Threshold
import Gamelib.Time.Channels
import Gamelib.Time.Playback
import Gamelib.Verification.Assignment
import Gamelib.Verification.Repair

namespace Gamelib.Booking
variable {I T C : Type} [DecidableEq C] (allowed : Booking I T → List C)

private def choices (b : Booking I T) := (allowed b).eraseDups.map (b,·)

private def coexist (a b : Booking I T × C) : Bool :=
  a.2 != b.2 || !a.1.slot.overlap b.1.slot

/-- One channel per input occurrence, fixed throughout its window. -/
def Routing (items : List (Booking I T)) (pairs : List (Booking I T × C)) : Prop :=
  pairs.map Prod.fst = items ∧
  (∀ p ∈ pairs, p.2 ∈ allowed p.1) ∧
  pairs.Pairwise (fun a b => a.2 = b.2 → Compatible a.1 b.1)

/-- Indices refer to the original booking order. Compare the two lengths to
locate any unmatched suffix. All other fields describe the paired prefix. -/
structure RoutingReport where
  expected : Nat
  supplied : Nat
  ineligible : List Nat
  overlaps : List (Nat × Nat)
  moved : List (Nat × Nat) := []
  deriving Repr, DecidableEq

def RoutingReport.ok (r : RoutingReport) :=
  r.expected == r.supplied && r.ineligible.isEmpty && r.overlaps.isEmpty && r.moved.isEmpty

section
variable {A : Type} (xs : List A) (bad : A → A → Bool)

private def pairIssues :=
  let indexed := xs.zipIdx
  indexed.flatMap fun (x,i) =>
    (indexed.filter fun (y,j) => i < j && bad x y).map fun p => (i,p.2)

private theorem pairIssues_iff (i j : Nat) :
    (i,j) ∈ pairIssues xs bad ↔
      ∃ (hi : i < xs.length) (hj : j < xs.length), i < j ∧ bad xs[i] xs[j] := by
  constructor
  · intro m
    obtain ⟨⟨x,a⟩,mx,rest⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨y,b⟩,my,eq⟩ := List.mem_map.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨mem,test⟩ := List.mem_filter.mp my
    simp only [List.mem_zipIdx_iff_getElem?,List.getElem?_eq_some_iff] at mx mem
    obtain ⟨hi,rfl⟩ := mx
    obtain ⟨hj,rfl⟩ := mem
    exact ⟨hi,hj,by simpa using test⟩
  · rintro ⟨hi,hj,lt,h⟩
    exact List.mem_flatMap.mpr ⟨(xs[i],i),List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem hi),List.mem_map.mpr ⟨(xs[j],j),List.mem_filter.mpr
        ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj),by simp [lt,h]⟩,rfl⟩⟩

private theorem pairIssues_empty :
    pairIssues xs bad = [] ↔ xs.Pairwise (fun x y => bad x y = false) := by
  rw [List.eq_nil_iff_forall_not_mem,List.pairwise_iff_getElem]
  simp only [Prod.forall,pairIssues_iff,not_exists,not_and,Bool.not_eq_true]

end

section
variable (items : List (Booking I T)) (slots : List C)

/-- Check an existing slot list without searching for a replacement. -/
def auditRouting : RoutingReport :=
  let ps := items.zip slots
  { expected := items.length
    supplied := slots.length
    ineligible := (ps.zipIdx.filter fun p => !(allowed p.1.1).contains p.1.2).map Prod.snd
    overlaps := pairIssues ps fun a b => !coexist a b }

theorem auditRouting_ineligible (i : Nat) :
    i ∈ (auditRouting allowed items slots).ineligible ↔
      ∃ h : i < (items.zip slots).length,
        (items.zip slots)[i].2 ∉ allowed (items.zip slots)[i].1 := by
  simp only [auditRouting,List.mem_map,List.mem_filter,Prod.exists,List.mem_zipIdx_iff_getElem?,
    List.getElem?_eq_some_iff]
  grind

theorem auditRouting_overlaps (i j : Nat) :
    let ps := items.zip slots
    (i,j) ∈ (auditRouting allowed items slots).overlaps ↔
      ∃ (hi : i < ps.length) (hj : j < ps.length),
        i < j ∧ ps[i].2 = ps[j].2 ∧ ps[i].1.slot.overlap ps[j].1.slot := by
  simp [auditRouting,pairIssues_iff,coexist]

private theorem ineligible_empty :
    (auditRouting allowed items slots).ineligible = [] ↔
      ∀ p ∈ items.zip slots, p.2 ∈ allowed p.1 := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [auditRouting_ineligible,not_exists,Classical.not_not]
  constructor
  · intro ok p m
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
    exact ok i h
  · exact fun ok _ _ => ok _ (List.getElem_mem ..)

theorem auditRouting_iff :
    (auditRouting allowed items slots).ok ↔
      items.length = slots.length ∧ Routing allowed items (items.zip slots) := by
  simp only [RoutingReport.ok,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,ineligible_empty]
  by_cases eq : items.length = slots.length
  · simp [eq,Routing,List.map_fst_zip (Nat.le_of_eq eq),auditRouting,pairIssues_empty,
      coexist,Compatible]
  · simp [eq,auditRouting]

end

private theorem picks_iff (items : List (Booking I T)) (pairs : List (Booking I T × C)) :
    Assignment.Picks (items.map (choices allowed)) pairs ↔
      pairs.map Prod.fst = items ∧ ∀ p ∈ pairs, p.2 ∈ allowed p.1 := by
  induction items generalizing pairs with
  | nil => cases pairs <;> simp [Assignment.Picks]
  | cons b items ih =>
    cases pairs with
    | nil => simp [Assignment.Picks]
    | cons p ps =>
      rcases p with ⟨x,c⟩
      simp [Assignment.Picks,choices,ih]
      grind

private theorem valid_iff (items : List (Booking I T)) (pairs : List (Booking I T × C)) :
    Assignment.Valid coexist (items.map (choices allowed)) pairs ↔ Routing allowed items pairs := by
  simp only [Assignment.Valid,picks_iff,Routing,and_assoc]
  have eq (a b : Booking I T × C) :
      coexist a b = true ↔ (a.2 = b.2 → Compatible a.1 b.1) := by
    simp [coexist,Compatible]
    grind
  simp only [eq]

def Routable (items : List (Booking I T)) := ∃ pairs, Routing allowed items pairs

private theorem feasible_iff (items : List (Booking I T)) :
    Assignment.Feasible coexist (choices allowed) items ↔ Routable allowed items := by
  simp only [Assignment.Feasible,Routable,valid_iff]

/-- Assign a channel to each booking in input order. Equal channel IDs share
capacity across all supplied bookings. -/
def routeChannels (items : List (Booking I T)) : Option (List (Booking I T × C)) :=
  Assignment.solve coexist (items.map (choices allowed))

theorem routeChannels_valid {items : List (Booking I T)} {pairs : List (Booking I T × C)}
    (h : routeChannels allowed items = some pairs) : Routing allowed items pairs :=
  (valid_iff allowed items pairs).mp (Assignment.solve_valid coexist h)

theorem routeChannels_none_iff (items : List (Booking I T)) :
    routeChannels allowed items = none ↔ ¬ Routable allowed items := by
  simp only [routeChannels,Assignment.solve_none_iff,valid_iff,Routable,not_exists]

/-- Maximum simultaneous occupancy across the whole input. Routing shares
channels across owners, so every booking contributes to this count. -/
def routingPeak (items : List (Booking I T)) :=
  ({limit := 0} : Capacity Unit).peak ()
    (items.map fun b => (⟨(),(),b.slot⟩ : Booking Unit Unit))

/-- Earliest peak and all active occurrences paired with their original zero-based
indices. The empty schedule has its peak at zero. -/
def routingPeakWitness (items : List (Booking I T)) :=
  let t := ({limit := 0} : Capacity Unit).peakTime ()
    (items.map fun b => (⟨(),(),b.slot⟩ : Booking Unit Unit))
  (t,items.zipIdx.filter (·.1.slot.active t))

theorem routingPeakWitness_spec (items : List (Booking I T)) :
    let hit := routingPeakWitness items
    hit.2 = items.zipIdx.filter (·.1.slot.active hit.1) ∧
    hit.2.length = routingPeak items ∧
    ∀ u, (items.filter (·.slot.active u)).length ≤ routingPeak items ∧
      ((items.filter (·.slot.active u)).length = routingPeak items → hit.1 ≤ u) := by
  let bs := items.map fun b => (⟨(),(),b.slot⟩ : Booking Unit Unit)
  let c : Capacity Unit := {limit := 0}
  have eq (t : Nat) : (items.filter (·.slot.active t)).length = c.loadAt () bs t := by
    simp [Capacity.loadAt,Capacity.load,Capacity.activeAt,List.map_const',List.sum_replicate_nat,
      c,bs,List.filter_map,Function.comp_def]
  refine ⟨rfl,?_,fun u => ?_⟩
  · have count := eq (c.peakTime () bs)
    conv at count => lhs; rw [← List.zipIdx_map_fst 0 items,List.filter_map,List.length_map]
    exact count
  · rw [eq]
    exact c.peak_spec () bs u

theorem routingPeak_spec (items : List (Booking I T)) :
    ∃ t, (items.filter (·.slot.active t)).length = routingPeak items ∧
      ∀ u, (items.filter (·.slot.active u)).length ≤ routingPeak items := by
  obtain ⟨active,len,bound⟩ := routingPeakWitness_spec items
  refine ⟨(routingPeakWitness items).1,?_,fun u => (bound u).1⟩
  rw [active] at len
  conv => lhs; rw [← List.zipIdx_map_fst 0 items,List.filter_map,List.length_map]
  simpa only [List.zipIdx_map_fst,Function.comp_def] using len

/-- A shared pool needs at least one distinct channel for each concurrent booking. -/
theorem Routing.poolBound {items : List (Booking I T)} {pool : List C}
    {pairs : List (Booking I T × C)}
    (h : Routing (fun _ => pool) items pairs) : routingPeak items ≤ pool.eraseDups.length := by
  obtain ⟨order,eligible,compat⟩ := h
  obtain ⟨t,atPeak,_⟩ := routingPeak_spec items
  let active := pairs.filter fun p => p.1.slot.active t
  have unique : (active.map Prod.snd).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (compat.filter (fun p => p.1.slot.active t))
    intro a b ma mb ok eq
    have both := (Window.shared a.1.slot b.1.slot).mpr
      ⟨t,(List.mem_filter.mp ma).2,(List.mem_filter.mp mb).2⟩
    exact Bool.noConfusion ((ok eq).symm.trans both)
  have bound : (active.map Prod.snd).length ≤ pool.eraseDups.length := by
    apply unique.length_le_of_subset
    intro x m
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    exact List.mem_eraseDups.mpr (eligible p (List.mem_filter.mp hp).1)
  simp only [List.length_map] at bound
  rw [← atPeak]
  rw [← order,List.filter_map,List.length_map]
  exact bound

theorem routingPeak_le {items : List (Booking I T)} {n : Nat}
    {pairs : List (Booking I T × Nat)}
    (h : Routing (fun _ => List.range n) items pairs) : routingPeak items ≤ n := by
  apply Nat.le_trans h.poolBound
  have sub : (List.range n).eraseDups ⊆ List.range n := fun _ m => List.mem_eraseDups.mp m
  simpa using (eraseDups_nodup _).length_le_of_subset sub

/-- A smallest conflict for interchangeable slots, drawn from the first peak.
This check ignores eligibility and stable-key constraints. -/
def routingShortage? (items : List (Booking I T)) (limit : Nat) :=
  let hit := routingPeakWitness items
  if limit < hit.2.length then some (hit.1,hit.2.take (limit+1)) else none

theorem routingShortage?_eq_none (items : List (Booking I T)) (limit : Nat) :
    routingShortage? items limit = none ↔ routingPeak items ≤ limit := by
  simp [routingShortage?,(routingPeakWitness_spec items).2.1]

private theorem routeDistinct (items : List (Booking I T)) (limit : Nat)
    (fits : items.length ≤ limit) : Routable (fun _ => List.range limit) items := by
  refine ⟨items.zipIdx,List.zipIdx_map_fst ..,?_,?_⟩
  · intro p m
    have mem := List.mem_map_of_mem (f := Prod.snd) m
    rw [List.zipIdx_map_snd,← List.range_eq_range'] at mem
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp mem) fits)
  · have unique : (items.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd,← List.range_eq_range']
      exact List.nodup_range
    rw [List.Nodup,List.pairwise_map] at unique
    exact unique.imp fun ne eq => (ne eq).elim

theorem routingShortage?_spec {items : List (Booking I T)} {limit t : Nat}
    {core : List (Booking I T × Nat)} (found : routingShortage? items limit = some (t,core)) :
    t = (routingPeakWitness items).1 ∧
    core = (items.zipIdx.filter (·.1.slot.active t)).take (limit+1) ∧
    core.length = limit+1 ∧
    ¬Routable (fun _ => List.range limit) (core.map Prod.fst) ∧
    ∀ xs : List (Booking I T), xs.length < core.length → Routable (fun _ => List.range limit) xs := by
  unfold routingShortage? at found
  dsimp only at found
  split at found
  · rename_i over
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
    have len := List.length_take (i := limit+1) (l := (routingPeakWitness items).2)
    rw [Nat.min_eq_left over] at len
    refine ⟨rfl,by rw [(routingPeakWitness_spec items).1],len,?_,
      fun xs lt => routeDistinct _ _ (by omega)⟩
    rintro ⟨pairs,valid⟩
    have bound := routingPeak_le valid
    obtain ⟨_,_,all⟩ := routingPeak_spec _
    have atPeak := all (routingPeakWitness items).1
    have on : ∀ b ∈ (((routingPeakWitness items).2.take (limit+1)).map Prod.fst),
        b.slot.active (routingPeakWitness items).1 := by
      intro b m
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      have mem := List.mem_of_mem_take h
      rw [(routingPeakWitness_spec items).1] at mem
      exact (List.mem_filter.mp mem).2
    rw [List.filter_eq_self.mpr on,List.length_map,len] at atPeak
    omega
  · contradiction

section Numbered
variable (items : List (Booking I T))

private def indexedPool :=
  items.zipIdx.map fun p => (⟨(),p,p.1.slot⟩ : Booking Unit (Booking I T × Nat))

private def numberedRows :=
  (channels () (indexedPool items)).zipIdx.flatMap fun r =>
    r.1.map fun b => (b,r.2)

private def sortedRows :=
  (numberedRows items).mergeSort fun a b => a.1.task.2 ≤ b.1.task.2

/-- Assign interchangeable channels across all owners, using the minimum pool size.
Return each original booking with its zero-based channel in input order. -/
def routeNumbered : List (Booking I T × Nat) :=
  (sortedRows items).map fun p => (p.1.task.1,p.2)

private theorem numbered_perm :
    ((numberedRows items).map Prod.fst).Perm (indexedPool items) := by
  have perm := (channels_packing () (indexedPool items)).1
  have keep : (indexedPool items).filter (·.owner == ()) = indexedPool items := by
    apply List.filter_eq_self.mpr
    intro b _
    simp
  rw [keep] at perm
  unfold numberedRows
  rw [List.map_flatMap]
  simpa [List.map_map,Function.comp_def,List.flatMap_def] using perm

private theorem sorted_perm :
    ((sortedRows items).map Prod.fst).Perm (indexedPool items) :=
  ((List.mergeSort_perm _ _).map _).trans (numbered_perm items)

private theorem numbered_order : (routeNumbered items).map Prod.fst = items := by
  have perm : ((sortedRows items).map (fun p => p.1.task)).Perm items.zipIdx := by
    simpa [indexedPool,Function.comp_def] using (sorted_perm items).map Booking.task
  have order : ((sortedRows items).map (fun p => p.1.task)).Pairwise
      (fun a b => a.2 ≤ b.2) := by
    rw [List.pairwise_map]
    exact (List.pairwise_mergeSort (le := fun a b => a.1.task.2 ≤ b.1.task.2)
      (by simp; intros; omega) (by simp; intros; omega) (numberedRows items)).imp
        (fun h => of_decide_eq_true h)
  have original : items.zipIdx.Pairwise (fun a b => a.2 ≤ b.2) := by
    rw [← List.pairwise_map (f := Prod.snd),List.zipIdx_map_snd,← List.range_eq_range']
    exact List.pairwise_lt_range.imp fun h => Nat.le_of_lt h
  have eq := perm.eq_of_pairwise (le := fun a b => a.2 ≤ b.2) (by
    rintro ⟨a,i⟩ ⟨b,j⟩ ma mb le ge
    have same : i = j := Nat.le_antisymm le ge
    subst j
    have ha := (List.mem_zipIdx (perm.mem_iff.mp ma)).2.2
    have hb := (List.mem_zipIdx mb).2.2
    rw [ha,hb]) order original
  simpa [routeNumbered,Function.comp_def] using congrArg (List.map Prod.fst) eq

private theorem numbered_bound : (channels () (indexedPool items)).length ≤ routingPeak items := by
  rw [channels_eq_peak _ _ 0]
  let c : Capacity (Booking I T × Nat) := {limit := 0}
  let t := c.peakTime () (indexedPool items)
  change c.loadAt () (indexedPool items) t ≤ _
  have le := (routingPeakWitness_spec items).2.2 t |>.1
  simp [Capacity.loadAt,Capacity.load,Capacity.activeAt,List.map_const',List.sum_replicate_nat,
    c,indexedPool,List.filter_map,Function.comp_def]
  conv at le => lhs; rw [← List.zipIdx_map_fst 0 items,List.filter_map,List.length_map]
  exact le

private theorem numbered_compatible :
    (numberedRows items).Pairwise (fun a b => a.2 = b.2 → Compatible a.1 b.1) := by
  let rows := channels () (indexedPool items)
  have different : rows.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) := by
    rw [← List.pairwise_map (f := Prod.snd),List.zipIdx_map_snd,← List.range_eq_range']
    exact List.nodup_range
  apply List.pairwise_flatMap.mpr
  constructor
  · rintro ⟨row,i⟩ mem
    have m : row ∈ rows := by
      have h := List.mem_map_of_mem (f := Prod.fst) mem
      rw [List.zipIdx_map_fst] at h
      exact h
    rw [List.pairwise_map]
    exact ((channels_packing () (indexedPool items)).2 row m).imp fun ok (_ : i = i) => ok
  · apply different.imp
    intro a b ne x mx y my
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp my
    exact fun eq => (ne eq).elim

theorem routeNumbered_valid :
    Routing (fun _ => List.range (routingPeak items)) items (routeNumbered items) := by
  have perm : (sortedRows items).Perm (numberedRows items) := List.mergeSort_perm _ _
  refine ⟨numbered_order items,?_,?_⟩
  · intro p m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨⟨row,i⟩,mem,inside⟩ := List.mem_flatMap.mp (perm.mem_iff.mp h)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp inside
    have lt := (List.mem_zipIdx mem).2.1
    rw [Nat.zero_add] at lt
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le lt (numbered_bound items))
  · have sorted : (sortedRows items).Pairwise
        (fun a b => a.2 = b.2 → Compatible a.1 b.1) := by
      refine (perm.pairwise_iff ?_).mpr (numbered_compatible items)
      intro x y h eq
      simpa [Compatible,Window.overlap,Bool.and_comm] using h eq.symm
    have slot (x) (m : x ∈ sortedRows items) : x.1.slot = x.1.task.1.slot := by
      have hit := (sorted_perm items).mem_iff.mp (List.mem_map_of_mem m)
      obtain ⟨b,_,eq⟩ := List.mem_map.mp hit
      rw [← eq]
    rw [routeNumbered,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ sorted
    intro a b ma mb h eq
    have ok := h eq
    unfold Compatible at ok
    rw [slot a ma,slot b mb] at ok
    exact ok

theorem routable_numbered_iff (limit : Nat) :
    Routable (fun _ => List.range limit) items ↔ routingPeak items ≤ limit := by
  constructor
  · exact fun ⟨_,h⟩ => routingPeak_le h
  · intro fits
    obtain ⟨order,bound,ok⟩ := routeNumbered_valid items
    exact ⟨_,order,fun p m =>
      List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp (bound p m)) fits),ok⟩

theorem routingShortage?_none_iff_routable (limit : Nat) :
    routingShortage? items limit = none ↔ Routable (fun _ => List.range limit) items := by
  rw [routingShortage?_eq_none,routable_numbered_iff]

end Numbered

section Named
variable (pool : List C) (items : List (Booking I T))

private def nameChannels (fits : routingPeak items ≤ pool.eraseDups.length) :=
  let names := pool.eraseDups.toArray
  (routeNumbered items).attach.map fun p =>
    have bound := List.mem_range.mp ((routeNumbered_valid items).2.1 p.val p.property)
    (p.val.1,names[p.val.2]'(by simpa [names] using Nat.lt_of_lt_of_le bound fits))

private theorem nameChannels_valid (fits : routingPeak items ≤ pool.eraseDups.length) :
    Routing (fun _ => pool) items (nameChannels pool items fits) := by
  obtain ⟨order,_,compatible⟩ := routeNumbered_valid items
  unfold nameChannels
  refine ⟨?_,?_,?_⟩
  · simp only [List.map_map,Function.comp_def]
    rw [List.attach_map_val (f := Prod.fst)]
    exact order
  · intro p m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    simp only [List.getElem_toArray]
    exact List.mem_eraseDups.mp (List.getElem_mem ..)
  · rw [List.pairwise_map]
    have ok : (routeNumbered items).attach.Pairwise
        (fun a b => a.val.2 = b.val.2 → Compatible a.val.1 b.val.1) := by
      rw [← List.pairwise_map (f := Subtype.val)
        (R := fun a b : Booking I T × Nat => a.2 = b.2 → Compatible a.1 b.1)]
      rw [← List.unattach,List.unattach_attach]
      exact compatible
    apply ok.imp
    intro a b h eq
    simp only [List.getElem_toArray] at eq
    exact h ((eraseDups_nodup pool).getElem_inj.mp eq)

theorem routable_pool_iff :
    Routable (fun _ => pool) items ↔ routingPeak items ≤ pool.eraseDups.length :=
  ⟨fun ⟨_,h⟩ => h.poolBound,fun fits => ⟨_,nameChannels_valid pool items fits⟩⟩

/-- Assign numbered channels to the first distinct names in the shared pool.
On shortage return the earliest peak tick and a smallest conflicting sublist
with original input indices. -/
def routePool : Except (Nat × List (Booking I T × Nat)) (List (Booking I T × C)) :=
  match h : routingShortage? items pool.eraseDups.length with
  | none => .ok (nameChannels pool items ((routingShortage?_eq_none ..).mp h))
  | some conflict => .error conflict

/-- Looking up each assigned name in first-occurrence order recovers the
numbered assignment exactly. -/
theorem routePool_numbered {pairs : List (Booking I T × C)}
    (h : routePool pool items = .ok pairs) :
    pairs.map (fun p => (p.1,pool.eraseDups.idxOf p.2)) = routeNumbered items := by
  unfold routePool at h
  split at h
  · obtain rfl := Except.ok.inj h
    simp only [nameChannels,List.map_map,Function.comp_def,List.getElem_toArray,
      (eraseDups_nodup pool).idxOf_getElem]
    rw [← List.unattach,List.unattach_attach]
  · contradiction

theorem routePool_spec :
    match routePool pool items with
    | .ok pairs => Routing (fun _ => pool) items pairs
    | .error (t,core) =>
      routingShortage? items pool.eraseDups.length = some (t,core) ∧
      ¬Routable (fun _ => pool) items ∧
      ¬Routable (fun _ => pool) (core.map Prod.fst) ∧
      ∀ xs : List (Booking I T), xs.length < core.length → Routable (fun _ => pool) xs := by
  cases eq : routePool pool items with
  | ok pairs =>
    unfold routePool at eq
    split at eq
    · obtain rfl := Except.ok.inj eq
      exact nameChannels_valid pool items _
    · contradiction
  | error conflict =>
    obtain ⟨t,core⟩ := conflict
    have found : routingShortage? items pool.eraseDups.length = some (t,core) := by
      unfold routePool at eq
      split at eq
      · contradiction
      · rw [← Except.error.inj eq]; assumption
    obtain ⟨_,_,_,bad,smaller⟩ := routingShortage?_spec found
    refine ⟨found,?_,?_,?_⟩
    · rw [routable_pool_iff,← routingShortage?_eq_none,found]
      simp
    · rwa [routable_pool_iff,← routable_numbered_iff]
    · intro xs lt
      rw [routable_pool_iff,← routable_numbered_iff]
      exact smaller xs lt

end Named

section
variable {K : Type} [DecidableEq K] (key : Booking I T → K)

private def stablePair (a b : Booking I T × C) :=
  coexist a b && (key a.1 != key b.1 || a.2 == b.2)

/-- All occurrences of a key use the same channel. Every occurrence still
occupies its full interval, so overlapping occurrences need distinct channels. -/
def StableRouting (items : List (Booking I T)) (pairs : List (Booking I T × C)) : Prop :=
  Routing allowed items pairs ∧
  pairs.Pairwise (fun a b => key a.1 = key b.1 → a.2 = b.2)

section
variable (items : List (Booking I T)) (slots : List C)

/-- Also report each pair of occurrences that changes slots for the same key. -/
def auditStable : RoutingReport :=
  { auditRouting allowed items slots with
    moved := pairIssues (items.zip slots) fun a b => key a.1 == key b.1 && a.2 != b.2 }

theorem auditStable_moved (i j : Nat) :
    let ps := items.zip slots
    (i,j) ∈ (auditStable allowed key items slots).moved ↔
      ∃ (hi : i < ps.length) (hj : j < ps.length),
        i < j ∧ key ps[i].1 = key ps[j].1 ∧ ps[i].2 ≠ ps[j].2 := by
  simp [auditStable,pairIssues_iff]

theorem auditStable_iff :
    (auditStable allowed key items slots).ok ↔
      items.length = slots.length ∧ StableRouting allowed key items (items.zip slots) := by
  rw [StableRouting,← and_assoc,← auditRouting_iff]
  simp [RoutingReport.ok,auditStable,auditRouting,pairIssues_empty]

end

private theorem stable_iff (items : List (Booking I T)) (pairs : List (Booking I T × C)) :
    Assignment.Valid (stablePair key) (items.map (choices allowed)) pairs ↔
      StableRouting allowed key items pairs := by
  rw [StableRouting,← valid_iff]
  have eq (a b : Booking I T × C) :
      stablePair key a b = true ↔ coexist a b ∧ (key a.1 = key b.1 → a.2 = b.2) := by
    simp [stablePair]
    grind
  simp only [Assignment.Valid,eq,List.pairwise_and_iff,and_assoc]

/-- Find a routing that preserves the channel of each key across gaps. -/
def routeStable (items : List (Booking I T)) :=
  Assignment.solve (stablePair key) (items.map (choices allowed))

theorem routeStable_valid {items : List (Booking I T)} {pairs : List (Booking I T × C)}
    (h : routeStable allowed key items = some pairs) : StableRouting allowed key items pairs :=
  (stable_iff allowed key items pairs).mp (Assignment.solve_valid _ h)

theorem routeStable_none_iff (items : List (Booking I T)) :
    routeStable allowed key items = none ↔ ¬∃ pairs, StableRouting allowed key items pairs := by
  simp only [routeStable,Assignment.solve_none_iff,stable_iff,not_exists]

/-- An inclusion-minimal conflict between eligibility, occupancy and stable keys. -/
def stableConflict (items : List (Booking I T)) :=
  Assignment.conflict (stablePair key) (choices allowed) items

theorem stableConflict_none_iff (items : List (Booking I T)) :
    stableConflict allowed key items = none ↔ ∃ pairs, StableRouting allowed key items pairs := by
  simp only [stableConflict,Assignment.conflict_none_iff,Assignment.Feasible,stable_iff]

theorem stableConflict_minimal {items core : List (Booking I T)}
    (h : stableConflict allowed key items = some core) :
    core.Sublist items ∧ (¬∃ pairs, StableRouting allowed key core pairs) ∧
    ∀ ys, ys.Sublist core → ys.length < core.length → ∃ pairs, StableRouting allowed key ys pairs := by
  simpa only [Assignment.Feasible,stable_iff] using
    Assignment.conflict_minimal (stablePair key) (choices allowed) h

omit [DecidableEq C] [DecidableEq K] in
private theorem stableNecessary {items : List (Booking I T)} {pairs : List (Booking I T × C)}
    (h : StableRouting allowed key items pairs) :
    items.Pairwise (fun a b => key a = key b → Compatible a b) := by
  obtain ⟨⟨order,_,compat⟩,stable⟩ := h
  rw [← order,List.pairwise_map]
  exact (compat.and stable).imp fun h eq => h.1 (h.2 eq)

/-- A stable assignment exists with one channel per distinct key exactly when
no two occurrences of the same key overlap. -/
theorem stableDistinct_iff (items : List (Booking I T)) :
    (∃ pairs, StableRouting (fun _ => List.range (items.map key).eraseDups.length)
      key items pairs) ↔ items.Pairwise (fun a b => key a = key b → Compatible a b) := by
  constructor
  · exact fun ⟨_,h⟩ => stableNecessary _ key h
  · intro ok
    let keys := (items.map key).eraseDups
    let slot := fun b => keys.idxOf (key b)
    have bound (b) (m : b ∈ items) : slot b < keys.length :=
      List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr (List.mem_map_of_mem m))
    refine ⟨items.map (fun b => (b,slot b)),⟨?_,?_,?_⟩,?_⟩
    · simp [Function.comp_def]
    · intro p m
      obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
      exact List.mem_range.mpr (bound b h)
    · rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ ok
      intro a b ma mb h eq
      apply h
      have same : slot a = slot b := eq
      have ha : keys[slot a]'(bound a ma) = key a := List.getElem_idxOf (bound a ma)
      have hb : keys[slot b]'(bound b mb) = key b := List.getElem_idxOf (bound b mb)
      rw [← ha,← hb]
      simp [same]
    · rw [List.pairwise_map]
      exact ok.imp fun {a b} _ (eq : key a = key b) => congrArg (fun k => keys.idxOf k) eq

private def stableSearch (items : List (Booking I T)) (limit : Nat) :=
  Threshold.findWith? (fun n => routeStable (fun _ => List.range n) key items) limit

private theorem stableSearch_spec (items : List (Booking I T)) (limit : Nat) :
    let valid := fun n => StableRouting (fun _ => List.range n) key items
    match stableSearch key items limit with
    | none => ∀ n, n ≤ limit → ¬∃ pairs, valid n pairs
    | some (n,pairs) => valid n pairs ∧ n ≤ limit ∧ ∀ m, (∃ ps, valid m ps) → n ≤ m := by
  have spec := Threshold.findWith_valid (fun n => routeStable (fun _ => List.range n) key items) limit
    (fun n => StableRouting (fun _ => List.range n) key items) (by
      intro n
      cases h : routeStable (fun _ => List.range n) key items with
      | none => exact not_exists.mp ((routeStable_none_iff ..).mp h)
      | some pairs => exact routeStable_valid _ _ h)
    (by
      rintro a b pairs ⟨⟨order,ok,compat⟩,same⟩ le
      exact ⟨⟨order,fun p m =>
        List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp (ok p m)) le),compat⟩,same⟩)
  simp only [stableSearch]
  cases h : Threshold.findWith? (fun n => routeStable (fun _ => List.range n) key items) limit <;>
    rw [h] at spec <;> exact spec

private theorem search_hit (items : List (Booking I T)) (limit n : Nat)
    (pairs : List (Booking I T × Nat)) (h : stableSearch key items limit = some (n,pairs)) :
    routeStable (fun _ => List.range n) key items = some pairs := by
  have spec := Threshold.findWith_boundary
    (fun m => routeStable (fun _ => List.range m) key items) limit
  unfold stableSearch at h
  rw [h] at spec
  exact spec.1

private def peakSearch (items : List (Booking I T)) (limit : Nat) :=
  let low := routingPeak items
  let run := fun n => routeStable (fun _ => List.range n) key items
  if low > limit then none
  else match run low with
    | some pairs => some (low,pairs)
    | none => Threshold.findWith? (fun n => if n ≤ low then none else run n) limit

private theorem peakSearch_eq (items : List (Booking I T)) (limit : Nat) :
    peakSearch key items limit = stableSearch key items limit := by
  let low := routingPeak items
  let run := fun n => routeStable (fun _ => List.range n) key items
  have spec := stableSearch_spec key items limit
  simp only [peakSearch]
  split
  · rename_i over
    cases h : stableSearch key items limit with
    | none => rfl
    | some pair =>
      obtain ⟨n,ps⟩ := pair
      rw [h] at spec
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (routingPeak_le spec.1.1) spec.2.1) over)
  · rename_i within
    cases hit : routeStable (fun _ => List.range (routingPeak items)) key items with
    | none =>
      have eq : (fun n => if n ≤ low then none else run n) = run := by
        funext n
        split
        · rename_i le
          by_cases same : n = low
          · subst n; exact hit.symm
          apply Eq.symm
          apply (routeStable_none_iff ..).mpr
          rintro ⟨ps,valid⟩
          exact same (Nat.le_antisymm le (routingPeak_le valid.1))
        · rfl
      exact congrArg (fun f => Threshold.findWith? f limit) eq
    | some pairs =>
      have valid := routeStable_valid _ _ hit
      cases h : stableSearch key items limit with
      | none =>
        rw [h] at spec
        exact False.elim (spec _ (Nat.le_of_not_gt within) ⟨pairs,valid⟩)
      | some pair =>
        obtain ⟨n,ps⟩ := pair
        rw [h] at spec
        have eq := Nat.le_antisymm (spec.2.2 _ ⟨pairs,valid⟩) (routingPeak_le spec.1.1)
        subst n
        have same := hit.symm.trans (search_hit key items _ _ _ h)
        rw [Option.some.inj same]

/-- Find the smallest pool of interchangeable channels up to the inclusive limit.
Channels are numbered from zero. Reject same-key overlaps before building choices. -/
def minimumStable (items : List (Booking I T)) (limit : Nat) :=
  if items.Pairwise (fun a b => key a = key b → a.slot.overlap b.slot = false) then
    peakSearch key items (min limit (items.map key).eraseDups.length)
  else none

/-- Capping the search preserves the full assignment, including its order. -/
theorem minimumStable_eq (items : List (Booking I T)) (limit : Nat) :
    minimumStable key items limit =
      Threshold.findWith? (fun n => routeStable (fun _ => List.range n) key items) limit := by
  let count := (items.map key).eraseDups.length
  change minimumStable key items limit = stableSearch key items limit
  have full := stableSearch_spec key items limit
  unfold minimumStable
  split
  · rename_i ok
    rw [peakSearch_eq]
    have enough := (stableDistinct_iff key items).mpr ok
    have small := stableSearch_spec key items (min limit count)
    cases a : stableSearch key items (min limit count) with
    | none =>
      rw [a] at small
      cases b : stableSearch key items limit with
      | none => rfl
      | some pair =>
        obtain ⟨n,ps⟩ := pair
        rw [b] at full
        exact False.elim (small n (Nat.le_min.mpr ⟨full.2.1,full.2.2 count enough⟩) ⟨ps,full.1⟩)
    | some pair =>
      obtain ⟨n,ps⟩ := pair
      rw [a] at small
      cases b : stableSearch key items limit with
      | none =>
        rw [b] at full
        exact False.elim (full n (Nat.le_trans small.2.1 (Nat.min_le_left ..)) ⟨ps,small.1⟩)
      | some pair =>
        obtain ⟨m,qs⟩ := pair
        rw [b] at full
        have eq := Nat.le_antisymm (small.2.2 m ⟨qs,full.1⟩) (full.2.2 n ⟨ps,small.1⟩)
        subst m
        have same := (search_hit key items _ _ _ a).symm.trans (search_hit key items _ _ _ b)
        rw [Option.some.inj same]
  · rename_i bad
    cases b : stableSearch key items limit with
    | none => rfl
    | some pair =>
      obtain ⟨n,ps⟩ := pair
      rw [b] at full
      exact False.elim (bad (stableNecessary _ key full.1))

theorem minimumStable_spec (items : List (Booking I T)) (limit : Nat) :
    let valid := fun n => StableRouting (fun _ => List.range n) key items
    match minimumStable key items limit with
    | none => ∀ n, n ≤ limit → ¬∃ pairs, valid n pairs
    | some (n,pairs) => valid n pairs ∧ n ≤ limit ∧ ∀ m, (∃ ps, valid m ps) → n ≤ m := by
  rw [minimumStable_eq]
  have spec := stableSearch_spec key items limit
  unfold stableSearch at spec
  cases h : Threshold.findWith? (fun n => routeStable (fun _ => List.range n) key items) limit <;>
    rw [h] at spec <;> exact spec

end

/-- Isolate an inclusion-minimal set of bookings that cannot share their channels. -/
def channelConflict (items : List (Booking I T)) : Option (List (Booking I T)) :=
  Assignment.conflict coexist (choices allowed) items

theorem channelConflict_none_iff (items : List (Booking I T)) :
    channelConflict allowed items = none ↔ Routable allowed items := by
  rw [channelConflict,Assignment.conflict_none_iff,feasible_iff]

theorem channelConflict_minimal {items core : List (Booking I T)}
    (h : channelConflict allowed items = some core) :
    core.Sublist items ∧ ¬ Routable allowed core ∧
    ∀ ys, ys.Sublist core → ys.length < core.length → Routable allowed ys := by
  simpa only [feasible_iff] using Assignment.conflict_minimal coexist (choices allowed) h

/-- Find a complete routing with booking i fixed to the requested channel. -/
def routeOn (items : List (Booking I T)) (i : Nat) (channel : C) :=
  Assignment.solveAt coexist (items.map (choices allowed)) i (fun p => p.2 == channel)

theorem routeOn_valid {items : List (Booking I T)} {i : Nat} {channel : C}
    {pairs : List (Booking I T × C)} (h : routeOn allowed items i channel = some pairs) :
    Routing allowed items pairs ∧ (pairs.map Prod.snd)[i]? = some channel := by
  obtain ⟨ok,p,atRow,eq⟩ := Assignment.solveAt_valid coexist h
  exact ⟨(valid_iff allowed items pairs).mp ok,by simp [atRow,beq_iff_eq.mp eq]⟩

/-- None marks a missing index. An empty list at an existing index means
the full queue cannot be routed. -/
def channelOptions (items : List (Booking I T)) (i : Nat) : Option (List C) :=
  items[i]?.map fun _ => Assignment.support coexist Prod.snd (items.map (choices allowed)) i

theorem channelOptions_iff {items : List (Booking I T)} {i : Nat} {options : List C}
    (h : channelOptions allowed items i = some options) (channel : C) :
    channel ∈ options ↔
      ∃ pairs, Routing allowed items pairs ∧ (pairs.map Prod.snd)[i]? = some channel := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Assignment.mem_support,valid_iff]

theorem channelOptions_routeOn {items : List (Booking I T)} {i : Nat} {options : List C}
    (h : channelOptions allowed items i = some options) (channel : C) :
    channel ∈ options ↔ (routeOn allowed items i channel).isSome := by
  rw [channelOptions_iff allowed h]
  simp only [routeOn,Assignment.solveAt_iff,valid_iff,List.getElem?_map,
    Option.map_eq_some_iff,beq_iff_eq]

/-- Distinguish an impossible queue, a forced routing and two distinct routings. -/
def classifyChannels (items : List (Booking I T)) :=
  Assignment.classifyBy coexist Prod.snd (items.map (choices allowed))

theorem classifyChannels_sound (items : List (Booking I T)) :
    Assignment.Multiplicity.Spec Prod.snd (Routing allowed items)
      (classifyChannels allowed items) := by
  have eq : Assignment.Valid coexist (items.map (choices allowed)) = Routing allowed items :=
    funext fun xs => propext (valid_iff allowed items xs)
  rw [← eq]
  exact Assignment.classifyBy_sound _ _ _

private def pin (request : Nat × C) : Assignment.Restriction (Booking I T × C) :=
  .pin Prod.snd request.1 request.2

/-- Keep every booking while diagnosing fixed (index, channel) requests. -/
def routePinned (items : List (Booking I T)) (pins : List (Nat × C)) :=
  Assignment.diagnose coexist pin (items.map (choices allowed)) pins

def Honors (items : List (Booking I T)) (pins : List (Nat × C))
    (pairs : List (Booking I T × C)) :=
  Routing allowed items pairs ∧
  ∀ p ∈ pins, (pairs.map Prod.snd)[p.1]? = some p.2

private theorem honors_iff (items : List (Booking I T)) (pins : List (Nat × C))
    (pairs : List (Booking I T × C)) :
    Assignment.ValidWith coexist pin (items.map (choices allowed)) pins pairs ↔
      Honors allowed items pins pairs := by
  simp only [Assignment.ValidWith,valid_iff,Honors,pin,Assignment.Restriction.pin,
    Assignment.Restriction.Holds,List.getElem?_map,Option.map_eq_some_iff,beq_iff_eq]

def PinSpec (items : List (Booking I T)) (pins : List (Nat × C)) :
    Assignment.Diagnosis (Booking I T × C) (Nat × C) → Prop
  | .invalidRow p => p ∈ pins ∧ items.length ≤ p.1
  | .assigned pairs => Honors allowed items pins pairs
  | .impossible => ¬ Routable allowed items
  | .conflict core => core.Sublist pins ∧ core ≠ [] ∧
    (∀ pairs, ¬ Honors allowed items core pairs) ∧
    ∀ ps, ps.Sublist core → ps.length < core.length → ∃ pairs, Honors allowed items ps pairs

theorem routePinned_sound (items : List (Booking I T)) (pins : List (Nat × C)) :
    PinSpec allowed items pins (routePinned allowed items pins) := by
  have ok := Assignment.diagnose_sound coexist pin (items.map (choices allowed)) pins
  unfold routePinned
  generalize Assignment.diagnose coexist pin (items.map (choices allowed)) pins = d at ok ⊢
  cases d <;> simp only [PinSpec,Assignment.DiagnosisSpec,valid_iff,honors_iff,Routable,
    not_exists,List.length_map] at ok ⊢ <;> exact ok

variable (cost : Nat × C → Nat)

/-- Preserve the order and multiplicity of requests for a different channel. -/
def missedPins (prefs : List (Nat × C)) (pairs : List (Booking I T × C)) :=
  prefs.filter fun p => (pairs[p.1]?.map Prod.snd) != some p.2

def channelPenalty (prefs : List (Nat × C)) (pairs : List (Booking I T × C)) :=
  ((missedPins prefs pairs).map cost).sum

private theorem unmet_eq (prefs : List (Nat × C)) (pairs : List (Booking I T × C)) :
    Assignment.unmet pin prefs pairs = missedPins prefs pairs := by
  apply List.filter_congr
  intro p _
  simp only [pin,Assignment.Restriction.pin,Assignment.Restriction.accepted]
  apply Bool.eq_iff_iff.mpr
  cases pairs[p.1]? <;> simp

private theorem penalty_eq (prefs : List (Nat × C)) (pairs : List (Booking I T × C)) :
    Assignment.penalty pin cost prefs pairs = channelPenalty cost prefs pairs := by
  simp only [Assignment.penalty,unmet_eq,channelPenalty]

/-- Keep every booking and fixed pin. Minimize the cost of missed preferences. -/
def routePreferred (items : List (Booking I T)) (fixed prefs : List (Nat × C)) :=
  Assignment.repair coexist pin cost (items.map (choices allowed)) fixed prefs

def PreferredSpec (items : List (Booking I T)) (fixed prefs : List (Nat × C)) :
    Assignment.RepairResult (Booking I T × C) (Nat × C) → Prop
  | .invalidRow p => p ∈ fixed ++ prefs ∧ items.length ≤ p.1
  | .impossible => ∀ pairs, ¬ Honors allowed items fixed pairs
  | .assigned pairs misses total =>
    Honors allowed items fixed pairs ∧ misses = missedPins prefs pairs ∧
    total = channelPenalty cost prefs pairs ∧
    ∀ other, Honors allowed items fixed other → total ≤ channelPenalty cost prefs other

theorem routePreferred_sound (items : List (Booking I T)) (fixed prefs : List (Nat × C)) :
    PreferredSpec allowed cost items fixed prefs (routePreferred allowed cost items fixed prefs) := by
  have ok := Assignment.repair_sound coexist pin cost (items.map (choices allowed)) fixed prefs
  unfold routePreferred
  generalize Assignment.repair coexist pin cost (items.map (choices allowed)) fixed prefs = d at ok ⊢
  cases d <;> simp only [PreferredSpec,Assignment.RepairSpec,honors_iff,unmet_eq,penalty_eq,
    List.length_map] at ok ⊢ <;> exact ok

/-- Search for a complete routing with an inclusive limit on missed preference costs. -/
def routeWithin (items : List (Booking I T)) (fixed prefs : List (Nat × C)) (budget : Nat) :=
  Assignment.repairWithin coexist pin cost (items.map (choices allowed)) fixed prefs budget

def WithinBudget (items : List (Booking I T)) (fixed prefs : List (Nat × C))
    (budget : Nat) (pairs : List (Booking I T × C)) :=
  (∀ p ∈ fixed ++ prefs, p.1 < items.length) ∧
  Honors allowed items fixed pairs ∧ channelPenalty cost prefs pairs ≤ budget

theorem routeWithin_iff (items : List (Booking I T)) (fixed prefs : List (Nat × C))
    (budget : Nat) :
    (routeWithin allowed cost items fixed prefs budget).isSome ↔
      ∃ pairs, WithinBudget allowed cost items fixed prefs budget pairs := by
  simp only [routeWithin,Assignment.repairWithin_iff,Assignment.WithinBudget,WithinBudget,
    honors_iff,penalty_eq,List.length_map]
  rfl

theorem routeWithin_valid {items : List (Booking I T)} {fixed prefs : List (Nat × C)}
    {budget total : Nat} {pairs : List (Booking I T × C)}
    (h : routeWithin allowed cost items fixed prefs budget = some (pairs,total)) :
    WithinBudget allowed cost items fixed prefs budget pairs ∧
    total = channelPenalty cost prefs pairs ∧
    ∀ other, Honors allowed items fixed other → total ≤ channelPenalty cost prefs other := by
  have ok := Assignment.repairWithin_valid coexist pin cost (items.map (choices allowed)) h
  simp only [Assignment.WithinBudget,WithinBudget,honors_iff,penalty_eq,List.length_map] at ok ⊢
  exact ok

section StableRepair
variable {K : Type} [DecidableEq K] (key : Booking I T → K)

/-- Preferences for an existing assignment, one per supplied slot in input order. -/
def slotPreferences (slots : List C) := slots.zipIdx.map Prod.swap

omit [DecidableEq C] in
theorem mem_slotPreferences (slots : List C) (i : Nat) (c : C) :
    (i,c) ∈ slotPreferences slots ↔ slots[i]? = some c := by
  simp [slotPreferences,List.mem_zipIdx_iff_getElem?]
  grind

theorem mem_missedSlots (slots : List C) (pairs : List (Booking I T × C)) (i : Nat) (c : C) :
    (i,c) ∈ missedPins (slotPreferences slots) pairs ↔
      slots[i]? = some c ∧ (pairs.map Prod.snd)[i]? ≠ some c := by
  simp [missedPins,mem_slotPreferences]

theorem StableRouting.audit {items : List (Booking I T)} {pairs : List (Booking I T × C)}
    (h : StableRouting allowed key items pairs) :
    (auditStable allowed key items (pairs.map Prod.snd)).ok := by
  apply (auditStable_iff ..).mpr
  rw [← List.zip_of_prod h.1.1 rfl]
  exact ⟨by rw [← h.1.1]; simp,h⟩

def StableHonors (items : List (Booking I T)) (fixed : List (Nat × C))
    (pairs : List (Booking I T × C)) :=
  StableRouting allowed key items pairs ∧
  ∀ p ∈ fixed, (pairs.map Prod.snd)[p.1]? = some p.2

private theorem stableHonors_iff (items : List (Booking I T)) (fixed : List (Nat × C))
    (pairs : List (Booking I T × C)) :
    Assignment.ValidWith (stablePair key) pin (items.map (choices allowed)) fixed pairs ↔
      StableHonors allowed key items fixed pairs := by
  simp only [Assignment.ValidWith,stable_iff,StableHonors,pin,Assignment.Restriction.pin,
    Assignment.Restriction.Holds,List.getElem?_map,Option.map_eq_some_iff,beq_iff_eq]

/-- Diagnose fixed slots without dropping any bookings or relaxing key stability. -/
def routeStablePinned (items : List (Booking I T)) (fixed : List (Nat × C)) :=
  Assignment.diagnose (stablePair key) pin (items.map (choices allowed)) fixed

theorem routeStablePinned_spec (items : List (Booking I T)) (fixed : List (Nat × C)) :
    match routeStablePinned allowed key items fixed with
    | .invalidRow p => p ∈ fixed ∧ items.length ≤ p.1
    | .impossible => ∀ pairs, ¬ StableRouting allowed key items pairs
    | .assigned pairs => StableHonors allowed key items fixed pairs
    | .conflict core => core.Sublist fixed ∧ core ≠ [] ∧
      (∀ pairs, ¬ StableHonors allowed key items core pairs) ∧
      ∀ ps, ps.Sublist core → ps.length < core.length →
        ∃ pairs, StableHonors allowed key items ps pairs := by
  have ok := Assignment.diagnose_sound (stablePair key) pin (items.map (choices allowed)) fixed
  unfold routeStablePinned
  generalize Assignment.diagnose (stablePair key) pin (items.map (choices allowed)) fixed = d at ok ⊢
  cases d <;> simp only [Assignment.DiagnosisSpec,stable_iff,stableHonors_iff,
    List.length_map] at ok ⊢ <;> exact ok

/-- Slots at one occurrence that extend to a complete stable routing with all
fixed requests. A missing occurrence returns none. -/
def stableOptions (items : List (Booking I T)) (fixed : List (Nat × C)) (i : Nat) :=
  items[i]?.map fun b => (allowed b).eraseDups.filter fun c =>
    (Assignment.solveWith (stablePair key) pin (items.map (choices allowed))
      ((i,c) :: fixed)).isSome

theorem stableOptions_iff {items : List (Booking I T)} {fixed : List (Nat × C)}
    {i : Nat} {options : List C}
    (h : stableOptions allowed key items fixed i = some options) (channel : C) :
    channel ∈ options ↔ ∃ pairs, StableHonors allowed key items fixed pairs ∧
      (pairs.map Prod.snd)[i]? = some channel := by
  obtain ⟨b,atRow,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [List.mem_filter,List.mem_eraseDups,Assignment.solveWith_iff,stableHonors_iff,
    StableHonors,List.forall_mem_cons]
  constructor
  · rintro ⟨_,pairs,ok,hit,rest⟩
    exact ⟨pairs,⟨ok,rest⟩,hit⟩
  · rintro ⟨pairs,⟨ok,rest⟩,hit⟩
    refine ⟨?_,pairs,ok,hit,rest⟩
    rw [← ok.1.1,List.getElem?_map] at atRow
    rw [List.getElem?_map] at hit
    obtain ⟨p,m,rfl⟩ := Option.map_eq_some_iff.mp atRow
    rw [m,Option.map_some] at hit
    rw [← Option.some.inj hit]
    exact ok.1.2.1 p (List.mem_of_getElem? m)

theorem stableOptions_none_iff (items : List (Booking I T)) (fixed : List (Nat × C)) (i : Nat) :
    stableOptions allowed key items fixed i = none ↔ items.length ≤ i := by
  simp [stableOptions]

theorem stableOptions_nodup {items : List (Booking I T)} {fixed : List (Nat × C)}
    {i : Nat} {options : List C}
    (h : stableOptions allowed key items fixed i = some options) : options.Nodup := by
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (eraseDups_nodup (allowed b)).filter _

theorem stableOptions_empty_iff (items : List (Booking I T)) (fixed : List (Nat × C)) (i : Nat)
    (inside : i < items.length) :
    stableOptions allowed key items fixed i = some [] ↔
      ¬∃ pairs, StableHonors allowed key items fixed pairs := by
  cases h : stableOptions allowed key items fixed i with
  | none => exact (Nat.not_le_of_lt inside ((stableOptions_none_iff ..).mp h)).elim
  | some options =>
    rw [Option.some.injEq,List.eq_nil_iff_forall_not_mem]
    constructor
    · rintro empty ⟨pairs,ok⟩
      have size : i < (pairs.map Prod.snd).length := by
        rw [← ok.1.1.1,List.length_map] at inside
        simpa using inside
      exact empty _ ((stableOptions_iff allowed key h _).mpr
        ⟨pairs,ok,List.getElem?_eq_getElem size⟩)
    · intro impossible c mem
      obtain ⟨pairs,ok,_⟩ := (stableOptions_iff allowed key h c).mp mem
      exact impossible ⟨pairs,ok⟩

variable (price : Nat × C → Nat)

/-- Repair an existing assignment at minimum change cost. Keep fixed slots and
reuse the same slot for each key. Unassigned trailing bookings have no preference. -/
def repairStable (items : List (Booking I T)) (fixed : List (Nat × C)) (slots : List C) :=
  Assignment.repair (stablePair key) pin price (items.map (choices allowed)) fixed
    (slotPreferences slots)

theorem repairStable_spec (items : List (Booking I T)) (fixed : List (Nat × C)) (slots : List C) :
    let prefs := slotPreferences slots
    match repairStable allowed key price items fixed slots with
    | .invalidRow p => p ∈ fixed ++ prefs ∧ items.length ≤ p.1
    | .impossible => ∀ pairs, ¬ StableHonors allowed key items fixed pairs
    | .assigned pairs changes total =>
      StableHonors allowed key items fixed pairs ∧
      (auditStable allowed key items (pairs.map Prod.snd)).ok ∧
      changes = missedPins prefs pairs ∧ total = channelPenalty price prefs pairs ∧
      ∀ other, StableHonors allowed key items fixed other → total ≤ channelPenalty price prefs other := by
  have ok := Assignment.repair_sound (stablePair key) pin price (items.map (choices allowed))
    fixed (slotPreferences slots)
  unfold repairStable
  generalize Assignment.repair (stablePair key) pin price (items.map (choices allowed))
    fixed (slotPreferences slots) = d at ok ⊢
  cases d <;> simp only [Assignment.RepairSpec,stableHonors_iff,unmet_eq,penalty_eq,
    List.length_map] at ok ⊢
  all_goals first | exact ok | exact ⟨ok.1,StableRouting.audit _ _ ok.1.1,ok.2⟩

/-- Search under an inclusive change budget. Invalid indices and infeasible
assignments also return none. -/
def repairStableWithin (items : List (Booking I T)) (fixed : List (Nat × C))
    (slots : List C) (budget : Nat) :=
  Assignment.repairWithin (stablePair key) pin price (items.map (choices allowed)) fixed
    (slotPreferences slots) budget

theorem repairStableWithin_spec (items : List (Booking I T)) (fixed : List (Nat × C))
    (slots : List C) (budget : Nat) :
    let prefs := slotPreferences slots
    let valid := fun ps => (∀ p ∈ fixed ++ prefs, p.1 < items.length) ∧
      StableHonors allowed key items fixed ps ∧ channelPenalty price prefs ps ≤ budget
    match repairStableWithin allowed key price items fixed slots budget with
    | none => ¬∃ ps, valid ps
    | some (ps,total) => valid ps ∧ total = channelPenalty price prefs ps ∧
      ∀ other, StableHonors allowed key items fixed other → total ≤ channelPenalty price prefs other := by
  unfold repairStableWithin
  cases h : Assignment.repairWithin (stablePair key) pin price (items.map (choices allowed))
      fixed (slotPreferences slots) budget with
  | none =>
    have ok := Assignment.repairWithin_iff (stablePair key) pin price (items.map (choices allowed))
      fixed (slotPreferences slots) budget
    rw [h] at ok
    simp only [Assignment.WithinBudget,stableHonors_iff,penalty_eq,List.length_map] at ok
    exact mt ok.mpr (by simp)
  | some pair =>
    obtain ⟨ps,total⟩ := pair
    have ok := Assignment.repairWithin_valid (stablePair key) pin price
      (items.map (choices allowed)) h
    simp only [Assignment.WithinBudget,stableHonors_iff,penalty_eq,List.length_map] at ok
    exact ok

end StableRepair

end Gamelib.Booking
