import Gamelib.Core.Foundation.Lists
import Gamelib.Time.Routing.Audit
import Gamelib.Time.Channels
import Gamelib.Time.Capacity.Peak.Basic

/-! Find peak demand and route an interchangeable pool in booking order. -/

namespace Gamelib.Booking
variable {I T C : Type} [DecidableEq C] (allowed : Booking I T → List C)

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

end Gamelib.Booking
