import Gamelib.Core.NatRange
import Gamelib.Presentation.CaptionSchedule.Bounds

namespace Gamelib.Caption.Panel

variable {C T : Type} (p : Panel C T) (lead linger : Nat)

section Joint
variable (panels : List (Panel C T))

private def extra (r : Caption C) := requiredTicks panels r.content - (r.slot.stop - r.slot.start)

private def extendBy (r : Caption C) (needed early : Nat) : Caption C :=
  {r with slot := ⟨r.slot.start - early, r.slot.stop + (needed - early),by
    have := r.slot.ordered
    omega⟩}

private def extend (r : Caption C) := extendBy r (extra panels r)

private def choices (r : Caption C) :=
  let lo := extra panels r - linger
  let hi := min (extra panels r) (min lead r.slot.start)
  (List.range' lo (hi + 1 - lo)).map (extend panels r)

private theorem choice_valid {r y : Caption C} (m : y ∈ choices lead linger panels r) :
    y.booking = r.booking ∧ y.content = r.content ∧ Within r.slot lead linger y.slot ∧
    requiredTicks panels y.content ≤ y.slot.stop - y.slot.start := by
  obtain ⟨e,em,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp em
  have := r.slot.ordered
  simp only [extend,extendBy,extra,Within] at *
  exact ⟨trivial,trivial,by omega,by omega⟩

private theorem shorten {r y : Caption C} (ok : Within r.slot lead linger y.slot)
    (long : requiredTicks panels r.content ≤ y.slot.stop - y.slot.start) :
    ∃ z ∈ choices lead linger panels r, y.slot.start ≤ z.slot.start ∧ z.slot.stop ≤ y.slot.stop := by
  let e := min (extra panels r) (r.slot.start - y.slot.start)
  have := r.slot.ordered
  unfold Within at ok
  refine ⟨extend panels r e,List.mem_map.mpr ⟨e,?_,rfl⟩,?_⟩
  · apply List.mem_range'.mpr
    refine ⟨e - (extra panels r - linger),?_⟩
    dsimp only [e,extra]
    omega
  · dsimp only [extend,extendBy,e,extra]
    omega

variable (width : Nat)

private theorem check_prefix (xs ys : List (Caption C))
    (ok : p.check (xs ++ ys) width) : p.check xs width := by
  rw [check_iff] at ok ⊢
  exact ok.sublist (List.sublist_append_left _ _)

private theorem check_shorten {xs ys : List (Caption C)} {y z : Caption C}
    (same : z.content = y.content) (long : p.ticks z.content ≤ z.slot.stop - z.slot.start)
    (left : y.slot.start ≤ z.slot.start) (right : z.slot.stop ≤ y.slot.stop)
    (ok : p.check (xs ++ y :: ys) width) : p.check (xs ++ z :: ys) width := by
  rw [check_render_iff] at ok ⊢
  have eq : p.render width z = p.render width y := by simp [render,same]
  simp only [List.forall_mem_append,List.forall_mem_cons] at ok ⊢
  obtain ⟨⟨⟨a,_,b⟩,c,d,e⟩,load⟩ := ok
  refine ⟨⟨⟨a,long,b⟩,c,eq.symm ▸ d,e⟩,fun t => ?_⟩
  specialize load t
  have imp : z.slot.active t → y.slot.active t := by simp [Window.active]; omega
  cases hy : y.slot.active t <;> cases hz : z.slot.active t <;>
    simp [demand,List.filter_append,hy,hz,eq] at load imp ⊢ <;> omega

private def checkAll (rows : List (Caption C)) :=
  panels.all fun q => q.check rows width

-- Reserve the new row's lines, then find intervals in which the remaining
-- space cannot hold the fixed rows and the mandatory parts of later rows.
private def blocked (r : Caption C) (others : List (Caption C)) :=
  let lines := ((p.render width r).getD []).length
  {p.capacity with limit := p.limit - lines}.overloadSpans () (p.schedule others width)

private def margins (slot : Window) (blocked : List Window) : Nat × Nat :=
  blocked.foldl (fun pair w =>
    (min pair.1 (if w.stop ≤ slot.start then slot.start - w.stop else lead),
     min pair.2 (if slot.stop ≤ w.start then w.start - slot.stop else linger))) (lead,linger)

private theorem margins_spec (slot : Window) (ws : List Window) :
    let bounds := margins lead linger slot ws
    bounds.1 ≤ lead ∧ bounds.2 ≤ linger ∧
      ∀ y, Within slot lead linger y → (∀ w ∈ ws, ¬y.overlap w) →
        Within slot bounds.1 bounds.2 y := by
  rw [← List.reverse_reverse ws]
  generalize ws.reverse = rev
  induction rev with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ h _ => h⟩
  | cons w ws ih =>
    rw [List.reverse_cons]
    have step := ih
    simp only [margins,List.foldl_append,List.foldl_cons,List.foldl_nil] at step ⊢
    obtain ⟨lo,hi,valid⟩ := step
    refine ⟨Nat.le_trans (Nat.min_le_left ..) lo,Nat.le_trans (Nat.min_le_left ..) hi,?_⟩
    intro y inside clear
    have prev := valid y inside (fun a ha => clear a (by simp [ha]))
    have last := clear w (by simp)
    have := w.ordered
    have := slot.ordered
    simp [Window.overlap] at last
    unfold Within at *
    grind

private def room (custom : Bool) (fixed : List (Caption C)) (r : Caption C)
    (rest : List (Caption C)) :=
  if (lead == 0 && linger == 0) || (!custom && extra panels r == 0) then (lead,linger)
  else
    let others := fixed ++ rest.map (mandatoryRow lead linger panels)
    margins lead linger r.slot (panels.flatMap fun q => q.blocked width r others)

private theorem room_le (custom : Bool) (fixed : List (Caption C)) (r : Caption C)
    (rest : List (Caption C)) :
    let bounds := room lead linger panels width custom fixed r rest
    bounds.1 ≤ lead ∧ bounds.2 ≤ linger := by
  unfold room
  split
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact ⟨(margins_spec ..).1,(margins_spec ..).2.1⟩

private theorem bounded (custom : Bool) {fixed rest ys : List (Caption C)} {r y : Caption C}
    (same : y.content = r.content) (inside : Within r.slot lead linger y.slot)
    (tail : Retimed lead linger rest ys) (ok : checkAll panels width (fixed ++ y :: ys)) :
    let bounds := room lead linger panels width custom fixed r rest
    Within r.slot bounds.1 bounds.2 y.slot := by
  unfold room
  split
  · exact inside
  apply (margins_spec ..).2.2 y.slot inside
  intro w m overlap
  obtain ⟨q,hq,hb⟩ := List.mem_flatMap.mp m
  obtain ⟨t,active,on⟩ := (Window.shared ..).mp overlap
  let others := fixed ++ rest.map (mandatoryRow lead linger panels)
  let lines := ((q.render width r).getD []).length
  let residual := {q.capacity with limit := q.limit - lines}
  have load := (residual.overloadSpans_iff () (q.schedule others width) t).mp ⟨w,hb,on⟩
  change q.limit - lines < q.capacity.loadAt () (q.schedule others width) t at load
  rw [Capacity.loadAt,load_eq] at load
  have fits := ((q.check_render_iff _ _).mp (List.all_eq_true.mp ok q hq)).2 t
  have time : ∀ a ∈ ys, requiredTicks panels a.content ≤ a.slot.stop - a.slot.start := by
    intro a ma
    exact (requiredTicks_le ..).mpr fun u h =>
      ((u.check_render_iff _ _).mp (List.all_eq_true.mp ok u h)).1.1 a (by simp [ma])
  have wrap := ((q.check_render_iff _ _).mp (List.all_eq_true.mp ok q hq)).1.2
  have le := (q.mandatoryRow_spec lead linger panels width tail time
    (fun a ma => wrap a (by simp [ma]))).2.2 t
  have eq : q.render width y = q.render width r := by simp [render,same]
  simp [others,lines,demand,List.filter_append,active,eq] at fits load le
  omega

private def tryChoices {A : Type} (r : Caption C) (f : Caption C → Option A) :=
  let needed := extra panels r
  let lo := needed - linger
  let hi := min needed (min lead r.slot.start)
  NatRange.findSome? (f ∘ extendBy r needed) lo (hi + 1 - lo)

private theorem tryChoices_eq {A : Type} (r : Caption C) (f : Caption C → Option A) :
    tryChoices lead linger panels r f = (choices lead linger panels r).findSome? f := by
  simp only [tryChoices,NatRange.findSome_eq,choices,List.findSome?_map,extend]

private def search (fixed : List (Caption C)) : List (Caption C) → Option (List (Caption C))
  | [] => if checkAll panels width fixed then some [] else none
  | r :: rest =>
    let bounds := room lead linger panels width false fixed r rest
    tryChoices bounds.1 bounds.2 panels r fun z =>
      let next := fixed ++ [z]
      if checkAll panels width next then
        (search next rest).map (z :: ·)
      else none

private theorem search_spec (fixed rows : List (Caption C)) :
    match search lead linger panels width fixed rows with
    | none => ∀ ys, Retimed lead linger rows ys → ¬ checkAll panels width (fixed ++ ys)
    | some ys => Retimed lead linger rows ys ∧ checkAll panels width (fixed ++ ys) := by
  induction rows generalizing fixed with
  | nil =>
    rw [search]
    by_cases ok : checkAll panels width fixed
    · rw [ite_eq_left ok]; simp [Retimed,ok]
    · rw [ite_eq_right ok]
      intro ys
      cases ys <;> simp [Retimed,ok]
  | cons r rest ih =>
    rw [search,tryChoices_eq]
    split
    · rename_i miss
      intro ys valid ok
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨_,same,inside,tail⟩ := valid
        have long : requiredTicks panels y.content ≤ y.slot.stop - y.slot.start := by
          apply (requiredTicks_le ..).mpr
          intro q m
          exact ((q.check_render_iff _ _).mp (List.all_eq_true.mp ok q m)).1.1 y (by simp)
        rw [same] at long
        have withinLimit := bounded lead linger panels width false same inside tail ok
        obtain ⟨z,mem,left,right⟩ := shorten _ _ panels withinLimit long
        obtain ⟨_,content,_,duration⟩ := choice_valid _ _ panels mem
        have good : checkAll panels width (fixed ++ z :: ys) := by
          apply List.all_eq_true.mpr
          intro q m
          exact q.check_shorten width (content.trans same.symm)
            ((requiredTicks_le ..).mp duration q m) left right (List.all_eq_true.mp ok q m)
        have prefixOk : checkAll panels width (fixed ++ [z]) := by
          apply List.all_eq_true.mpr
          intro q m
          apply q.check_prefix width _ ys
          simpa using List.all_eq_true.mp good q m
        have bad := List.findSome?_eq_none_iff.mp miss z mem
        simp only [prefixOk,ite_true,Option.map_eq_none_iff] at bad
        have spec := ih (fixed ++ [z])
        rw [bad] at spec
        exact spec ys tail (by simpa using good)
    · rename_i hit
      obtain ⟨z,mem,choice⟩ := List.exists_of_findSome?_eq_some hit
      dsimp only at choice
      split at choice <;> try contradiction
      obtain ⟨ys,found,rfl⟩ := Option.map_eq_some_iff.mp choice
      have spec := ih (fixed ++ [z])
      rw [found] at spec
      obtain ⟨a,b,c,_⟩ := choice_valid _ _ panels mem
      have cap := room_le lead linger panels width false fixed r rest
      have valid : Within r.slot lead linger z.slot := by unfold Within at *; omega
      exact ⟨⟨a,b,valid,spec.1⟩,by simpa using spec.2⟩

/-- Use one set of timestamps for every panel. Each panel can use its
own text, reading time, line breaks and simultaneous line limit. -/
def retimeTogether (rows : List (Caption C)) :=
  let first := rows.map (preferredRow lead linger panels)
  if checkAll panels width first then some first
  else if checkMandatory lead linger panels width rows then
    search lead linger panels width [] rows
  else none

theorem retimeTogether_spec (rows : List (Caption C)) :
    match retimeTogether lead linger panels width rows with
    | none => ∀ ys, Retimed lead linger rows ys → ¬ ∀ q ∈ panels, q.Fits ys width
    | some ys => Retimed lead linger rows ys ∧ ∀ q ∈ panels, q.Fits ys width := by
  unfold retimeTogether
  dsimp only
  by_cases ok : checkAll panels width (rows.map (preferredRow lead linger panels))
  · rw [ite_eq_left ok]
    exact ⟨preferredRow_retimed ..,fun q m => (q.check_iff _ _).mp (List.all_eq_true.mp ok q m)⟩
  rw [ite_eq_right ok]
  by_cases possible : checkMandatory lead linger panels width rows
  · rw [ite_eq_left possible]
    simpa only [List.nil_append,checkAll,List.all_eq_true,check_iff] using
      search_spec lead linger panels width [] rows
  rw [ite_eq_right possible]
  intro ys valid fits
  exact possible (checkMandatory_of_fits lead linger panels width valid fits)

def CanSynchronize (rows : List (Caption C)) (w : Nat) :=
  ∃ out, Retimed lead linger rows out ∧ ∀ q ∈ panels, q.Fits out w

theorem retimeTogether_iff (rows : List (Caption C)) :
    (retimeTogether lead linger panels width rows).isSome ↔
      CanSynchronize lead linger panels rows width := by
  have spec := retimeTogether_spec lead linger panels width rows
  cases h : retimeTogether lead linger panels width rows <;> rw [h] at spec
  · exact iff_of_false (by simp) (fun ⟨out,r,f⟩ => spec out r f)
  · exact iff_of_true rfl ⟨_,spec⟩

instance instDecidableCanSynchronize (rows : List (Caption C)) :
    Decidable (CanSynchronize lead linger panels rows width) :=
  decidable_of_iff _ (retimeTogether_iff lead linger panels width rows)

theorem CanSynchronize.mono {panels : List (Panel C T)} {lead linger : Nat}
    {rows : List (Caption C)} {a b : Nat} (ok : CanSynchronize lead linger panels rows a)
    (le : a ≤ b) : CanSynchronize lead linger panels rows b := by
  obtain ⟨out,r,fit⟩ := ok
  exact ⟨out,r,fun q m => (fit q m).mono le⟩

-- A custom rule may reject a longer display even when a shorter one
-- works. Search every permissible duration, shortest first.
private def trySlots {A : Type} (r : Caption C) (f : Caption C → Option A) :=
  let first := extra panels r
  let early := min lead r.slot.start
  NatRange.findSome? (fun n =>
    let lo := n - linger
    NatRange.findSome? (fun e => f (extendBy r n e)) lo (min n early + 1 - lo))
    first (early + linger + 1 - first)

private def Admissible (r y : Caption C) :=
  y.booking = r.booking ∧ y.content = r.content ∧ Within r.slot lead linger y.slot ∧
    requiredTicks panels r.content ≤ y.slot.stop - y.slot.start

private theorem trySlots_spec {A : Type} (r : Caption C) (f : Caption C → Option A) :
    match trySlots lead linger panels r f with
    | none => ∀ y, Admissible lead linger panels r y → f y = none
    | some a => ∃ y, Admissible lead linger panels r y ∧ f y = some a := by
  simp only [trySlots,NatRange.findSome_eq]
  split
  · rename_i miss
    rintro ⟨b,c,⟨s,t,ord⟩⟩ ⟨hb,hc,inside,long⟩
    dsimp only [Within] at hb hc inside long
    subst b c
    let e := r.slot.start - s
    let n := e + (t - r.slot.stop)
    have first : n ∈ List.range' (extra panels r)
        (min lead r.slot.start + linger + 1 - extra panels r) := by
      apply List.mem_range'.mpr
      refine ⟨n - extra panels r,?_,?_⟩ <;> dsimp [n,e,extra] <;> omega
    have second : e ∈ List.range' (n - linger)
        (min n (min lead r.slot.start) + 1 - (n - linger)) := by
      apply List.mem_range'.mpr
      refine ⟨e - (n - linger),?_,?_⟩ <;> dsimp [n,e] <;> omega
    have h := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp miss n first) e second
    have eq : extendBy r n e = ⟨r.booking,r.content,⟨s,t,ord⟩⟩ := by
      simp [extendBy,n,e]
      omega
    rwa [eq] at h
  · rename_i hit
    obtain ⟨n,mn,inner⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨e,me,yes⟩ := List.exists_of_findSome?_eq_some inner
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp mn
    obtain ⟨j,hj,eq'⟩ := List.mem_range'.mp me
    refine ⟨_,?_,yes⟩
    simp only [Admissible,extendBy,Within,extra] at *
    have := r.slot.ordered
    exact ⟨trivial,trivial,by omega,by omega⟩

variable (allow : Caption C → Bool)

-- Every feasible replacement contains this interval. If the interval
-- itself passes, expanding it cannot free lines for another caption.
private def pinned (r : Caption C) : Option (Caption C) :=
  let z := mandatoryRow lead linger panels r
  if r.slot.start ≤ z.slot.start + lead && z.slot.stop ≤ r.slot.stop + linger &&
      requiredTicks panels r.content ≤ z.slot.stop - z.slot.start && allow z then some z
  else none

private theorem pinned_spec {r z : Caption C}
    (hit : pinned lead linger panels allow r = some z) :
    Admissible lead linger panels r z ∧ allow z ∧
    ∀ y, Admissible lead linger panels r y →
      y.slot.start ≤ z.slot.start ∧ z.slot.stop ≤ y.slot.stop := by
  unfold pinned at hit
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i ok
  cases Option.some.inj hit
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨⟨rfl,rfl,?_,ok.1.2⟩,ok.2,?_⟩
  · simp only [Within,mandatoryRow] at ok ⊢
    omega
  · rintro y ⟨_,_,inside,long⟩
    have := y.slot.ordered
    simp only [Within,mandatoryRow] at inside ⊢
    omega

private def searchWhere (fixed : List (Caption C)) : List (Caption C) → Option (List (Caption C))
  | [] => if checkAll panels width fixed then some [] else none
  | r :: rest =>
    match pinned lead linger panels allow r with
    | some z => (searchWhere (fixed ++ [z]) rest).map (z :: ·)
    | none =>
      let bounds := room lead linger panels width true fixed r rest
      trySlots bounds.1 bounds.2 panels r fun z =>
        let next := fixed ++ [z]
        if allow z && checkAll panels width next then
          (searchWhere next rest).map (z :: ·)
        else none

private theorem searchWhere_spec (fixed rows : List (Caption C)) :
    match searchWhere lead linger panels width allow fixed rows with
    | none => ∀ ys, Retimed lead linger rows ys → ys.all allow →
        ¬checkAll panels width (fixed ++ ys)
    | some ys => Retimed lead linger rows ys ∧ ys.all allow ∧ checkAll panels width (fixed ++ ys) := by
  induction rows generalizing fixed with
  | nil =>
    rw [searchWhere]
    by_cases ok : checkAll panels width fixed
    · rw [ite_eq_left ok]; simp [Retimed,ok]
    · rw [ite_eq_right ok]
      intro ys
      cases ys <;> simp [Retimed,ok]
  | cons r rest ih =>
    rw [searchWhere]
    cases pin : pinned lead linger panels allow r with
    | some z =>
      dsimp only
      obtain ⟨⟨booking,same,inside,long⟩,yes,subset⟩ := pinned_spec lead linger panels allow pin
      have spec := ih (fixed ++ [z])
      cases h : searchWhere lead linger panels width allow (fixed ++ [z]) rest <;> rw [h] at spec
      · intro ys valid accepted ok
        cases ys with
        | nil => contradiction
        | cons y ys =>
          obtain ⟨b,c,win,tail⟩ := valid
          have dur : requiredTicks panels r.content ≤ y.slot.stop - y.slot.start := by
            rw [← c,requiredTicks_le]
            intro q m
            exact ((q.check_render_iff _ _).mp (List.all_eq_true.mp ok q m)).1.1 y (by simp)
          obtain ⟨left,right⟩ := subset y ⟨b,c,win,dur⟩
          apply spec ys tail (Bool.and_eq_true_iff.mp accepted).2
          rw [List.append_assoc,List.singleton_append]
          apply List.all_eq_true.mpr
          intro q m
          rw [← same] at long
          exact q.check_shorten width (same.trans c.symm) ((requiredTicks_le ..).mp long q m)
            left right (List.all_eq_true.mp ok q m)
      · exact ⟨⟨booking,same,inside,spec.1⟩,Bool.and_eq_true_iff.mpr ⟨yes,spec.2.1⟩,
          by simpa using spec.2.2⟩
    | none =>
      let bounds := room lead linger panels width true fixed r rest
      generalize h : trySlots _ _ _ _ _ = result
      cases result with
      | none =>
        intro ys ret accepted ok
        cases ys with
        | nil => contradiction
        | cons y ys =>
          obtain ⟨booking,same,inside,tail⟩ := ret
          obtain ⟨yes,remaining⟩ := Bool.and_eq_true_iff.mp accepted
          have long : requiredTicks panels r.content ≤ y.slot.stop - y.slot.start := by
            rw [← same,requiredTicks_le]
            intro q m
            exact ((q.check_render_iff _ _).mp (List.all_eq_true.mp ok q m)).1.1 y (by simp)
          have withinLimit := bounded lead linger panels width true same inside tail ok
          have prefixOk : checkAll panels width (fixed ++ [y]) := by
            apply List.all_eq_true.mpr
            intro q m
            apply q.check_prefix width _ ys
            simpa using List.all_eq_true.mp ok q m
          have miss := trySlots_spec bounds.1 bounds.2 panels r
            (fun z => if allow z && checkAll panels width (fixed ++ [z]) then
              (searchWhere lead linger panels width allow (fixed ++ [z]) rest).map (z :: ·) else none)
          rw [h] at miss
          have bad := miss y ⟨booking,same,withinLimit,long⟩
          simp [yes,prefixOk] at bad
          have spec := ih (fixed ++ [y])
          rw [bad] at spec
          exact spec ys tail remaining (by simpa using ok)
      | some result =>
        have hit := trySlots_spec bounds.1 bounds.2 panels r
          (fun z => if allow z && checkAll panels width (fixed ++ [z]) then
            (searchWhere lead linger panels width allow (fixed ++ [z]) rest).map (z :: ·) else none)
        rw [h] at hit
        obtain ⟨z,⟨booking,same,inside,_⟩,choice⟩ := hit
        split at choice <;> try contradiction
        rename_i good
        obtain ⟨ys,found,rfl⟩ := Option.map_eq_some_iff.mp choice
        have spec := ih (fixed ++ [z])
        rw [found] at spec
        have cap := room_le lead linger panels width true fixed r rest
        change bounds.1 ≤ lead ∧ bounds.2 ≤ linger at cap
        have valid : Within r.slot lead linger z.slot := by unfold Within at *; omega
        exact ⟨⟨booking,same,valid,spec.1⟩,Bool.and_eq_true_iff.mpr
          ⟨(Bool.and_eq_true_iff.mp good).1,spec.2.1⟩,by simpa using spec.2.2⟩

/-- Search shared schedules under an additional per-occurrence rule.
The rule may depend on the proposed timestamps and need not be monotone. -/
def retimeWhere (rows : List (Caption C)) :=
  let first := rows.map (preferredRow lead linger panels)
  if first.all allow && checkAll panels width first then some first
  else if checkMandatoryWhere lead linger panels width allow rows then
    searchWhere lead linger panels width allow [] rows
  else none

theorem retimeWhere_spec (rows : List (Caption C)) :
    match retimeWhere lead linger panels width allow rows with
    | none => ∀ ys, Retimed lead linger rows ys → ys.all allow → ¬ ∀ q ∈ panels, q.Fits ys width
    | some ys => Retimed lead linger rows ys ∧ ys.all allow ∧ ∀ q ∈ panels, q.Fits ys width := by
  unfold retimeWhere
  dsimp only
  let first := rows.map (preferredRow lead linger panels)
  by_cases ready : (first.all allow && checkAll panels width first) = true
  · rw [ite_eq_left ready]
    obtain ⟨allowed,fit⟩ := Bool.and_eq_true_iff.mp ready
    exact ⟨preferredRow_retimed ..,allowed,
      fun q m => (q.check_iff _ _).mp (List.all_eq_true.mp fit q m)⟩
  rw [ite_eq_right ready]
  by_cases ok : checkMandatoryWhere lead linger panels width allow rows
  · rw [ite_eq_left ok]
    simpa only [List.nil_append,checkAll,List.all_eq_true,check_iff] using
      searchWhere_spec lead linger panels width allow [] rows
  · rw [ite_eq_right ok]
    exact fun _ ret valid fits => ok (checkMandatoryWhere_of_fits lead linger panels width allow ret valid fits)

def CanRetimeWhere (rows : List (Caption C)) (w : Nat) :=
  ∃ ys, Retimed lead linger rows ys ∧ ys.all allow ∧ ∀ q ∈ panels, q.Fits ys w

theorem retimeWhere_iff (rows : List (Caption C)) :
    (retimeWhere lead linger panels width allow rows).isSome ↔
      CanRetimeWhere lead linger panels allow rows width := by
  have spec := retimeWhere_spec lead linger panels width allow rows
  cases h : retimeWhere lead linger panels width allow rows <;> rw [h] at spec
  · exact iff_of_false (by simp) (fun ⟨out,r,a,f⟩ => spec out r a f)
  · exact iff_of_true rfl ⟨_,spec⟩

instance instDecidableCanRetimeWhere (rows : List (Caption C)) :
    Decidable (CanRetimeWhere lead linger panels allow rows width) :=
  decidable_of_iff _ (retimeWhere_iff lead linger panels width allow rows)

theorem CanRetimeWhere.mono {panels : List (Panel C T)} {lead linger : Nat}
    {allow : Caption C → Bool} {rows : List (Caption C)} {a b : Nat}
    (ok : CanRetimeWhere lead linger panels allow rows a) (le : a ≤ b) :
    CanRetimeWhere lead linger panels allow rows b := by
  obtain ⟨out,r,valid,fit⟩ := ok
  exact ⟨out,r,valid,fun q m => (fit q m).mono le⟩

end Joint

variable (width : Nat)

/-- Find a joint timing and wrapping at the given width. Try the latest
starts first and abandon a prefix as soon as it exceeds the panel limit. -/
def retime (rows : List (Caption C)) := retimeTogether lead linger [p] width rows

theorem retime_spec (rows : List (Caption C)) :
    match p.retime lead linger width rows with
    | none => ∀ ys, Retimed lead linger rows ys → ¬ p.Fits ys width
    | some ys => Retimed lead linger rows ys ∧ p.Fits ys width := by
  simpa [retime] using retimeTogether_spec lead linger [p] width rows

/-- Some timing meeting the margins admits legal line breaks at this width. -/
def CanRetime (rows : List (Caption C)) (w : Nat) :=
  ∃ out, Retimed lead linger rows out ∧ p.Fits out w

theorem retime_iff (rows : List (Caption C)) :
    (p.retime lead linger width rows).isSome ↔ p.CanRetime lead linger rows width := by
  have spec := p.retime_spec lead linger width rows
  cases h : p.retime lead linger width rows <;> rw [h] at spec
  · exact iff_of_false (by simp) (fun ⟨out,r,f⟩ => spec out r f)
  · exact iff_of_true rfl ⟨_,spec⟩

instance instDecidableCanRetime (rows : List (Caption C)) :
    Decidable (CanRetime p lead linger rows width) :=
  decidable_of_iff _ (retime_iff p lead linger width rows)

theorem CanRetime.mono {p : Panel C T} {lead linger : Nat} {rows : List (Caption C)}
    {a b : Nat} (ok : p.CanRetime lead linger rows a) (le : a ≤ b) :
    p.CanRetime lead linger rows b := by
  obtain ⟨out,r,f⟩ := ok
  exact ⟨out,r,f.mono le⟩

end Gamelib.Caption.Panel
