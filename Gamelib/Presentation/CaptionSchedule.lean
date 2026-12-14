import Gamelib.Presentation.CaptionPanel
import Gamelib.Presentation.CaptionTiming

namespace Gamelib.Caption.Panel

variable {C T : Type} (p : Panel C T) (lead linger : Nat)

/-- Keep each occurrence and its content in order. The input slots are
mandatory intervals, with lead and linger allowances at their edges. -/
def Retimed : List (Caption C) → List (Caption C) → Prop
  | [], [] => True
  | x :: xs, y :: ys => y.booking = x.booking ∧ y.content = x.content ∧
      Within x.slot lead linger y.slot ∧ Retimed xs ys
  | _, _ => False

/-- Apply a panel to shared cue keys through a locale's text lookup. -/
def onContent {K : Type} (lookup : K → C) : Panel K T where
  limit := p.limit
  tokens := p.tokens ∘ lookup
  measure := p.measure
  allowed := p.allowed
  ticks := p.ticks ∘ lookup

theorem check_onContent {K : Type} (lookup : K → C) (cues : List (Caption K)) (w : Nat) :
    (p.onContent lookup).check cues w =
      p.check (cues.map fun r => ⟨r.booking,lookup r.content,r.slot⟩) w := by
  apply Bool.eq_iff_iff.mpr
  rw [check_render_iff,check_render_iff]
  simp only [List.forall_mem_map,demand,List.filter_map,List.map_map,Function.comp_def]
  rfl

section Joint
variable (panels : List (Panel C T))

private def reading (c : C) := panels.foldr (fun q n => max (q.ticks c) n) 0

private theorem reading_le (c : C) (n : Nat) :
    reading panels c ≤ n ↔ ∀ q ∈ panels, q.ticks c ≤ n := by
  unfold reading
  induction panels with
  | nil => simp
  | cons q qs ih => simp [Nat.max_le,ih]

private def extra (r : Caption C) := reading panels r.content - (r.slot.stop - r.slot.start)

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
    reading panels y.content ≤ y.slot.stop - y.slot.start := by
  obtain ⟨e,em,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,hi,eq⟩ := List.mem_range'.mp em
  have := r.slot.ordered
  simp only [extend,extendBy,extra,Within] at *
  exact ⟨trivial,trivial,by omega,by omega⟩

private theorem shorten {r y : Caption C} (ok : Within r.slot lead linger y.slot)
    (long : reading panels r.content ≤ y.slot.stop - y.slot.start) :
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
  rw [check_render_iff] at ok ⊢
  obtain ⟨⟨time,wrap⟩,load⟩ := ok
  refine ⟨⟨fun r m => time r (List.mem_append_left _ m),
    fun r m => wrap r (List.mem_append_left _ m)⟩,fun t => ?_⟩
  specialize load t
  simp only [demand,List.filter_append,List.map_append,List.sum_append] at *
  omega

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

-- Every feasible exposure covers this interval, even when it can spend
-- spare ticks on either side. Its duration alone need not suffice for reading.
private def forced (r : Caption C) : Caption C :=
  let n := reading panels r.content
  {r with slot := ⟨min r.slot.start (r.slot.stop + linger - n),
    max r.slot.stop (r.slot.start - lead + n),by have := r.slot.ordered; omega⟩}


private theorem forced_spec {rows out : List (Caption C)}
    (ret : Retimed lead linger rows out)
    (time : ∀ r ∈ out, reading panels r.content ≤ r.slot.stop - r.slot.start)
    (wrap : ∀ r ∈ out, (p.render width r).isSome) :
    (∀ r ∈ rows, reading panels r.content ≤ r.slot.stop + linger - (r.slot.start - lead)) ∧
    (∀ r ∈ rows, (p.render width r).isSome) ∧
    ∀ t, demand (rows.map (forced lead linger panels)) (fun r => (p.render width r).getD []) t ≤
      demand out (fun r => (p.render width r).getD []) t := by
  induction rows generalizing out with
  | nil => simp [demand]
  | cons r rs ih =>
    cases out with
    | nil => contradiction
    | cons y ys =>
      rw [Retimed] at ret
      rw [List.forall_mem_cons] at time wrap
      obtain ⟨_,same,inside,tail⟩ := ret
      obtain ⟨long,times⟩ := time
      obtain ⟨a,b,load⟩ := ih tail times wrap.2
      rw [same] at long
      unfold Within at inside
      have eq : p.render width y = p.render width r := by simp [render,same]
      refine ⟨List.forall_mem_cons.mpr ⟨by omega,a⟩,
        List.forall_mem_cons.mpr ⟨eq ▸ wrap.1,b⟩,fun t => ?_⟩
      have imp : (forced lead linger panels r).slot.active t → y.slot.active t := by
        simp only [Window.active,forced,Bool.and_eq_true,decide_eq_true_eq]
        have := y.slot.ordered
        intro h
        obtain ⟨u,v⟩ := h
        have hu := of_decide_eq_true u
        have hv := of_decide_eq_true v
        omega
      have feq : p.render width (forced lead linger panels r) = p.render width r := rfl
      specialize load t
      cases hy : y.slot.active t <;> cases hz : (forced lead linger panels r).slot.active t <;>
        simp [demand,hy,hz,feq,eq] at load imp ⊢ <;> omega

-- Fixed rows and pending rows with forced reading intervals already consume lines.
-- After the cue's mandatory end, the first boundary without room caps its linger.
private def deadlines (r : Caption C) (others : List (Caption C)) :=
  let lines := ((p.render width r).getD []).length
  (p.capacity.profile () (p.schedule others width)).filterMap fun (t,n) =>
    if r.slot.stop ≤ t ∧ p.limit < n + lines then some (t - r.slot.stop) else none

private def lingerLimit (fixed : List (Caption C)) (r : Caption C) (rest : List (Caption C)) :=
  if linger = 0 ∨ extra panels r = 0 then linger else
    let others := fixed ++ rest.map (forced lead linger panels)
    (panels.flatMap fun q => q.deadlines width r others).foldr min linger

private theorem min_bounds (xs : List Nat) (n : Nat) :
    xs.foldr min n ≤ n ∧ ∀ a, a ≤ n → (∀ b ∈ xs, a ≤ b) → a ≤ xs.foldr min n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons,List.forall_mem_cons]
    exact ⟨Nat.le_trans (Nat.min_le_right ..) ih.1,fun a h m =>
      Nat.le_min.mpr ⟨m.1,ih.2 a h m.2⟩⟩

private theorem lingerLimit_le (fixed : List (Caption C)) (r : Caption C)
    (rest : List (Caption C)) : lingerLimit lead linger panels width fixed r rest ≤ linger := by
  unfold lingerLimit
  split
  · exact Nat.le_refl _
  · exact (min_bounds ..).1

private theorem bounded {fixed rest ys : List (Caption C)} {r y : Caption C}
    (same : y.content = r.content) (inside : Within r.slot lead linger y.slot)
    (tail : Retimed lead linger rest ys) (ok : checkAll panels width (fixed ++ y :: ys)) :
    Within r.slot lead (lingerLimit lead linger panels width fixed r rest) y.slot := by
  unfold Within at *
  refine ⟨inside.1,inside.2.1,inside.2.2.1,?_⟩
  suffices y.slot.stop - r.slot.stop ≤ lingerLimit lead linger panels width fixed r rest by omega
  unfold lingerLimit
  split
  · omega
  apply (min_bounds ..).2 _ (by omega)
  intro b m
  obtain ⟨q,hq,hb⟩ := List.mem_flatMap.mp m
  obtain ⟨⟨t,n⟩,mem,hit⟩ := List.mem_filterMap.mp hb
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i crowded
  obtain ⟨after,over⟩ := crowded
  have load := ((q.capacity.mem_profile () (q.schedule (fixed ++ rest.map (forced lead linger panels)) width) t n).mp mem).2
  rw [Capacity.loadAt,load_eq] at load
  have fits := ((q.check_render_iff _ _).mp (List.all_eq_true.mp ok q hq)).2 t
  have time : ∀ a ∈ ys, reading panels a.content ≤ a.slot.stop - a.slot.start := by
    intro a ma
    exact (reading_le ..).mpr fun u h =>
      ((u.check_render_iff _ _).mp (List.all_eq_true.mp ok u h)).1.1 a (by simp [ma])
  have wrap := ((q.check_render_iff _ _).mp (List.all_eq_true.mp ok q hq)).1.2
  have le := (q.forced_spec lead linger panels width tail time
    (fun a ma => wrap a (by simp [ma]))).2.2 t
  have eq : q.render width y = q.render width r := by simp [render,same]
  have stop : y.slot.stop ≤ t := by
    apply Nat.le_of_not_gt; intro lt
    have := r.slot.ordered
    have active : y.slot.active t := by simp [Window.active]; omega
    simp [demand,List.filter_append,active,eq] at fits load le
    omega
  simp only [Option.some.injEq] at hit
  omega

-- Stop at the first successful start time without materializing the range.
private def scan {A : Type} (f : Nat → Option A) (lo : Nat) : Nat → Option A
  | 0 => none
  | n + 1 => match f lo with
    | some a => some a
    | none => scan f (lo + 1) n

private theorem scan_eq {A : Type} (f : Nat → Option A) (lo n : Nat) :
    scan f lo n = (List.range' lo n).findSome? f := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    rw [scan,List.range'_succ,List.findSome?_cons,ih]
    cases f lo <;> rfl

private def tryChoices {A : Type} (r : Caption C) (f : Caption C → Option A) :=
  let needed := extra panels r
  let lo := needed - linger
  let hi := min needed (min lead r.slot.start)
  scan (f ∘ extendBy r needed) lo (hi + 1 - lo)

private theorem tryChoices_eq {A : Type} (r : Caption C) (f : Caption C → Option A) :
    tryChoices lead linger panels r f = (choices lead linger panels r).findSome? f := by
  simp only [tryChoices,scan_eq,choices,List.findSome?_map,extend]

private def search (fixed : List (Caption C)) : List (Caption C) → Option (List (Caption C))
  | [] => if checkAll panels width fixed then some [] else none
  | r :: rest => tryChoices lead (lingerLimit lead linger panels width fixed r rest) panels r fun z =>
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
        have long : reading panels y.content ≤ y.slot.stop - y.slot.start := by
          apply (reading_le ..).mpr
          intro q m
          exact ((q.check_render_iff _ _).mp (List.all_eq_true.mp ok q m)).1.1 y (by simp)
        rw [same] at long
        have withinLimit := bounded lead linger panels width same inside tail ok
        obtain ⟨z,mem,left,right⟩ := shorten lead _ panels withinLimit long
        obtain ⟨_,content,_,duration⟩ := choice_valid lead _ panels mem
        have good : checkAll panels width (fixed ++ z :: ys) := by
          apply List.all_eq_true.mpr
          intro q m
          exact q.check_shorten width (content.trans same.symm)
            ((reading_le ..).mp duration q m) left right (List.all_eq_true.mp ok q m)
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
      obtain ⟨a,b,c,_⟩ := choice_valid lead _ panels mem
      have cap := lingerLimit_le lead linger panels width fixed r rest
      have valid : Within r.slot lead linger z.slot := by unfold Within at *; omega
      exact ⟨⟨a,b,valid,spec.1⟩,by simpa using spec.2⟩

private def preferred (r : Caption C) : Caption C :=
  {r with slot := readingWindow r.slot lead linger (reading panels r.content)}

private theorem preferred_retimed (rows : List (Caption C)) :
    Retimed lead linger rows (rows.map (preferred lead linger panels)) := by
  induction rows with
  | nil => trivial
  | cons r rs ih => exact ⟨rfl,rfl,readingWindow_within ..,ih⟩

private def necessary (rows : List (Caption C)) :=
  (rows.all fun r => reading panels r.content ≤ r.slot.stop + linger - (r.slot.start - lead)) &&
    let required := rows.map (forced lead linger panels)
    panels.all fun q => {q with ticks := fun _ => 0}.check required width

private theorem necessary_of_fits {rows out : List (Caption C)}
    (ret : Retimed lead linger rows out) (fits : ∀ q ∈ panels, q.Fits out width) :
    necessary lead linger panels width rows := by
  have time : ∀ r ∈ out, reading panels r.content ≤ r.slot.stop - r.slot.start :=
    fun r m => (reading_le ..).mpr fun q h => (fits q h).1 r m
  rw [necessary,Bool.and_eq_true,List.all_eq_true]
  have spec := fun (q : Panel C T) h => (q.check_render_iff out width).mp ((q.check_iff out width).mpr (fits q h))
  constructor
  · intro r m
    apply decide_eq_true
    cases panels with
    | nil => simp [reading]
    | cons q qs =>
      exact (q.forced_spec lead linger _ width ret time (spec q (by simp)).1.2).1 r m
  · apply List.all_eq_true.mpr
    intro q h
    have fit := spec q h
    have result := q.forced_spec lead linger panels width ret time fit.1.2
    rw [check_render_iff]
    refine ⟨⟨by simp,?_⟩,fun t => Nat.le_trans (result.2.2 t) (fit.2 t)⟩
    intro r m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact result.2.1 a ma

/-- Use one set of timestamps for every panel. Each panel can use its
own text, reading time, line breaks and simultaneous line limit. -/
def retimeTogether (rows : List (Caption C)) :=
  let first := rows.map (preferred lead linger panels)
  if checkAll panels width first then some first
  else if necessary lead linger panels width rows then
    search lead linger panels width [] rows
  else none

theorem retimeTogether_spec (rows : List (Caption C)) :
    match retimeTogether lead linger panels width rows with
    | none => ∀ ys, Retimed lead linger rows ys → ¬ ∀ q ∈ panels, q.Fits ys width
    | some ys => Retimed lead linger rows ys ∧ ∀ q ∈ panels, q.Fits ys width := by
  unfold retimeTogether
  dsimp only
  by_cases ok : checkAll panels width (rows.map (preferred lead linger panels))
  · rw [ite_eq_left ok]
    exact ⟨preferred_retimed ..,fun q m => (q.check_iff _ _).mp (List.all_eq_true.mp ok q m)⟩
  rw [ite_eq_right ok]
  by_cases possible : necessary lead linger panels width rows
  · rw [ite_eq_left possible]
    simpa only [List.nil_append,checkAll,List.all_eq_true,check_iff] using
      search_spec lead linger panels width [] rows
  rw [ite_eq_right possible]
  intro ys valid fits
  exact possible (necessary_of_fits lead linger panels width valid fits)

def CanSynchronize (rows : List (Caption C)) (w : Nat) :=
  ∃ out, Retimed lead linger rows out ∧ ∀ q ∈ panels, q.Fits out w

theorem retimeTogether_iff (rows : List (Caption C)) :
    (retimeTogether lead linger panels width rows).isSome ↔
      CanSynchronize lead linger panels rows width := by
  have spec := retimeTogether_spec lead linger panels width rows
  cases h : retimeTogether lead linger panels width rows <;> rw [h] at spec
  · exact iff_of_false (by simp) (fun ⟨out,r,f⟩ => spec out r f)
  · exact iff_of_true rfl ⟨_,spec⟩

/-- Return the least common width and one synchronized track at that width. -/
def minimumTogether (rows : List (Caption C)) (screen : Nat) :=
  let run := fun w => retimeTogether lead linger panels w rows
  (Threshold.find? (fun w => (run w).isSome) screen).bind fun w => (run w).map (Prod.mk w)

theorem minimumTogether_spec (rows : List (Caption C)) (screen : Nat) :
    match minimumTogether lead linger panels rows screen with
    | none => ∀ w, w ≤ screen → ¬ CanSynchronize lead linger panels rows w
    | some (w,out) => Retimed lead linger rows out ∧ (∀ q ∈ panels, q.Fits out w) ∧
        w ≤ screen ∧ ∀ k, CanSynchronize lead linger panels rows k → w ≤ k := by
  let test := fun w => (retimeTogether lead linger panels w rows).isSome
  have mono : ∀ {a b}, CanSynchronize lead linger panels rows a → a ≤ b →
      CanSynchronize lead linger panels rows b := by
    rintro a b ⟨out,r,ok⟩ le
    exact ⟨out,r,fun q m => (ok q m).mono le⟩
  have spec := Threshold.find_spec test _ (fun w =>
    retimeTogether_iff lead linger panels w rows) mono screen
  unfold minimumTogether
  dsimp only
  cases h : Threshold.find? test screen <;> rw [h] at spec
  · exact spec
  · rename_i w
    obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp
      ((retimeTogether_iff lead linger panels w rows).mpr spec.1)
    have valid := retimeTogether_spec lead linger panels w rows
    rw [hit] at valid
    simp only [Option.bind_some,hit,Option.map_some]
    exact ⟨valid.1,valid.2,spec.2⟩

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

private theorem Retimed.matches {xs ys : List (Caption C)} (ok : Retimed lead linger xs ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, y.booking = x.booking ∧ Within x.slot lead linger y.slot) ∧
    (∀ y ∈ ys, ∃ x ∈ xs, y.booking = x.booking ∧ Within x.slot lead linger y.slot) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Retimed] at *
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨same,_,inside,tail⟩ := ok
      obtain ⟨a,b⟩ := ih tail
      constructor
      · intro r m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨y,by simp,same,inside⟩
        obtain ⟨q,mq,h⟩ := a r m
        exact ⟨q,List.mem_cons_of_mem _ mq,h⟩
      · intro r m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨x,by simp,same,inside⟩
        obtain ⟨q,mq,h⟩ := b r m
        exact ⟨q,List.mem_cons_of_mem _ mq,h⟩

/-- Starting from zero-margin captions prevents applying the allowances twice. -/
theorem Retimed.auditGain {I A : Type} [DecidableEq I] {xs ys : List (Caption C)}
    {lead linger : Nat} (ok : Retimed lead linger xs ys)
    {pool : VoicePool A} {bus : I} {bookings : List (Booking I A)}
    {fade : VoicePool.Voice A → Fade} {level : VoicePool.Voice A → Rat}
    {required : VoicePool.Voice A → Bool}
    (aligned : Caption.auditGain xs pool bus bookings fade level required 0 0 |>.ok) :
    (Caption.auditGain ys pool bus bookings fade level required lead linger).ok := by
  obtain ⟨cover,inside⟩ := (auditGain_iff ..).mp aligned
  obtain ⟨forward,back⟩ := Retimed.matches lead linger ok
  apply (auditGain_iff ..).mpr
  constructor
  · intro v m req t heard
    obtain ⟨x,mx,eq,on⟩ := cover v m req t heard
    obtain ⟨y,my,same,within⟩ := forward x mx
    refine ⟨y,my,same.trans eq,?_⟩
    unfold Within at within
    simp [Window.active] at on ⊢
    omega
  · intro y m
    obtain ⟨x,mx,same,within⟩ := back y m
    obtain ⟨d,md,eq,pos,lo,hi⟩ := inside x mx
    refine ⟨d,md,eq.trans same.symm,pos,?_⟩
    unfold Within at within
    omega

/-- Some timing meeting the margins admits legal line breaks at this width. -/
def CanRetime (rows : List (Caption C)) (w : Nat) :=
  ∃ out, Retimed lead linger rows out ∧ p.Fits out w

theorem retime_iff (rows : List (Caption C)) :
    (p.retime lead linger width rows).isSome ↔ p.CanRetime lead linger rows width := by
  have spec := p.retime_spec lead linger width rows
  cases h : p.retime lead linger width rows <;> rw [h] at spec
  · exact iff_of_false (by simp) (fun ⟨out,r,f⟩ => spec out r f)
  · exact iff_of_true rfl ⟨_,spec⟩

theorem CanRetime.mono {p : Panel C T} {lead linger : Nat} {rows : List (Caption C)}
    {a b : Nat} (ok : p.CanRetime lead linger rows a) (le : a ≤ b) :
    p.CanRetime lead linger rows b := by
  obtain ⟨out,r,f⟩ := ok
  exact ⟨out,r,f.mono le⟩

/-- Find the least width allowing both timing adjustments and line breaks. -/
def minimumRetimedWidth (rows : List (Caption C)) (screen : Nat) :=
  Threshold.find? (fun w => (p.retime lead linger w rows).isSome) screen

theorem minimumRetimedWidth_spec (rows : List (Caption C)) (screen : Nat) :
    match p.minimumRetimedWidth lead linger rows screen with
    | none => ∀ w, w ≤ screen → ¬ p.CanRetime lead linger rows w
    | some w => p.CanRetime lead linger rows w ∧ w ≤ screen ∧
        ∀ k, p.CanRetime lead linger rows k → w ≤ k :=
  Threshold.find_spec _ _ (fun w => p.retime_iff lead linger w rows)
    (fun ok le => ok.mono le) screen

section Locales

variable {L E : Type} (panel : L → Panel C T)
    (track : L → Except E (List (Caption C))) (locales : List L)

inductive TimedTracks (L E C : Type) where
  | empty
  | blocked (failures : List (L × Except E (List (Caption C))))
  | sized (width : Nat) (tracks : List (L × List (Caption C)))
  deriving Repr

private def adjust (w : Nat) (x : L × Except E (List (Caption C))) :=
  match x.2 with
  | .error _ => none
  | .ok rows => (panel x.1).retime lead linger w rows

def CanShare (w : Nat) :=
  ∀ l ∈ locales, ∃ rows, track l = .ok rows ∧ (panel l).CanRetime lead linger rows w

private theorem adjust_iff (w : Nat) (l : L) :
    (adjust lead linger panel w (l,track l)).isSome ↔
      ∃ rows, track l = .ok rows ∧ (panel l).CanRetime lead linger rows w := by
  cases track l <;> simp [adjust,retime_iff]

/-- Translate once per locale, then search for a common width. The adjusted
tracks retain locale order and include repeated locales. -/
def sharedRetime (screen : Nat) : TimedTracks L E C :=
  if locales.isEmpty then .empty else
    let samples := locales.map fun l => (l,track l)
    let failures := samples.filter fun x => !(adjust lead linger panel screen x).isSome
    if failures.isEmpty then
      let w := Threshold.least (fun k =>
        samples.all fun x => (adjust lead linger panel k x).isSome) screen
      .sized w (samples.map fun x => (x.1,(adjust lead linger panel w x).getD []))
    else .blocked failures

theorem sharedRetime_spec (screen : Nat) :
    match sharedRetime lead linger panel track locales screen with
    | .empty => locales = []
    | .blocked failures =>
      failures ≠ [] ∧ ∀ l result, (l,result) ∈ failures ↔ l ∈ locales ∧ track l = result ∧
        ∀ w, w ≤ screen → ¬ ∃ rows, track l = .ok rows ∧ (panel l).CanRetime lead linger rows w
    | .sized w tracks =>
      locales ≠ [] ∧ tracks.map Prod.fst = locales ∧ w ≤ screen ∧
      CanShare lead linger panel track locales w ∧
      (∀ k, CanShare lead linger panel track locales k → w ≤ k) ∧
      ∀ l out, (l,out) ∈ tracks → ∃ rows, track l = .ok rows ∧
        Retimed lead linger rows out ∧ (panel l).Fits out w := by
  let samples := locales.map fun l => (l,track l)
  let passes := fun k => samples.all fun x => (adjust lead linger panel k x).isSome
  have iff (k) : passes k ↔ CanShare lead linger panel track locales k := by
    simp [passes,samples,adjust_iff,CanShare]
  have mono : ∀ {a b}, CanShare lead linger panel track locales a → a ≤ b →
      CanShare lead linger panel track locales b := by
    intro a b ok le l m
    obtain ⟨rows,h,fit⟩ := ok l m
    exact ⟨rows,h,fit.mono le⟩
  unfold sharedRetime
  by_cases ne : locales.isEmpty
  · rw [ite_eq_left ne]
    exact List.isEmpty_iff.mp ne
  rw [ite_eq_right ne]
  by_cases all : (samples.filter fun x => !(adjust lead linger panel screen x).isSome).isEmpty
  · rw [ite_eq_left all]
    have fits : CanShare lead linger panel track locales screen := by
      simp [samples,List.filter_eq_nil_iff] at all
      intro l m
      apply (adjust_iff lead linger panel track screen l).mp
      exact Option.isSome_iff_ne_none.mpr (all l m)
    let w := Threshold.least passes screen
    obtain ⟨ok,best⟩ := Threshold.least_spec passes _ iff mono screen fits
    refine ⟨fun h => ne (List.isEmpty_iff.mpr h),by simp [Function.comp_def],
      best screen fits,ok,best,?_⟩
    intro l out m
    simp only [List.mem_map,Prod.mk.injEq] at m
    obtain ⟨_,⟨i,mi,rfl⟩,rfl,rfl⟩ := m
    obtain ⟨rows,h,can⟩ := ok i mi
    obtain ⟨ys,hit⟩ := Option.isSome_iff_exists.mp
      (((panel i).retime_iff lead linger w rows).mpr can)
    have spec := (panel i).retime_spec lead linger w rows
    rw [hit] at spec
    refine ⟨rows,h,?_⟩
    change Retimed lead linger rows ((adjust lead linger panel w (i,track i)).getD []) ∧
      (panel i).Fits ((adjust lead linger panel w (i,track i)).getD []) w
    rw [h]
    simpa [adjust,hit] using spec
  · rw [ite_eq_right all]
    refine ⟨fun h => all (List.isEmpty_iff.mpr h),?_⟩
    intro l result
    simp only [List.mem_filter,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i,m,rfl,rfl⟩,fail⟩
      refine ⟨m,rfl,?_⟩
      rintro w le ⟨rs,eq,ok⟩
      have pass := (adjust_iff lead linger panel track screen i).mpr ⟨rs,eq,ok.mono le⟩
      simp [pass] at fail
    · rintro ⟨m,rfl,no⟩
      refine ⟨⟨l,m,rfl,rfl⟩,?_⟩
      have fail : ¬ (adjust lead linger panel screen (l,track l)).isSome :=
        fun h => no screen (Nat.le_refl _) ((adjust_iff lead linger panel track screen l).mp h)
      simp [fail]

end Locales

end Gamelib.Caption.Panel
