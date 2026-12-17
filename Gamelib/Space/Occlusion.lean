import Gamelib.Core.IndexedSearch
import Gamelib.Space.Framing

namespace Gamelib.CameraRig

variable {Id : Type} (rig : CameraRig)

/-- The camera origins at which a screen overlay covers part of a subject. -/
def blockedOrigins (world overlay : Rect) : Rect :=
  let x := world.x + 1 - (overlay.x + overlay.width)
  let y := world.y + 1 - (overlay.y + overlay.height)
  if world.width == 0 || world.height == 0 || overlay.width == 0 || overlay.height == 0 then
    ⟨0,0,0,0⟩
  else ⟨x,y,world.x + world.width - overlay.x - x,world.y + world.height - overlay.y - y⟩

theorem blockedOrigins_iff (world overlay : Rect) (p : Point2) :
    (blockedOrigins world overlay).contains p ↔
      world.overlaps (atOrigin p overlay) := by
  unfold blockedOrigins
  split <;> simp only [Rect.contains,Rect.overlaps,Bool.and_eq_true,decide_eq_true_eq] <;>
    simp [atOrigin] at * <;> omega

variable (targets : List (Target Id)) (overlays : List Rect)

/-- Every subject fits its assigned window and avoids every screen overlay. -/
def Unobscured (p : Point2) : Prop :=
  rig.Fits targets p ∧ ∀ t ∈ targets, ∀ r ∈ overlays, ¬ t.world.overlaps (atOrigin p r)

private def blockers :=
  targets.flatMap fun t => overlays.map fun r => blockedOrigins t.world r

private theorem avoids_iff (p : Point2) :
    (∀ b ∈ blockers targets overlays, ¬ b.contains p) ↔
      ∀ t ∈ targets, ∀ r ∈ overlays, ¬ t.world.overlaps (atOrigin p r) := by
  simp only [blockers,List.forall_mem_flatMap,List.forall_mem_map,blockedOrigins_iff]

private def Between (a b n : Nat) := (a ≤ n ∧ n ≤ b) ∨ (b ≤ n ∧ n ≤ a)

private theorem between_fits {a b p : Point2} (ha : rig.Fits targets a) (hb : rig.Fits targets b)
    (x : Between a.1 b.1 p.1) (y : Between a.2 b.2 p.2) : rig.Fits targets p := by
  obtain ⟨ba,sa⟩ := ha
  obtain ⟨bb,sb⟩ := hb
  unfold Between at x y
  constructor
  · simp only [Rect.fits,Bool.and_eq_true,decide_eq_true_eq] at ba bb ⊢
    simp [viewport] at ba bb ⊢
    omega
  · intro t m
    refine ⟨(sa t m).1,?_⟩
    have l := (sa t m).2
    have r := (sb t m).2
    simp only [Rect.fits,Bool.and_eq_true,decide_eq_true_eq] at l r ⊢
    simp [atOrigin] at l r ⊢
    omega

private def farCorner : Point2 :=
  (rig.bounds.x + rig.bounds.width,rig.bounds.y + rig.bounds.height)

/-- The full rectangle of feasible origins before HUD exclusions. -/
def frameBox : Rect :=
  match rig.frame targets (0,0), rig.frame targets rig.farCorner with
  | .ok a, .ok b => ⟨a.1,a.2,b.1+1-a.1,b.2+1-a.2⟩
  | _, _ => ⟨0,0,0,0⟩

private theorem axis_minima {base preferred : Point2} (fits : rig.Fits targets base)
    (best : ∀ q, rig.Fits targets q → travel base preferred ≤ travel q preferred)
    {p : Point2} (valid : rig.Fits targets p) :
    (base.1-preferred.1)+(preferred.1-base.1) ≤ (p.1-preferred.1)+(preferred.1-p.1) ∧
    (base.2-preferred.2)+(preferred.2-base.2) ≤ (p.2-preferred.2)+(preferred.2-p.2) := by
  have x := best (p.1,base.2) (rig.between_fits targets fits valid
    (by simp [Between]; omega) (by simp [Between]; omega))
  have y := best (base.1,p.2) (rig.between_fits targets fits valid
    (by simp [Between]; omega) (by simp [Between]; omega))
  simp only [travel] at x y
  omega

theorem frameBox_iff (p : Point2) : (rig.frameBox targets).contains p ↔ rig.Fits targets p := by
  have lo := rig.frame_spec targets (0,0)
  have hi := rig.frame_spec targets rig.farCorner
  unfold frameBox
  cases a : rig.frame targets (0,0) <;> rw [a] at lo
  · simp [Rect.contains,lo.2.2.2 p]
  cases b : rig.frame targets rig.farCorner <;> rw [b] at hi
  · simp [Rect.contains,hi.2.2.2 p]
  simp only [Rect.contains,decide_eq_true_eq]
  constructor
  · intro inside
    exact rig.between_fits targets lo.1 hi.1 (by unfold Between; omega) (by unfold Between; omega)
  · intro fits
    have weak (a b : Point2) (best : ∀ q, rig.Fits targets q → q ≠ a →
        travel a b < travel q b) (q) (ok : rig.Fits targets q) :
        travel a b ≤ travel q b := by
      by_cases h : q = a
      · simp [h]
      · exact Nat.le_of_lt (best q ok h)
    have small := rig.axis_minima targets lo.1 (weak _ _ lo.2) fits
    have large := rig.axis_minima targets hi.1 (weak _ _ hi.2) fits
    have bounds := fits.1
    have far := hi.1.1
    simp only [Rect.fits,Bool.and_eq_true,decide_eq_true_eq] at bounds far
    simp only [viewport] at bounds far
    simp only [farCorner] at small large
    omega

def clearRegions : List Rect :=
  (rig.frameBox targets).uncovered (blockers targets overlays)

theorem clearRegions_iff (p : Point2) :
    (∃ r ∈ rig.clearRegions targets overlays, r.contains p) ↔
      rig.Unobscured targets overlays p := by
  rw [clearRegions,Rect.uncovered_iff,frameBox_iff,avoids_iff]
  rfl

private def edges (base : Nat) (start size : Rect → Nat) (bs : List Rect) :=
  (base :: bs.flatMap fun r => [start r - 1,start r + size r]).eraseDups

private theorem edge_witness (base q : Nat) (start size : Rect → Nat) (bs : List Rect) :
    ∃ n ∈ edges base start size bs, Between base q n ∧
      ∀ r ∈ bs, start r ≤ n → n < start r + size r →
        start r ≤ q ∧ q < start r + size r := by
  let cuts := edges base start size bs
  have origin : base ∈ cuts := by simp [cuts,edges]
  have ends (r) (m : r ∈ bs) : start r - 1 ∈ cuts ∧ start r + size r ∈ cuts := by
    simp only [cuts,edges,List.mem_eraseDups,List.mem_cons,List.mem_flatMap]
    exact ⟨.inr ⟨r,m,by simp⟩,.inr ⟨r,m,by simp⟩⟩
  by_cases le : base ≤ q
  · let xs := cuts.filter fun x => x ≤ q
    have m : base ∈ xs := List.mem_filter.mpr ⟨origin,decide_eq_true le⟩
    have ne := List.ne_nil_of_mem m
    obtain ⟨hit,top⟩ := List.max?_eq_some_iff.mp (List.max?_eq_some_max ne)
    obtain ⟨mem,bound⟩ := List.mem_filter.mp hit
    have high := of_decide_eq_true bound
    refine ⟨_,mem,.inl ⟨top _ m,high⟩,?_⟩
    intro r hr low hi
    by_cases past : start r + size r ≤ q
    · exact (Nat.not_le_of_gt hi (top _ (List.mem_filter.mpr
        ⟨(ends r hr).2,decide_eq_true past⟩))).elim
    · omega
  · let xs := cuts.filter fun x => q ≤ x
    have m : base ∈ xs := List.mem_filter.mpr ⟨origin,decide_eq_true (by omega)⟩
    have ne := List.ne_nil_of_mem m
    obtain ⟨hit,bottom⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min ne)
    obtain ⟨mem,bound⟩ := List.mem_filter.mp hit
    have low := of_decide_eq_true bound
    refine ⟨_,mem,.inr ⟨low,bottom _ m⟩,?_⟩
    intro r hr lo hi
    by_cases prior : q < start r
    · have := bottom _ (List.mem_filter.mpr ⟨(ends r hr).1,decide_eq_true (by omega)⟩)
      omega
    · omega

private def accepts (p : Point2) :=
  rig.bounds.fits (rig.viewport p) && targets.all fun t =>
    rig.screen.fits t.window && (atOrigin p t.window).fits t.world

private theorem accepts_iff (p : Point2) :
    rig.accepts targets p ↔ rig.Fits targets p := by
  simp only [accepts,Fits,Bool.and_eq_true,List.all_eq_true]

/-- Check an authored origin without searching for a replacement. -/
def checkClear (p : Point2) : Bool :=
  rig.accepts targets p && targets.all fun t =>
    overlays.all fun r => !t.world.overlaps (atOrigin p r)

theorem checkClear_iff (p : Point2) :
    rig.checkClear targets overlays p ↔ rig.Unobscured targets overlays p := by
  simp [checkClear,accepts_iff,Unobscured]

private def candidates (bs : List Rect) (base : Point2) :=
  let xs := edges base.1 Rect.x Rect.width bs
  let ys := edges base.2 Rect.y Rect.height bs
  xs.flatMap fun x => (ys.map (x,·)).filter fun p =>
    rig.accepts targets p && !(bs.any fun b => b.contains p)

private theorem candidates_iff (base p : Point2) :
    let bs := blockers targets overlays
    p ∈ rig.candidates targets bs base ↔
      p.1 ∈ edges base.1 Rect.x Rect.width bs ∧ p.2 ∈ edges base.2 Rect.y Rect.height bs ∧
      rig.Unobscured targets overlays p := by
  obtain ⟨x,y⟩ := p
  unfold Unobscured
  rw [← avoids_iff]
  simp [candidates,List.mem_flatMap,accepts_iff,and_assoc]
  constructor
  · rintro ⟨a,m,n,rfl,ok⟩
    exact ⟨m,n,ok⟩
  · exact fun h => ⟨x,h.1,h.2.1,rfl,h.2.2⟩

private theorem approach {base q p preferred : Point2}
    (valid : rig.Fits targets base) (fits : rig.Fits targets q)
    (best : ∀ r, rig.Fits targets r → travel base preferred ≤ travel r preferred)
    (x : Between base.1 q.1 p.1) (y : Between base.2 q.2 p.2) :
    travel p preferred ≤ travel q preferred := by
  obtain ⟨hx,hy⟩ := rig.axis_minima targets valid best fits
  simp only [travel]
  have closer (a b c d : Nat) (mid : Between a b c)
      (h : (a-d)+(d-a) ≤ (b-d)+(d-b)) : (c-d)+(d-c) ≤ (b-d)+(d-b) := by
    unfold Between at mid
    omega
  have u := closer _ _ _ preferred.1 x (by omega)
  have v := closer _ _ _ preferred.2 y (by omega)
  omega

private theorem edgePlacement {base preferred : Point2}
    (valid : rig.Fits targets base)
    (best : ∀ r, rig.Fits targets r → travel base preferred ≤ travel r preferred)
    (q : Point2) (fits : rig.Fits targets q) :
    let bs := blockers targets overlays
    ∃ p : Point2, p.1 ∈ edges base.1 Rect.x Rect.width bs ∧
      p.2 ∈ edges base.2 Rect.y Rect.height bs ∧ rig.Fits targets p ∧
      travel p preferred ≤ travel q preferred ∧
      ∀ r ∈ bs, r.contains p → r.contains q := by
  obtain ⟨x,mx,hx,sx⟩ := edge_witness base.1 q.1 Rect.x Rect.width (blockers targets overlays)
  obtain ⟨y,my,hy,sy⟩ := edge_witness base.2 q.2 Rect.y Rect.height (blockers targets overlays)
  refine ⟨(x,y),mx,my,rig.between_fits targets valid fits hx hy,
    rig.approach targets valid fits best hx hy,?_⟩
  intro r m hit
  simp only [Rect.contains,decide_eq_true_eq] at hit ⊢
  exact ⟨(sx r m hit.1 hit.2.1).1,(sx r m hit.1 hit.2.1).2,sy r m hit.2.2.1 hit.2.2.2⟩

private theorem cover {base preferred : Point2}
    (valid : rig.Fits targets base)
    (best : ∀ r, rig.Fits targets r → travel base preferred ≤ travel r preferred)
    (q : Point2) (clear : rig.Unobscured targets overlays q) :
    ∃ p ∈ rig.candidates targets (blockers targets overlays) base,
      travel p preferred ≤ travel q preferred := by
  obtain ⟨p,mx,my,fits,le,sub⟩ := rig.edgePlacement targets overlays valid best q clear.1
  refine ⟨p,(rig.candidates_iff targets overlays base p).mpr ⟨mx,my,fits,?_⟩,le⟩
  apply (avoids_iff targets overlays _).mp
  exact fun r m hit => (avoids_iff targets overlays _).mpr clear.2 r m (sub r m hit)

/-- Find a nearest placement that avoids every overlay. A framing conflict
precedes the overlay check. A successful search with no free origin returns none. -/
def frameClear (preferred : Point2) : Except (Conflict Id) (Option Point2) :=
  (rig.frame targets preferred).map fun base =>
    let bs := blockers targets overlays
    if bs.any (fun b => b.contains base) then
      (rig.candidates targets bs base).minOn? (fun p => travel p preferred)
    else some base

theorem frameClear_spec (preferred : Point2) :
    match rig.frameClear targets overlays preferred with
    | .error issue => rig.frame targets preferred = .error issue ∧ ∀ p, ¬rig.Fits targets p
    | .ok none => (∃ p, rig.Fits targets p) ∧ ∀ p, ¬rig.Unobscured targets overlays p
    | .ok (some p) => rig.Unobscured targets overlays p ∧
        ∀ q, rig.Unobscured targets overlays q → travel p preferred ≤ travel q preferred := by
  have spec := rig.frame_spec targets preferred
  unfold frameClear
  cases h : rig.frame targets preferred <;> rw [h] at spec
  · exact ⟨rfl,spec.2.2.2⟩
  · rename_i base
    have best (q) (fits : rig.Fits targets q) : travel base preferred ≤ travel q preferred := by
      by_cases eq : q = base
      · exact Nat.le_of_eq (by rw [eq])
      exact Nat.le_of_lt (spec.2 q fits eq)
    dsimp only [Except.map]
    by_cases blocked : (blockers targets overlays).any (fun b => b.contains base)
    · rw [ite_eq_left blocked]
      have complete := rig.cover targets overlays spec.1 best
      cases hit : (rig.candidates targets (blockers targets overlays) base).minOn?
          (fun p => travel p preferred) with
      | none =>
        refine ⟨⟨base,spec.1⟩,fun q valid => ?_⟩
        obtain ⟨_,m,_⟩ := complete q valid
        have someResult := List.isSome_minOn?_of_mem (f := fun p => travel p preferred) m
        simp [hit] at someResult
      | some p =>
        have mem := List.minOn?_mem hit
        refine ⟨((rig.candidates_iff targets overlays base p).mp mem).2.2,fun q valid => ?_⟩
        obtain ⟨_,m,le⟩ := complete q valid
        have nearest := List.apply_get_minOn?_le_of_mem (f := fun p => travel p preferred) m
        rw [Option.get_of_eq_some _ hit] at nearest
        exact Nat.le_trans nearest le
    · rw [ite_eq_right blocked]
      refine ⟨⟨spec.1,(avoids_iff targets overlays base).mp ?_⟩,fun q valid => best q valid.1⟩
      simpa using blocked

/-- Every point on a required subject projects inside its screen window
and outside all overlays, including overlays that cross the screen edge. -/
theorem Unobscured.project {origin : Point2}
    (clear : rig.Unobscured targets overlays origin) {t : Target Id} (m : t ∈ targets)
    {world : Point2} (inside : t.world.contains world) :
    ∃ pt, (rig.camera origin).projection.apply world = some pt ∧ t.window.contains pt ∧
      ∀ r ∈ overlays, ¬r.contains pt := by
  obtain ⟨pt,hit,window⟩ := Fits.project rig clear.1 m inside
  refine ⟨pt,hit,window,fun r hr hidden => ?_⟩
  apply clear.2 t m r hr
  apply Rect.shared inside
  rw [← ((rig.project_iff origin world pt).mp hit).2]
  simp only [Rect.contains,decide_eq_true_eq] at hidden ⊢
  simp [atOrigin,viewport,Rect.offset]
  omega

private def blocks (p : Point2) (r : Rect) :=
  targets.any fun t => t.world.overlaps (atOrigin p r)

/-- Zero-based overlay positions covering at least one subject. A panel covering
several subjects appears once. Repeated panels retain separate positions. -/
def blockedOverlays (origin : Point2) : List Nat :=
  indicesWhere (blocks targets origin) overlays

theorem mem_blockedOverlays (origin : Point2) (i : Nat) :
    i ∈ blockedOverlays targets overlays origin ↔
      ∃ r, overlays[i]? = some r ∧ ∃ t ∈ targets, t.world.overlaps (atOrigin origin r) := by
  simp [blockedOverlays,mem_indicesWhere,blocks]

/-- Panel indices stay in input order and each position occurs at most once. -/
theorem blockedOverlays_sublist (origin : Point2) :
    (blockedOverlays targets overlays origin).Sublist (List.range overlays.length) :=
  indicesWhere_sublist _ _

private def repairChoices (base : Point2) :=
  let bs := blockers targets overlays
  let xs := edges base.1 Rect.x Rect.width bs
  let ys := edges base.2 Rect.y Rect.height bs
  base :: xs.flatMap fun x => (ys.map (x,·)).filter (rig.accepts targets)

private def repairScore (preferred p : Point2) :=
  [overlays.countP (blocks targets p),travel p preferred]

/-- Find a camera origin that fits every subject while hiding the fewest
overlays, then minimize Manhattan distance to the preferred origin. Return
the origin and the original positions of the panels to hide. A framing
conflict means that even removing all overlays cannot fit the subjects. -/
def frameRepair (preferred : Point2) : Except (Conflict Id) (Point2 × List Nat) :=
  (rig.frame targets preferred).map fun base =>
    if overlays.any (blocks targets base) then
      let options := rig.repairChoices targets overlays base
      let p := options.minOn (repairScore targets overlays preferred) (by simp [options,repairChoices])
      (p,blockedOverlays targets overlays p)
    else (base,[])

private theorem blocked_le {p q : Point2}
    (sub : ∀ r ∈ blockers targets overlays, r.contains p → r.contains q) :
    (blockedOverlays targets overlays p).length ≤ (blockedOverlays targets overlays q).length := by
  apply (List.nodup_range.sublist (blockedOverlays_sublist targets overlays p)).length_le_of_subset
  intro i hi
  obtain ⟨r,hit,t,mt,over⟩ := (mem_blockedOverlays targets overlays p i).mp hi
  refine (mem_blockedOverlays targets overlays q i).mpr ⟨r,hit,t,mt,?_⟩
  apply (blockedOrigins_iff t.world r q).mp
  exact sub _ (List.mem_flatMap.mpr ⟨t,mt,List.mem_map_of_mem (List.mem_of_getElem? hit)⟩)
    ((blockedOrigins_iff t.world r p).mpr over)

/-- Every feasible origin blocks at least as many overlays as the returned
one. Among origins blocking the same number, none requires a shorter pan. -/
theorem frameRepair_spec (preferred : Point2) :
    match rig.frameRepair targets overlays preferred with
    | .error issue => rig.frame targets preferred = .error issue ∧ ∀ p, ¬rig.Fits targets p
    | .ok (p,ids) => rig.Fits targets p ∧ ids = blockedOverlays targets overlays p ∧
        ∀ q, rig.Fits targets q →
          ids.length ≤ (blockedOverlays targets overlays q).length ∧
          (ids.length = (blockedOverlays targets overlays q).length →
            travel p preferred ≤ travel q preferred) := by
  have spec := rig.frame_spec targets preferred
  unfold frameRepair
  cases h : rig.frame targets preferred <;> rw [h] at spec
  · exact ⟨rfl,spec.2.2.2⟩
  rename_i base
  have best (r) (ok : rig.Fits targets r) : travel base preferred ≤ travel r preferred := by
    by_cases eq : r = base
    · exact Nat.le_of_eq (by rw [eq])
    exact Nat.le_of_lt (spec.2 r ok eq)
  dsimp only [Except.map]
  split
  case isFalse clear =>
    refine ⟨spec.1,?_,fun q valid => ⟨Nat.zero_le _,fun _ => best q valid⟩⟩
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m
    obtain ⟨r,hit,blocked⟩ := (mem_indicesWhere _ _ _).mp m
    exact clear (List.any_eq_true.mpr ⟨r,List.mem_of_getElem? hit,blocked⟩)
  let options := rig.repairChoices targets overlays base
  let score := repairScore targets overlays preferred
  let p := options.minOn score (by simp [options,repairChoices])
  have member : p ∈ options := List.minOn_mem
  have fits : rig.Fits targets p := by
    rcases List.mem_cons.mp member with eq | hit
    · exact eq.symm ▸ spec.1
    obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp hit
    exact (rig.accepts_iff targets p).mp (List.mem_filter.mp mem).2
  refine ⟨fits,rfl,?_⟩
  intro q valid
  obtain ⟨r,mx,my,fr,le,sub⟩ := rig.edgePlacement targets overlays spec.1 best q valid
  have mr : r ∈ options := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r.1,mx,
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r.2,my,rfl⟩,(rig.accepts_iff targets r).mpr fr⟩⟩)
  have good : score p ≤ score r := List.apply_minOn_le_of_mem mr
  have bound := blocked_le targets overlays sub
  simp only [p,options,score,repairScore,List.cons_le_cons_iff] at good
  simp only [blockedOverlays,indicesWhere_length] at bound ⊢
  omega

end Gamelib.CameraRig
