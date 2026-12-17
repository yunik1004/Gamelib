import Gamelib.Presentation.CaptionSchedule.Basic

namespace Gamelib.Caption.Panel

variable {C T : Type} (p : Panel C T) (lead linger : Nat)

variable (panels : List (Panel C T))

/-- Longest reading time for this content across the supplied panels. -/
def requiredTicks (c : C) := panels.foldr (fun q n => max (q.ticks c) n) 0

theorem requiredTicks_le (c : C) (n : Nat) :
    requiredTicks panels c ≤ n ↔ ∀ q ∈ panels, q.ticks c ≤ n := by
  unfold requiredTicks
  induction panels with
  | nil => simp
  | cons q qs ih => simp [Nat.max_le,ih]

variable (width : Nat)

/-- Every feasible exposure contains this interval. Its duration alone can
fall short of the required reading time. -/
def mandatoryRow (r : Caption C) : Caption C :=
  let n := requiredTicks panels r.content
  {r with slot := ⟨min r.slot.start (r.slot.stop + linger - n),
    max r.slot.stop (r.slot.start - lead + n),by have := r.slot.ordered; omega⟩}

theorem mandatoryRow_spec {rows out : List (Caption C)}
    (ret : Retimed lead linger rows out)
    (time : ∀ r ∈ out, requiredTicks panels r.content ≤ r.slot.stop - r.slot.start)
    (wrap : ∀ r ∈ out, (p.render width r).isSome) :
    (∀ r ∈ rows, requiredTicks panels r.content ≤ r.slot.stop + linger - (r.slot.start - lead)) ∧
    (∀ r ∈ rows, (p.render width r).isSome) ∧
    ∀ t, demand (rows.map (mandatoryRow lead linger panels)) (fun r => (p.render width r).getD []) t ≤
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
      have imp : (mandatoryRow lead linger panels r).slot.active t → y.slot.active t := by
        simp only [Window.active,mandatoryRow,Bool.and_eq_true,decide_eq_true_eq]
        have := y.slot.ordered
        intro h
        obtain ⟨u,v⟩ := h
        have hu := of_decide_eq_true u
        have hv := of_decide_eq_true v
        omega
      have feq : p.render width (mandatoryRow lead linger panels r) = p.render width r := rfl
      specialize load t
      cases hy : y.slot.active t <;> cases hz : (mandatoryRow lead linger panels r).slot.active t <;>
        simp [demand,hy,hz,feq,eq] at load imp ⊢ <;> omega

/-- Spend linger first, then lead, using the longest reading time. -/
def preferredRow (r : Caption C) : Caption C :=
  {r with slot := readingWindow r.slot lead linger (requiredTicks panels r.content)}

theorem preferredRow_retimed (rows : List (Caption C)) :
    Retimed lead linger rows (rows.map (preferredRow lead linger panels)) := by
  induction rows with
  | nil => trivial
  | cons r rs ih => exact ⟨rfl,rfl,readingWindow_within ..,ih⟩

/-- Check reading time, wrapping and line demand on mandatory intervals.
Failure rules out every schedule. Passing leaves the flexible time unresolved. -/
def checkMandatory (rows : List (Caption C)) :=
  (rows.all fun r => requiredTicks panels r.content ≤ r.slot.stop + linger - (r.slot.start - lead)) &&
    let required := rows.map (mandatoryRow lead linger panels)
    panels.all fun q => {q with ticks := fun _ => 0}.check required width

theorem checkMandatory_of_fits {rows out : List (Caption C)}
    (ret : Retimed lead linger rows out) (fits : ∀ q ∈ panels, q.Fits out width) :
    checkMandatory lead linger panels width rows := by
  have time : ∀ r ∈ out, requiredTicks panels r.content ≤ r.slot.stop - r.slot.start :=
    fun r m => (requiredTicks_le ..).mpr fun q h => (fits q h).1 r m
  rw [checkMandatory,Bool.and_eq_true,List.all_eq_true]
  have spec := fun (q : Panel C T) h => (q.check_render_iff out width).mp ((q.check_iff out width).mpr (fits q h))
  constructor
  · intro r m
    apply decide_eq_true
    cases panels with
    | nil => simp [requiredTicks]
    | cons q qs =>
      exact (q.mandatoryRow_spec lead linger _ width ret time (spec q (by simp)).1.2).1 r m
  · apply List.all_eq_true.mpr
    intro q h
    have fit := spec q h
    have result := q.mandatoryRow_spec lead linger panels width ret time fit.1.2
    rw [check_render_iff]
    refine ⟨⟨by simp,?_⟩,fun t => Nat.le_trans (result.2.2 t) (fit.2 t)⟩
    intro r m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact result.2.1 a ma

variable (allow : Caption C → Bool)

-- A row whose mandatory interval uses both allowances has only one placement.
private def fixedAllowed (r : Caption C) :=
  let z := mandatoryRow lead linger panels r
  if z.slot.start = r.slot.start - lead ∧ z.slot.stop = r.slot.stop + linger then allow z
  else true

private theorem fixedAllowed_of_fits {rows out : List (Caption C)}
    (ret : Retimed lead linger rows out) (valid : out.all allow)
    (time : ∀ r ∈ out, requiredTicks panels r.content ≤ r.slot.stop - r.slot.start) :
    rows.all (fixedAllowed lead linger panels allow) := by
  induction rows generalizing out with
  | nil => rfl
  | cons x xs ih =>
    cases out with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨booking,content,inside,tail⟩ := ret
      rw [List.all_cons,Bool.and_eq_true] at valid ⊢
      obtain ⟨long,times⟩ := List.forall_mem_cons.mp time
      refine ⟨?_,ih tail valid.2 times⟩
      unfold fixedAllowed
      dsimp only
      split
      · rename_i fixed
        have eq : mandatoryRow lead linger panels x = y := by
          rw [content] at long
          have := y.slot.ordered
          simp only [Within,mandatoryRow] at inside fixed ⊢
          have left : min x.slot.start (x.slot.stop + linger - requiredTicks panels x.content) =
              y.slot.start := by omega
          have right : max x.slot.stop (x.slot.start - lead + requiredTicks panels x.content) =
              y.slot.stop := by omega
          obtain ⟨_,_,⟨_,_,_⟩⟩ := y
          simp only [Caption.mk.injEq,Window.mk.injEq]
          exact ⟨booking.symm,content.symm,left,right⟩
        exact eq.symm ▸ valid.1
      · rfl

/-- Reject mandatory line conflicts and custom rules that reject a row's
only placement. Flexible rows still require a search. -/
def checkMandatoryWhere (rows : List (Caption C)) :=
  rows.all (fixedAllowed lead linger panels allow) &&
    checkMandatory lead linger panels width rows

theorem checkMandatoryWhere_of_fits {rows out : List (Caption C)}
    (ret : Retimed lead linger rows out) (valid : out.all allow)
    (fits : ∀ q ∈ panels, q.Fits out width) :
    checkMandatoryWhere lead linger panels width allow rows := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,checkMandatory_of_fits lead linger panels width ret fits⟩
  exact fixedAllowed_of_fits lead linger panels allow ret valid fun r m =>
    (requiredTicks_le ..).mpr fun q h => (fits q h).1 r m

end Gamelib.Caption.Panel
