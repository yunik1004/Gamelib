import Gamelib.Presentation.CaptionLayers.Mask

namespace Gamelib.Caption.GlyphMask

/-- Expand a mask into covered screen coordinates and exact coverage values. -/
def pixels (m : GlyphMask) : List (Point2 × Rat) :=
  m.patches.flatMap fun p => p.rect.points.map (·,p.coverage)

private def emit (x y n : Nat) (v : UInt8) : List InkPatch :=
  if h : v.toNat = 0 then [] else
    [{rect := ⟨x,y,n,1⟩, coverage := v.toNat / (255 : Rat)
      valid := by
        constructor
        · rw [Rat.lt_div_iff (by decide +kernel : (0 : Rat) < 255),Rat.zero_mul,Rat.natCast_pos]
          omega
        · rw [← Rat.not_lt,Rat.lt_div_iff (by decide +kernel : (0 : Rat) < 255),Rat.one_mul]
          change ¬ (↑(255 : Nat) : Rat) < ↑v.toNat
          rw [Rat.natCast_lt_natCast]
          have := v.toNat_lt
          omega}]

private theorem split (v : UInt8) (xs : List UInt8) :
    List.replicate (xs.takeWhile (· == v)).length v ++ xs.dropWhile (· == v) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = v
    · subst a
      simp [List.takeWhile,List.dropWhile,List.replicate_succ,ih]
    · simp [List.takeWhile,List.dropWhile,show (a == v) = false by simp [h]]

private theorem shorter (v : UInt8) (xs : List UInt8) :
    (xs.dropWhile (· == v)).length < (v::xs).length := by
  have := congrArg List.length (split v xs)
  simp at this ⊢
  omega

private def scan (x y : Nat) : List UInt8 → List InkPatch
  | [] => []
  | v::xs =>
    let n := (xs.takeWhile (· == v)).length + 1
    emit x y n v ++ scan (x+n) y (xs.dropWhile (· == v))
termination_by xs => xs.length
decreasing_by exact shorter _ _

private def rowPixels (x y : Nat) (xs : List UInt8) :=
  (xs.zipIdx x).filterMap fun (v,i) =>
    if v.toNat = 0 then none else some ((i,y),v.toNat / (255 : Rat))

private theorem uniform (x y n : Nat) (v : UInt8) :
    rowPixels x y (List.replicate n v) =
      if v.toNat = 0 then [] else
        (List.range' x n).map fun i => ((i,y),v.toNat / (255 : Rat)) := by
  induction n generalizing x with
  | zero => simp [rowPixels]
  | succ n ih =>
    rw [List.replicate_succ,List.range'_succ]
    unfold rowPixels at *
    by_cases h : v.toNat = 0 <;> simp [List.zipIdx_cons,h,ih]

private theorem scan_pixels (x y : Nat) (xs : List UInt8) :
    ((scan x y xs).flatMap fun p => p.rect.points.map (·,p.coverage)) = rowPixels x y xs := by
  cases xs with
  | nil => simp [scan,rowPixels]
  | cons v xs =>
    let n := (xs.takeWhile (· == v)).length + 1
    let tail := xs.dropWhile (· == v)
    have eq : List.replicate n v ++ tail = v::xs := by
      rw [List.replicate_succ,List.cons_append,split]
    rw [scan]
    rw [List.flatMap_append,scan_pixels]
    have decomp : rowPixels x y (v::xs) =
        rowPixels x y (List.replicate n v) ++ rowPixels (x+n) y tail := by
      conv => lhs; rw [← eq]
      simp only [rowPixels,List.zipIdx_append,List.filterMap_append,List.length_replicate]
    rw [decomp,uniform]
    by_cases h : v.toNat = 0 <;> simp [emit,h,Rect.points,List.range'_succ,n,tail]
termination_by xs.length
decreasing_by exact shorter _ _

private def Fits (r : Rect) (ps : List InkPatch) :=
  (∀ p ∈ ps, r.fits p.rect) ∧ ps.Pairwise (fun p q => precedes p q)

private theorem scan_fits (x y : Nat) (xs : List UInt8) :
    Fits ⟨x,y,xs.length,1⟩ (scan x y xs) := by
  cases xs with
  | nil => simp [Fits,scan]
  | cons v xs =>
    have len := congrArg List.length (split v xs)
    simp only [List.length_append,List.length_replicate] at len
    let n := (xs.takeWhile (· == v)).length + 1
    obtain ⟨inside,sep⟩ := scan_fits (x+n) y (xs.dropWhile (· == v))
    rw [scan]
    simp only [Fits,emit]
    split
    · simp only [List.nil_append]
      refine ⟨fun p m => ?_,sep⟩
      have := inside p m
      simp [Rect.fits,n] at this ⊢
      omega
    · simp only [List.singleton_append,List.forall_mem_cons,List.pairwise_cons]
      refine ⟨⟨?_,fun p m => ?_⟩,fun p m => ?_,sep⟩
      · simp [Rect.fits]; omega
      · have := inside p m
        simp [Rect.fits,n] at this ⊢
        omega
      · have := inside p m
        simp [Rect.fits,n,precedes] at this ⊢
        omega
termination_by xs.length
decreasing_by exact shorter _ _

private def rows (x y : Nat) (data : List (List UInt8)) :=
  (data.zipIdx y).flatMap fun (xs,j) => scan x j xs

private theorem rows_fits (x y w : Nat) (data : List (List UInt8))
    (width : ∀ xs ∈ data, xs.length = w) :
    Fits ⟨x,y,w,data.length⟩ (rows x y data) := by
  induction data generalizing y with
  | nil => simp [Fits,rows]
  | cons xs tail ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp width
    obtain ⟨top,a⟩ := scan_fits x y xs
    obtain ⟨bottom,b⟩ := ih (y+1) rest
    rw [show rows x y (xs::tail) = scan x y xs ++ rows x (y+1) tail by
      simp [rows,List.zipIdx_cons]]
    simp only [Fits,List.forall_mem_append,List.pairwise_append]
    refine ⟨⟨fun p m => ?_,fun p m => ?_⟩,a,b,fun p mp q mq => ?_⟩
    · have := top p m
      simp [Rect.fits] at this ⊢
      omega
    · have := bottom p m
      simp [Rect.fits] at this ⊢
      omega
    · have l := top p mp
      have r := bottom q mq
      simp [Rect.fits,precedes] at l r ⊢
      omega

/-- Decode top-to-bottom rows of 8-bit linear coverage. Reject mismatched
dimensions and images with no covered pixels. -/
def fromAlpha (field : LayerArea) (data : List (List UInt8)) : Option GlyphMask :=
  let r := field.area
  if data.length == r.height && data.all (fun xs => xs.length == r.width) then
    let ps := rows r.x r.y data
    if ps.isEmpty then none else some ⟨field,ps⟩
  else none

/-- Imported rows always admit the linear overlap check. -/
theorem fromAlpha_ordered {field : LayerArea} {data : List (List UInt8)} {m : GlyphMask}
    (ok : fromAlpha field data = some m) : ordered m.patches := by
  simp [fromAlpha,List.all_eq_true] at ok
  obtain ⟨⟨_,width⟩,_,rfl⟩ := ok
  exact (ordered_iff _).mpr (rows_fits field.area.x field.area.y field.area.width data width).2

theorem fromAlpha_spec {field : LayerArea} {data : List (List UInt8)} {m : GlyphMask}
    (ok : fromAlpha field data = some m) :
    m.field = field ∧ m.Valid ∧
      m.pixels = (data.zipIdx field.area.y).flatMap fun (xs,y) =>
        (xs.zipIdx field.area.x).filterMap fun (v,x) =>
          if v.toNat = 0 then none else some ((x,y),v.toNat / (255 : Rat)) := by
  simp [fromAlpha,List.all_eq_true] at ok
  obtain ⟨⟨height,width⟩,nonempty,rfl⟩ := ok
  have fits := rows_fits field.area.x field.area.y field.area.width data width
  rw [height] at fits
  refine ⟨rfl,⟨nonempty,fits.1,fits.2.imp (fun e => precedes_disjoint e)⟩,?_⟩
  simp only [pixels,rows,List.flatMap_assoc]
  congr 1
  funext pair
  obtain ⟨xs,y⟩ := pair
  exact scan_pixels _ _ _

private theorem rows_empty (x y : Nat) (data : List (List UInt8)) :
    rows x y data = [] ↔ ∀ xs ∈ data, ∀ v ∈ xs, v.toNat = 0 := by
  have row (xs : List UInt8) (j : Nat) :
      scan x j xs = [] ↔ ∀ v ∈ xs, v.toNat = 0 := by
    have fits := (scan_fits x j xs).1
    have pixels := scan_pixels x j xs
    have eq : (∀ v ∈ xs, v.toNat = 0) ↔ rowPixels x j xs = [] := by
      conv => lhs; rw [← List.zipIdx_map_fst x xs]
      simp [-List.zipIdx_map_fst,rowPixels,List.filterMap_eq_nil_iff]
    rw [eq,← pixels]
    constructor
    · intro empty; simp [empty]
    · intro empty
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      have pos := fits p hp
      have hit : (p.rect.x,p.rect.y) ∈ p.rect.points := by
        simp [Rect.mem_points,Rect.contains]
        simp [Rect.fits] at pos
        omega
      have none := List.flatMap_eq_nil_iff.mp empty p hp
      simp at none
      simp [none] at hit
  conv => rhs; rw [← List.zipIdx_map_fst y data]
  simp [-List.zipIdx_map_fst,rows,List.flatMap_eq_nil_iff,row]

theorem fromAlpha_isSome (field : LayerArea) (data : List (List UInt8)) :
    (fromAlpha field data).isSome ↔
      data.length = field.area.height ∧ (∀ xs ∈ data, xs.length = field.area.width) ∧
        ∃ xs ∈ data, ∃ v ∈ xs, v.toNat ≠ 0 := by
  simp [fromAlpha,List.all_eq_true,rows_empty]
  split <;> simp_all <;> grind

end Gamelib.Caption.GlyphMask
