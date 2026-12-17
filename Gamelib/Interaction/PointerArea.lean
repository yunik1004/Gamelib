import Gamelib.Interaction.Binding
import Gamelib.Verification.Reachability.Issues
import Gamelib.Interaction.Pointer.Sampling

namespace Gamelib

inductive AreaIssue (I : Type) where
  | empty
  | invalidPanel
  | pixel (point : Point2) (reason : AccessIssue I)
  deriving Repr, DecidableEq

/-- The path ends on the failing screen, before testing the target. -/
inductive AreaReport (I S K : Type) where
  | found (path : List (Input Unit K Point2)) (state : S) (issue : AreaIssue I)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

namespace RegionPanel
variable {I S K A E : Type} [DecidableEq I] [DecidableEq A]
    (layout : RegionPanel I S K A) (s : S) (widget : I) (key : K) (expected : A) (area : Rect)

/-- Check a fixed rectangle, including any points outside the viewport. -/
def areaIssue : Option (AreaIssue I) :=
  if area.width == 0 || area.height == 0 then some .empty
  else if !layout.panel.valid then some .invalidPanel
  else
    (area.firstRegionIssue layout.inputRegions fun pt =>
      layout.panel.diagnose s ⟨widget,key,pt,expected⟩).map fun (pt,why) => .pixel pt why

/-- The target has positive dimensions and every pixel dispatches through the named widget. -/
def AreaWorks : Prop :=
  0 < area.width ∧ 0 < area.height ∧ layout.panel.valid ∧
    ∀ pt, area.contains pt →
      (layout.panel.top s pt).map Widget.id = some widget ∧
      layout.panel.binding.resolve s ⟨(),key,pt⟩ = some expected

theorem areaIssue_none_iff :
    layout.areaIssue s widget key expected area = none ↔
      layout.AreaWorks s widget key expected area := by
  unfold areaIssue AreaWorks
  split
  · rename_i h
    simp at h
    rcases h with h|h <;> simp [h]
  · rename_i h
    have pos : 0 < area.width ∧ 0 < area.height := by simp at h; omega
    cases valid : layout.panel.valid with
    | false => simp
    | true =>
      have spec := area.firstRegionIssue_none_iff layout.inputRegions _
        (layout.diagnose_stable s widget key expected)
      simpa [pos.1,pos.2,Panel.diagnose_iff] using spec

/-- Every pixel before the reported failure works, including unsampled points. -/
theorem areaIssue_first {pt : Point2} {reason : AccessIssue I}
    (hit : layout.areaIssue s widget key expected area = some (.pixel pt reason)) :
    area.contains pt ∧ layout.panel.diagnose s ⟨widget,key,pt,expected⟩ = some reason ∧
      ∀ q, area.contains q → Rect.beforePixel q pt →
        layout.panel.diagnose s ⟨widget,key,q,expected⟩ = none := by
  unfold areaIssue at hit
  split at hit
  · cases hit
  split at hit
  · cases hit
  obtain ⟨⟨p,why⟩,run,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  have spec := area.firstRegionIssue_spec layout.inputRegions _
    (layout.diagnose_stable s widget key expected)
  rw [run] at spec
  exact spec

theorem areaIssue_pixel {pt : Point2} {reason : AccessIssue I}
    (hit : layout.areaIssue s widget key expected area = some (.pixel pt reason)) :
    area.contains pt ∧ layout.panel.diagnose s ⟨widget,key,pt,expected⟩ = some reason := by
  have spec := layout.areaIssue_first s widget key expected area hit
  exact ⟨spec.1,spec.2.1⟩

variable [Hashable A] [DecidableEq S] [Hashable S] [DecidableEq K]
    (game : System S A E) (controls : List K) (limit : Nat)

/-- Return a shortest replay and the failing screen with its coordinate diagnosis. -/
def findAreaIssue : AreaReport I S K :=
  let controller := layout.panel.binding.controller game id
  let issue := fun state => layout.areaIssue state widget key expected area
  match controller.findStateIssue issue (layout.pointerInputs controls) limit with
  | .found path state why => .found path state why
  | .cutoff => .cutoff
  | .unreachable => .unreachable
  | .invalidCertificate => .invalidCertificate

omit [Hashable A] [DecidableEq S] [Hashable S] [DecidableEq K] in
def AreaFailsAfter (path : List (Input Unit K Point2)) : Prop :=
  (∀ i ∈ path, i.control ∈ controls ∧ layout.viewport.contains i.value) ∧
    ∃ out, (layout.panel.binding.controller game id).replay path = some out ∧
      ¬layout.AreaWorks out.state widget key expected area

theorem findAreaIssue_sound :
    let fails := layout.AreaFailsAfter widget key expected area game controls
    match layout.findAreaIssue widget key expected area game controls limit with
    | .found path state why =>
      RouteResult.Spec fails limit (.found path) ∧
      (∃ out, (layout.panel.binding.controller game id).replay path = some out ∧ out.state = state) ∧
      layout.areaIssue state widget key expected area = some why
    | .unreachable => ∀ path, ¬fails path
    | .cutoff => ∀ path, fails path → limit < path.length
    | .invalidCertificate => True := by
  let controller := layout.panel.binding.controller game id
  let goal := fun st => (layout.areaIssue st widget key expected area).isSome
  have result : RouteResult.Spec (layout.AreaFailsAfter widget key expected area game controls)
      limit (controller.findRoute (layout.pointerInputs controls) limit goal) := by
    apply RouteResult.Spec.transfer ((layout.pointerInputs_complete controls).route_sound game limit goal)
    intro path
    simp [goal,AreaFailsAfter,Option.isSome_iff_ne_none,areaIssue_none_iff,panel]
  let issue := fun st => layout.areaIssue st widget key expected area
  change RouteResult.Spec _ limit (controller.findRoute (layout.pointerInputs controls) limit
    (fun st => (issue st).isSome)) at result
  rw [← controller.findStateIssue_route] at result
  unfold findAreaIssue
  dsimp only
  cases h : controller.findStateIssue issue (layout.pointerInputs controls) limit <;>
    rw [h] at result
  · obtain ⟨atState,reason⟩ := controller.findStateIssue_found _ _ _ h
    rw [System.endpoint_eq,← System.replay] at atState
    exact ⟨result,Option.map_eq_some_iff.mp atState,reason⟩
  all_goals exact result

end RegionPanel

namespace RegionWidget

variable {I S K A : Type} (w : RegionWidget I S K A)

/-- Zero-based first matching region. The fallback uses the region count.
Only points in the widget frame participate in the coverage audit. -/
def branch (pt : Point2) := w.regions.findIdx fun r => r.1.contains pt

theorem handle_branch (k : K) (pt : Point2) :
    w.toWidget.handle k pt =
      match w.regions[w.branch pt]? with
      | some r => r.2 k
      | none => w.fallback k := by
  simp only [toWidget,branch,List.find?_eq_getElem?_findIdx]
  rfl

private def available (free : List Rect) (pt : Point2) : Prop :=
  ∃ r ∈ free, r.contains pt

private def remove (free : List Rect) (region : Rect) :=
  free.flatMap (·.subtract region)

private theorem available_remove (free : List Rect) (region : Rect) (pt : Point2) :
    available (remove free region) pt ↔ available free pt ∧ ¬region.contains pt := by
  simp only [available,remove,List.mem_flatMap]
  constructor
  · rintro ⟨piece,⟨r,m,cut⟩,inside⟩
    obtain ⟨hit,miss⟩ := (r.subtract_iff region pt).mp ⟨piece,cut,inside⟩
    exact ⟨⟨r,m,hit⟩,miss⟩
  · rintro ⟨⟨r,m,hit⟩,miss⟩
    obtain ⟨piece,cut,inside⟩ := (r.subtract_iff region pt).mpr ⟨hit,miss⟩
    exact ⟨piece,⟨r,m,cut⟩,inside⟩

private def pick (free : List Rect) (region : Rect) :=
  (free.find? (·.overlaps region)).map fun r => (r.intersection region).origin

private def Witness (point : Option Point2) (valid : Point2 → Prop) : Prop :=
  match point with
  | some pt => valid pt
  | none => ∀ pt, ¬ valid pt

private theorem pick_spec (free : List Rect) (region : Rect) :
    Witness (pick free region) (fun pt => available free pt ∧ region.contains pt) := by
  unfold pick
  cases hit : free.find? (·.overlaps region) with
  | none =>
    rintro pt ⟨⟨r,m,inside⟩,yes⟩
    exact List.find?_eq_none.mp hit r m (Rect.shared inside yes)
  | some r =>
    have overlap := List.find?_some hit
    obtain ⟨inside,covered⟩ := Rect.intersection_origin overlap
    exact ⟨⟨r,List.mem_of_find?_eq_some hit,inside⟩,covered⟩

private def scan (frame : Rect) (free : List Rect) : List Rect → List (Option Point2)
  | [] => [pick free frame]
  | r :: rs => pick free r :: scan frame (remove free r) rs

private theorem scan_spec (frame : Rect) (free rs : List Rect) (i : Nat)
    (inside : ∀ pt, available free pt → frame.contains pt) :
    Witness (scan frame free rs)[i]?.join
      (fun pt => available free pt ∧ rs.findIdx (·.contains pt) = i) := by
  induction rs generalizing free i with
  | nil =>
    cases i with
    | zero =>
      have h := pick_spec free frame
      simp only [scan,List.getElem?_cons_zero,Option.join_some,List.findIdx_nil]
      unfold Witness at *
      split at h <;> simp_all
    | succ i => simp [scan,Witness]
  | cons r rs ih =>
    cases i with
    | zero =>
      simpa [scan,List.findIdx_cons] using pick_spec free r
    | succ i =>
      have rest := ih (remove free r) i fun pt h => inside pt ((available_remove ..).mp h).1
      simp only [scan,List.getElem?_cons_succ,List.findIdx_cons]
      simp only [available_remove] at rest
      refine (congrArg (Witness _) ?_).mp rest
      funext pt
      split <;> simp_all [and_assoc]

/-- One witness per region in declaration order, followed by the fallback.
An empty entry means earlier regions or frame clipping exclude every pixel. -/
def branchPoints := scan w.frame [w.frame] (w.regions.map Prod.fst)

theorem branchPoints_length : w.branchPoints.length = w.regions.length + 1 := by
  have len (free rs : List Rect) : (scan w.frame free rs).length = rs.length + 1 := by
    induction rs generalizing free <;> simp_all [scan]
  simp [branchPoints,len]

theorem branchPoints_spec (i : Nat) :
    match w.branchPoints[i]?.join with
    | some pt => w.frame.contains pt ∧ w.branch pt = i
    | none => ∀ pt, w.frame.contains pt → w.branch pt ≠ i := by
  have h := scan_spec w.frame [w.frame] (w.regions.map Prod.fst) i (by simp [available])
  simp only [available,List.mem_singleton,exists_eq_left,List.findIdx_map,Function.comp_def] at h
  unfold branchPoints branch
  unfold Witness at h
  split at h <;> simp_all

private def trim {B : Type} (emit : Nat → Rect × (K → Option A) → B)
    (free : List Rect) (start : Nat) : List (Rect × (K → Option A)) → List B
  | [] => []
  | r :: rs =>
    if free.isEmpty then []
    else if (pick free r.1).isSome then
      emit start r :: trim emit (remove free r.1) (start+1) rs
    else trim emit free (start+1) rs

private theorem miss_of_dead {free : List Rect} {region : Rect} {pt : Point2}
    (inside : available free pt) (dead : ¬(pick free region).isSome) :
    region.contains pt = false := by
  have spec := pick_spec free region
  rw [show pick free region = none by simpa using dead] at spec
  exact Bool.eq_false_iff.mpr fun yes => spec pt ⟨inside,yes⟩

private theorem trim_find (free : List Rect) (start : Nat) (rs : List (Rect × (K → Option A)))
    (pt : Point2) (inside : available free pt) :
    (trim (fun _ r => r) free start rs).find? (fun r => r.1.contains pt) =
      rs.find? (fun r => r.1.contains pt) := by
  induction rs generalizing free start with
  | nil => rfl
  | cons r rs ih =>
    have nonempty : free.isEmpty = false := by cases free <;> simp_all [available]
    rw [trim,ite_eq_right (by simp [nonempty]),List.find?_cons]
    split
    · rw [List.find?_cons]
      split
      · rfl
      · rename_i miss
        exact ih _ _ ((available_remove ..).mpr ⟨inside,Bool.eq_false_iff.mp miss⟩)
    · rename_i dead
      rw [miss_of_dead inside dead]
      exact ih free _ inside

/-- Drop branches that no point in the frame can select. Use sourceBranches
on the original widget to recover the indices of surviving branches. -/
def prune := {w with regions := trim (fun _ r => r) [w.frame] 0 w.regions}

/-- Original index of each retained region, followed by the original fallback
index even when the fallback has no pixels. -/
def sourceBranches := trim (fun i _ => i) [w.frame] 0 w.regions ++ [w.regions.length]

private theorem trim_length (free : List Rect) (start : Nat) (rs : List (Rect × (K → Option A))) :
    (trim (fun i _ => i) free start rs).length =
      (trim (fun _ r => r) free start rs).length := by
  induction rs generalizing free start with
  | nil => rfl
  | cons r rs ih =>
    rw [trim,trim]
    split
    · rfl
    split <;> simp [ih]

theorem sourceBranches_length : w.sourceBranches.length = w.prune.regions.length + 1 := by
  simp [sourceBranches,prune,trim_length]

private theorem trim_index (free : List Rect) (start : Nat) (rs : List (Rect × (K → Option A)))
    (pt : Point2) (inside : available free pt) :
    (trim (fun i _ => i) free start rs ++ [start + rs.length])[
      (trim (fun _ r => r) free start rs).findIdx (fun r => r.1.contains pt)]? =
      some (start + rs.findIdx (fun r => r.1.contains pt)) := by
  induction rs generalizing free start with
  | nil => simp [trim]
  | cons r rs ih =>
    have nonempty : free.isEmpty = false := by cases free <;> simp_all [available]
    simp only [trim,nonempty,Bool.false_eq_true,↓reduceIte,List.findIdx_cons,List.length_cons]
    have endEq : start + (rs.length + 1) = start + 1 + rs.length := by omega
    rw [endEq]
    split
    · cases hit : r.1.contains pt with
      | true => simp [List.findIdx_cons,hit]
      | false =>
        have rest := ih _ (start+1) ((available_remove ..).mpr
          ⟨inside,Bool.eq_false_iff.mp hit⟩)
        simpa [List.findIdx_cons,hit,Nat.add_assoc,Nat.add_comm 1] using rest
    · rename_i dead
      rw [miss_of_dead inside dead]
      simpa [Nat.add_assoc,Nat.add_comm 1] using ih free (start+1) inside

theorem sourceBranches_branch (pt : Point2) (inside : w.frame.contains pt) :
    w.sourceBranches[w.prune.branch pt]? = some (w.branch pt) := by
  simpa [sourceBranches,prune,branch] using
    trim_index [w.frame] 0 w.regions pt ⟨w.frame,by simp,inside⟩

private theorem trim_live (free : List Rect) (start : Nat) (rs : List (Rect × (K → Option A)))
    (i : Nat) (mem : i ∈ trim (fun n _ => n) free start rs) :
    ∃ pt, available free pt ∧ start + rs.findIdx (fun r => r.1.contains pt) = i := by
  induction rs generalizing free start with
  | nil => contradiction
  | cons r rs ih =>
    rw [trim] at mem
    split at mem
    · contradiction
    split at mem
    · rename_i keep
      rcases List.mem_cons.mp mem with rfl | later
      · obtain ⟨pt,hit⟩ := Option.isSome_iff_exists.mp keep
        have spec := pick_spec free r.1
        rw [hit] at spec
        exact ⟨pt,spec.1,by simp [List.findIdx_cons,spec.2]⟩
      · obtain ⟨pt,inside,eq⟩ := ih _ _ later
        obtain ⟨ok,miss⟩ := (available_remove ..).mp inside
        exact ⟨pt,ok,by simpa [List.findIdx_cons,miss,Nat.add_assoc,Nat.add_comm 1] using eq⟩
    · rename_i dead
      obtain ⟨pt,inside,eq⟩ := ih _ _ mem
      exact ⟨pt,inside,by simpa [List.findIdx_cons,miss_of_dead inside dead,
        Nat.add_assoc,Nat.add_comm 1] using eq⟩

/-- Every retained region has a witness. The fallback is always recorded. -/
theorem mem_sourceBranches (i : Nat) :
    i ∈ w.sourceBranches ↔ i = w.regions.length ∨
      ∃ pt, w.frame.contains pt ∧ w.branch pt = i := by
  constructor
  · intro mem
    rcases List.mem_append.mp mem with live | last
    · obtain ⟨pt,inside,eq⟩ := trim_live _ _ _ _ live
      exact .inr ⟨pt,by simpa [available] using inside,by simpa [branch] using eq⟩
    · exact .inl (List.mem_singleton.mp last)
  · rintro (rfl | ⟨pt,hit,rfl⟩)
    · simp [sourceBranches]
    · exact List.mem_of_getElem? (w.sourceBranches_branch pt hit)

private theorem trim_twice (free : List Rect) (i j : Nat) (rs : List (Rect × (K → Option A))) :
    trim (fun _ r => r) free i (trim (fun _ r => r) free j rs) =
      trim (fun _ r => r) free j rs := by
  induction rs generalizing free i j with
  | nil => rfl
  | cons r rs ih =>
    rw [trim]
    split
    · rfl
    · rename_i nonempty
      split
      · rename_i keep
        rw [trim,ite_eq_right nonempty,ite_eq_left keep,ih]
      · exact ih _ _ _

@[simp] theorem prune_prune : w.prune.prune = w.prune := by
  simp only [prune,trim_twice]

theorem prune_handle (k : K) (pt : Point2) (inside : w.frame.contains pt) :
    w.prune.toWidget.handle k pt = w.toWidget.handle k pt := by
  have free : available [w.frame] pt := ⟨w.frame,by simp,inside⟩
  simp only [toWidget,prune,trim_find _ _ _ _ free]

end RegionWidget

namespace RegionPanel
variable {I S K A : Type} (layout : RegionPanel I S K A)

/-- Simplify ordered handler regions before constructing pointer inputs. -/
def prune := {layout with widgets := layout.widgets.map RegionWidget.prune}

@[simp] theorem prune_prune : layout.prune.prune = layout.prune := by
  simp [prune,List.map_map,Function.comp_def]

theorem prune_binding : layout.prune.panel.binding = layout.panel.binding := by
  suffices layout.prune.panel.binding.resolve = layout.panel.binding.resolve from
    congrArg Binding.mk this
  funext s input
  simp only [Panel.binding,Panel.top,panel,prune,List.map_map,List.findRev?_eq_find?_reverse,
    ← List.map_reverse,List.find?_map,Function.comp_def]
  split
  · let test := fun w : RegionWidget I S K A => w.visible s && w.frame.contains input.value
    let send := fun (w : Widget I S K A) => do
      guard (w.enabled s)
      w.handle input.control input.value
    change ((layout.widgets.reverse.find? test).map (fun w => w.prune.toWidget)).bind send =
      ((layout.widgets.reverse.find? test).map RegionWidget.toWidget).bind send
    cases h : layout.widgets.reverse.find? test with
    | none => rfl
    | some w =>
      have hit := List.find?_some h
      have inside := (Bool.and_eq_true_iff.mp hit).2
      change send w.prune.toWidget = send w.toWidget
      unfold send
      rw [RegionWidget.prune_handle _ _ _ inside]
      rfl
  · rfl

end RegionPanel
end Gamelib
