import Gamelib.Presentation.Placement.Paths

/-! Compare mounted points and report the first failed sample. -/

namespace Gamelib

/-- Two points in separate model spaces. Both paths start at the same root.
The maximum gap uses the length unit of the joint positions. -/
structure MountContact (S : Type) where
  left : List S
  leftPoint : Vector3
  right : List S
  rightPoint : Vector3
  maxGap : Rat
  deriving DecidableEq, Repr

inductive ContactIssue (I S : Type) where
  | negativeLimit (limit : Rat)
  | left (issue : PlacementIssue I S)
  | right (issue : PlacementIssue I S)
  | separated (gapSq : Rat)
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D T : Type} [DecidableEq I] [DecidableEq S]
  (a : Assembly I S D) (root : I) (c : MountContact S)

private def compareContact (c : MountContact S)
    (l r : Except (PlacementIssue I S) (Asset I D × Rigid3)) :
    Option (ContactIssue I S) :=
  if c.maxGap < 0 then some (.negativeLimit c.maxGap) else
  match l, r with
  | .error e, _ => some (.left e)
  | _, .error e => some (.right e)
  | .ok (_,p), .ok (_,q) =>
    let gapSq := (p.point c.leftPoint - q.point c.rightPoint).normSq
    if gapSq ≤ c.maxGap * c.maxGap then none else some (.separated gapSq)

/-- A nonnegative limit, two resolved placements and an inclusive distance bound. -/
def MeetsContact (frames : I → S → I → Option Joint3) (world : Rigid3) : Prop :=
  0 ≤ c.maxGap ∧ ∃ x p y q,
    a.placeAt frames root world c.left = .ok (x,p) ∧
    a.placeAt frames root world c.right = .ok (y,q) ∧
    (p.point c.leftPoint - q.point c.rightPoint).normSq ≤ c.maxGap * c.maxGap

theorem MeetsContact.rebase {a : Assembly I S D} {root : I} {c : MountContact S}
    {frames : I → S → I → Option Joint3} {world : Rigid3}
    (ok : a.MeetsContact root c frames world) (target : Rigid3) :
    a.MeetsContact root c frames target := by
  obtain ⟨nonneg,x,p,y,q,l,r,bound⟩ := ok
  obtain ⟨p',left,hp⟩ := a.placeAt_rebase root l target
  obtain ⟨q',right,hq⟩ := a.placeAt_rebase root r target
  exact ⟨nonneg,x,p',y,q',left,right,by rw [hp,hq,Rigid3.distance]; exact bound⟩

/-- Check one pair in root space. A separation reports squared distance. -/
def contactIssue (frames : I → S → I → Option Joint3) :=
  compareContact c (a.placeAt frames root {} c.left) (a.placeAt frames root {} c.right)

theorem contactIssue_iff (frames : I → S → I → Option Joint3) (world : Rigid3) :
    a.contactIssue root c frames = none ↔ a.MeetsContact root c frames world := by
  have same : a.MeetsContact root c frames world ↔ a.MeetsContact root c frames {} :=
    ⟨fun h => h.rebase {},fun h => h.rebase world⟩
  rw [same]
  unfold MeetsContact contactIssue compareContact
  cases a.placeAt frames root {} c.left <;>
    cases a.placeAt frames root {} c.right <;> simp <;> grind

section Samples
variable [Hashable S]

/-- Prepare both paths once and scan the samples in list order. A negative
limit takes priority over a left error, then a right error, then separation.
An empty list has no failing sample. -/
def firstContactIssue (frames : T → I → S → I → Option Joint3) (samples : List T) :
    Option (T × ContactIssue I S) :=
  let plan := a.preparePlacements root [c.left,c.right]
  samples.findSome? fun t =>
    match plan.run (frames t) {} with
    | [l,r] => (compareContact c l r).map (t,·)
    | _ => none

theorem firstContactIssue_eq (frames : T → I → S → I → Option Joint3) (samples : List T) :
    a.firstContactIssue root c frames samples =
      samples.findSome? fun t => (a.contactIssue root c (frames t)).map (t,·) := by
  simp [firstContactIssue,preparePlacements_run,contactIssue]

theorem firstContactIssue_iff (frames : T → I → S → I → Option Joint3) (samples : List T) :
    a.firstContactIssue root c frames samples = none ↔
      ∀ t ∈ samples, ∀ world, a.MeetsContact root c (frames t) world := by
  simp only [firstContactIssue_eq,List.findSome?_eq_none_iff,Option.map_eq_none_iff,
    ← contactIssue_iff]
  exact ⟨fun h t ht _ => h t ht,fun h t ht => h t ht {}⟩

theorem firstContactIssue_first {frames : T → I → S → I → Option Joint3} {samples : List T}
    {t : T} {issue : ContactIssue I S}
    (hit : a.firstContactIssue root c frames samples = some (t,issue)) :
    ∃ before after, samples = before ++ t :: after ∧
      a.contactIssue root c (frames t) = some issue ∧
      ∀ u ∈ before, ∀ world, a.MeetsContact root c (frames u) world := by
  rw [firstContactIssue_eq] at hit
  obtain ⟨before,u,after,order,bad,passed⟩ := List.findSome?_eq_some_iff.mp hit
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at bad
  obtain ⟨_,err,rfl,rfl⟩ := bad
  refine ⟨before,after,order,err,fun v hv world => ?_⟩
  exact (a.contactIssue_iff root c _ world).mp (Option.map_eq_none_iff.mp (passed v hv))

end Samples

/-- Relative position of the two points in root space. This measurement
uses the paths and local points independently of the contact limit. -/
def mountOffset (frames : I → S → I → Option Joint3) : Except (ContactIssue I S) Vector3 :=
  match a.placeAt frames root {} c.left, a.placeAt frames root {} c.right with
  | .error e, _ => .error (.left e)
  | _, .error e => .error (.right e)
  | .ok (_,p), .ok (_,q) => .ok (p.point c.leftPoint - q.point c.rightPoint)

theorem mountOffset_ok {frames : I → S → I → Option Joint3} {d : Vector3}
    (ok : a.mountOffset root c frames = .ok d) :
    ∃ x p y q, a.placeAt frames root {} c.left = .ok (x,p) ∧
      a.placeAt frames root {} c.right = .ok (y,q) ∧
      d = p.point c.leftPoint - q.point c.rightPoint := by
  unfold mountOffset at ok
  split at ok <;> grind

/-- A contact requires a resolved offset and a nonnegative limit. The distance
comparison includes the boundary and works at every root pose. -/
theorem meetsContact_iff_offset (frames : I → S → I → Option Joint3) (world : Rigid3) :
    a.MeetsContact root c frames world ↔ 0 ≤ c.maxGap ∧
      ∃ d, a.mountOffset root c frames = .ok d ∧ d.normSq ≤ c.maxGap*c.maxGap := by
  rw [← contactIssue_iff]
  unfold contactIssue compareContact mountOffset
  cases a.placeAt frames root {} c.left <;>
    cases a.placeAt frames root {} c.right <;> simp <;> grind

theorem mountOffset_contact {frames : I → S → I → Option Joint3} {d : Vector3}
    (ok : a.mountOffset root c frames = .ok d) (world : Rigid3) :
    a.MeetsContact root c frames world ↔ 0 ≤ c.maxGap ∧ d.normSq ≤ c.maxGap*c.maxGap := by
  rw [meetsContact_iff_offset]
  simp [ok]

end Assembly
end Gamelib
