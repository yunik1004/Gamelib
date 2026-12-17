import Gamelib.Core.Minimum
import Gamelib.Interaction.Focus.Basic
import Gamelib.Interaction.Heading

/-! Project widget frames and build directional focus plans. -/

namespace Gamelib
open Analog

namespace Analog.Heading

/-- Project the doubled frame center along a heading. Screen y increases down. -/
def projection (d : Heading) (r : Rect) : Int :=
  let x : Int := ↑(2*r.x + r.width)
  let y : Int := ↑(2*r.y + r.height)
  match d with
  | .east => x
  | .west => -x
  | .north => -y
  | .south => y
  | .northEast => x-y
  | .northWest => -x-y
  | .southEast => x+y
  | .southWest => y-x

def clockwise90 : Heading → Heading
  | .east => .south
  | .south => .west
  | .west => .north
  | .north => .east
  | .northEast => .southEast
  | .southEast => .southWest
  | .southWest => .northWest
  | .northWest => .northEast

/-- Turn through 180 degrees. -/
def opposite (d : Heading) := d.clockwise90.clockwise90

theorem opposite_projection (d : Heading) (r : Rect) :
    d.opposite.projection r = -d.projection r := by
  cases d <;> simp [opposite,clockwise90,projection] <;> omega

end Analog.Heading

/-- Four times squared center distance, including half-pixel differences. -/
def Rect.focusDistance (src dst : Rect) :=
  (Heading.east.projection dst - Heading.east.projection src).natAbs ^ 2 +
  (Heading.south.projection dst - Heading.south.projection src).natAbs ^ 2

namespace Panel
variable {I S P A K : Type} (p : Panel I S P A) (scope : S → I → Bool) (s : S)

/-- Use the original content frames, before clipping to a scroll window. -/
def focusFrames :=
  ((p.shown s).filter fun w => w.enabled s && scope s w.id).map fun w => (w.id,w.frame)

theorem focusFrames_iff (id : I) (r : Rect) :
    (id,r) ∈ p.focusFrames scope s ↔ ∃ w ∈ p.widgets,
      w.id = id ∧ w.frame = r ∧ w.visible s ∧ w.enabled s ∧ scope s id := by
  simp [focusFrames,shown]
  grind

/-- Choose a destination from the scoped content frames for a source and heading. -/
abbrev DirectionalTarget (Id : Type) :=
  List (Id × Rect) → Rect → Heading → Option (Id × Rect)

variable (choose : DirectionalTarget I)

/-- Build movement edges for the current screen. Keys without a destination
produce no edge, so normal activation handling still applies. -/
def directionalMoves (bindings : List (K × Heading)) : Transitions I K :=
  let frames := p.focusFrames scope s
  frames.flatMap fun src => bindings.filterMap fun (key,d) =>
    (choose frames src.2 d).map fun dst => ⟨src.1,key,dst.1⟩

theorem mem_directionalMoves (bindings : List (K × Heading)) (e : Edge I K) :
    e ∈ p.directionalMoves scope s choose bindings ↔
      ∃ d src dst, (e.action,d) ∈ bindings ∧ (e.source,src) ∈ p.focusFrames scope s ∧
        choose (p.focusFrames scope s) src d = some (e.target,dst) := by
  cases e
  simp [directionalMoves,Option.map_eq_some_iff]
  grind

/-- Recompute geometric moves and the modal scope together on each screen. -/
def directionalPlan (bindings : List (K × Heading)) (activate : S → I → K → Option A)
    (restore : S → I → A → S → I := fun _ i _ _ => i) : FocusPlan I S K A where
  moves ctx := p.directionalMoves scope ctx choose bindings
  inScope := scope
  activate := activate
  restore := restore

private theorem sameOfKey {X Y : Type} {xs : List X} {key : X → Y}
    (nd : (xs.map key).Nodup) {x y : X} (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : key x = key y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have hi' : i < (xs.map key).length := by simpa
  have hj' : j < (xs.map key).length := by simpa
  have same : (xs.map key)[i] = (xs.map key)[j] := by simpa
  cases nd.getElem_inj.mp same
  rfl

variable [DecidableEq I] [DecidableEq K] {E : Type} (game : System S A E)
  (bindings : List (K × Heading)) (activate : S → I → K → Option A)
  (restore : S → I → A → S → I)

/-- A bound geometric target takes priority over activation, leaves the game
state unchanged and emits no signals. -/
theorem directionalPlan_step (ids : (p.widgets.map Widget.id).Nodup)
    (keys : (bindings.map Prod.fst).Nodup)
    {i j : I} {src dst : Rect} {k : K} {d : Heading}
    (live : (i,src) ∈ p.focusFrames scope s) (bound : (k,d) ∈ bindings)
    (hit : choose (p.focusFrames scope s) src d = some (j,dst))
    (dest : (j,dst) ∈ p.focusFrames scope s) :
    p.focusStep game (p.directionalPlan scope choose bindings activate restore) (s,i) k =
      .ok ⟨(s,j),[]⟩ := by
  have move : (p.directionalMoves scope s choose bindings).step i k = some j := by
    unfold Transitions.step
    cases h : (p.directionalMoves scope s choose bindings).find? (fun e => e.source == i && e.action == k) with
    | none =>
      have edge := (p.mem_directionalMoves scope s choose bindings ⟨i,k,j⟩).mpr ⟨d,src,dst,bound,live,hit⟩
      simpa using List.find?_eq_none.mp h _ edge
    | some e =>
      have chosen := List.find?_some h
      simp only [Bool.and_eq_true,beq_iff_eq] at chosen
      obtain ⟨rfl,rfl⟩ := chosen
      obtain ⟨dir,r,t,b,mem,found⟩ :=
        (p.mem_directionalMoves scope s choose bindings e).mp (List.mem_of_find?_eq_some h)
      have hd : dir = d := congrArg Prod.snd (sameOfKey keys b bound rfl)
      obtain ⟨u,hu,iu,ru,_⟩ := (p.focusFrames_iff scope s _ _).mp mem
      obtain ⟨v,hv,iv,rv,_⟩ := (p.focusFrames_iff scope s _ _).mp live
      have hr : r = src := ru.symm.trans
        ((congrArg Widget.frame (sameOfKey ids hu hv (iu.trans iv.symm))).trans rv)
      rw [hd,hr,hit] at found
      exact congrArg (fun x => some x.1) (Option.some.inj found.symm)
  have available (x : I) (r : Rect) (mem : (x,r) ∈ p.focusFrames scope s) :
      x ∈ p.focusScope (p.directionalPlan scope choose bindings activate restore) s := by
    obtain ⟨w,hw,id,_,vis,en,ok⟩ := (p.focusFrames_iff scope s x r).mp mem
    exact (p.mem_focusScope _ _ _).mpr
      ⟨List.mem_map.mpr ⟨w,by simp [shown,hw,vis,en],id⟩,ok⟩
  have a := available i src live
  have b := available j dst dest
  have step : ((p.directionalPlan scope choose bindings activate restore).moves s).step i k = some j := move
  simp [focusStep,a,b,step]

end Panel
end Gamelib
