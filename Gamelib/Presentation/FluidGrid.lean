import Gamelib.Core.Linear

/-! Advance an incompressible fluid on a periodic staggered grid of unit cells. -/

namespace Gamelib.FluidGrid

/-- Right and top face velocities in cells per time unit, with dye at the center.
Store cells row by row, with x increasing first and y increasing upward. -/
structure Cell where
  u : Rat := 0
  v : Rat := 0
  dye : Rat := 0
  deriving Inhabited, Repr, DecidableEq

private structure Grid where
  w : Nat
  h : Nat

namespace Grid
private def e (g : Grid) (i : Nat) := i/g.w*g.w + (i+1)%g.w
private def west (g : Grid) (i : Nat) := i/g.w*g.w + (i+g.w-1)%g.w
private def n (g : Grid) (i : Nat) := (i+g.w)%(g.w*g.h)
private def s (g : Grid) (i : Nat) := (i+g.w*g.h-g.w)%(g.w*g.h)

private def divAt (g : Grid) (a : Array Cell) (i : Nat) :=
  a[i]!.u - a[g.west i]!.u + a[i]!.v - a[g.s i]!.v

private def laplace (g : Grid) (f : Nat → Rat) (i : Nat) :=
  f (g.e i) + f (g.west i) + f (g.n i) + f (g.s i) - 4*f i
end Grid

/-- Require a nonempty rectangular grid and zero net outward flow at every cell. -/
def solenoidal (width height : Nat) (a : Array Cell) : Bool :=
  let g : Grid := ⟨width,height⟩
  !a.isEmpty && a.size == width*height && (Array.range a.size).all fun i => g.divAt a i == 0

/-- Solve the discrete pressure Poisson system with pressure zero at cell zero.
Return the corrected field only after checking every cell's divergence.
The dense solve targets small design fixtures. -/
def project? (width height : Nat) (a : Array Cell) : Option (Array Cell) := do
  guard (!a.isEmpty && a.size == width*height)
  if solenoidal width height a then return a
  let g : Grid := ⟨width,height⟩
  let indices := Array.range a.size
  let rows := indices.map fun i =>
    let row := indices.map fun j =>
      let unit := fun k => if k == j then (1 : Rat) else 0
      if i == 0 then unit i else g.laplace unit i
    row.push (if i == 0 then 0 else g.divAt a i)
  let pressure ← Linear.solve rows
  let p := fun (i : Nat) => pressure[i]![0]!
  let result := a.mapIdx fun i c =>
    {c with u := c.u - (p (g.e i) - p i), v := c.v - (p (g.n i) - p i)}
  guard (solenoidal width height result)
  return result

private def flux (speed left right : Rat) :=
  speed * (if speed ≥ 0 then left else right)

-- Each velocity component lives on a shifted control volume. Average the
-- adjacent face speeds to obtain transport velocities on that volume.
private def transport (g : Grid) (a : Array Cell) (dt viscosity : Rat)
    (shift : Nat → Nat) (read : Cell → Rat) (i : Nat) : Option Rat := do
  let f := fun (j : Nat) => read a[j]!
  let u := fun (j : Nat) => (a[j]!.u + a[shift j]!.u)/2
  let v := fun (j : Nat) => (a[j]!.v + a[shift j]!.v)/2
  let w := g.west i
  let s := g.s i
  let loss := max 0 (u i) + max 0 (v i) + max 0 (-u w) + max 0 (-v s) + 4*viscosity
  guard (dt*loss ≤ 1)
  let x := flux (u w) (f w) (f i) - flux (u i) (f i) (f (g.e i))
  let y := flux (v s) (f s) (f i) - flux (v i) (f i) (f (g.n i))
  return f i + dt*(x+y+viscosity*g.laplace f i)

/-- Sum cell-centered dye over the entire grid. -/
def total (a : Array Cell) := a.foldl (fun t c => t+c.dye) (0 : Rat)

/-- Require zero divergence, nonnegative dye and exact conservation of dye. -/
def valid (width height : Nat) (before after : Array Cell) : Bool :=
  solenoidal width height after && after.all (·.dye ≥ 0) && total before == total after

private def integrate (width height : Nat) (dt : Rat) (cells : Array Cell)
    (viscosity : Rat) : Option (Array Cell) := do
  guard (0 ≤ dt && 0 ≤ viscosity && cells.all (·.dye ≥ 0))
  let g : Grid := ⟨width,height⟩
  let a ← project? width height cells
  let ids := Array.range a.size
  let advected ← ids.mapM fun i => do
    let u ← transport g a dt viscosity g.e (·.u) i
    let v ← transport g a dt viscosity g.n (·.v) i
    return {a[i]! with u,v}
  let b ← project? width height advected
  ids.mapM fun i => do
    let dye ← transport g b dt 0 id (·.dye) i
    return {b[i]! with dye}

/-- Project the input, advect and diffuse velocity, project again, then
advect dye. Reject negative time, viscosity or dye, malformed grids, failed
pressure solves and steps that export more than one cell's contents.
At zero time the initial projection still applies. -/
def step? (width height : Nat) (dt : Rat) (cells : Array Cell)
    (viscosity : Rat := 0) : Option (Array Cell) :=
  (integrate width height dt cells viscosity).filter (valid width height cells)

theorem step?_spec {w h : Nat} {dt viscosity : Rat} {a b : Array Cell}
    (hit : step? w h dt a viscosity = some b) : valid w h a b := by
  unfold step? at hit
  cases eq : integrate w h dt a viscosity with
  | none => simp [eq] at hit
  | some result =>
    simp [eq,Option.filter] at hit
    exact hit.2 ▸ hit.1

end Gamelib.FluidGrid
