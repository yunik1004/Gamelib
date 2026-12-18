/-! Transport smoke in a sealed 3D volume with fixed-point face velocities. -/

namespace Gamelib.FluidVolume

/-- One cell per tick in fixed-point velocity units. -/
def scale : Nat := 65536

/-- Index x first, then y, then z. Velocities cross the positive x, y and z
faces. Dye counts whole quanta. Solid voxels must start without dye. -/
structure Voxel where
  u : Int := 0
  v : Int := 0
  w : Int := 0
  dye : Nat := 0
  solid : Bool := false
  deriving Inhabited, Repr, DecidableEq

/-- Velocity and viscosity use the same fixed-point scale. Each relaxation
sweep visits all cells. Limit the final correction per face to keep a short
pressure solve from introducing a large artificial current. -/
structure Settings where
  width : Nat
  height : Nat
  depth : Nat
  viscosity : Nat := 0
  sweeps : Nat := 32
  correction : Nat := 128
  deriving Repr, DecidableEq

def total (a : Array Voxel) := a.foldl (fun t c => t+c.dye) 0

-- The missing neighbor sentinel is the voxel count. Store neighbor indices
-- in pairs, positive then negative, for each of the three axes.
private structure Grid where
  size : Nat
  near : Array Nat

private def grid? (s : Settings) (a : Array Voxel) : Option Grid := do
  let n := a.size
  guard (n > 0 && n == s.width*s.height*s.depth)
  let mut near := Array.emptyWithCapacity (6*n)
  for i in [:n] do
    guard (!a[i]!.solid || a[i]!.dye == 0)
    for (stride,len) in [(1,s.width),(s.width,s.height),(s.width*s.height,s.depth)] do
      let k := i/stride%len
      near := near.push (if !a[i]!.solid && k+1 < len && !a[i+stride]!.solid then i+stride else n)
      near := near.push (if !a[i]!.solid && k > 0 && !a[i-stride]!.solid then i-stride else n)
  return ⟨n,near⟩

namespace Grid
@[inline] private def atDir (g : Grid) (i d : Nat) := g.near[6*i+d]!

private def faces (a : Array Voxel) : Array Int := Id.run do
  let mut f := Array.emptyWithCapacity (3*a.size)
  for c in a do f := ((f.push c.u).push c.v).push c.w
  return f

private def pack (a : Array Voxel) (f : Array Int) :=
  a.mapIdx fun i c => {c with u := f[3*i]!,v := f[3*i+1]!,w := f[3*i+2]!}

@[inline] private def index (i j d : Nat) := 3*(if d%2 == 0 then i else j)+d/2
@[inline] private def sign (d : Nat) (x : Int) := if d%2 == 0 then x else -x

@[inline] private def flow (g : Grid) (f : Array Int) (i d : Nat) : Int :=
  let j := g.atDir i d
  if j == g.size then 0 else sign d f[index i j d]!

private def divAt (g : Grid) (f : Array Int) (i : Nat) : Int := Id.run do
  let mut d := 0
  for k in [:6] do d := d + g.flow f i k
  return d

private def clean (g : Grid) (f : Array Int) : Bool := Id.run do
  for i in [:g.size] do
    if g.divAt f i != 0 then return false
    for k in [:3] do
      if g.atDir i (2*k) == g.size && f[3*i+k]! != 0 then return false
  return true

-- Local pressure increments distribute divergence equally over open faces.
-- Nearest-integer rounding can leave small residuals.
private def relax (g : Grid) (input : Array Int) (passes : Nat) : Array Int := Id.run do
  let mut f := input
  for i in [:g.size] do
    for k in [:3] do
      if g.atDir i (2*k) == g.size then f := f.set! (3*i+k) 0
  for _ in [:passes] do
    let mut changed := false
    for i in [:g.size] do
      let div := g.divAt f i
      if div == 0 then continue
      let mut count := 0
      for d in [:6] do
        if g.atDir i d != g.size then count := count + 1
      let amt : Int := (div.natAbs + count/2)/count
      if amt == 0 then continue
      changed := true
      let p := if div > 0 then amt else -amt
      for d in [:6] do
        let j := g.atDir i d
        if j != g.size then
          let k := index i j d
          let v := f[k]! - sign d p
          f := f.set! k v
    if !changed then break
  return f

-- Route remaining divergence from leaves to roots, one tree per connected
-- fluid component. Every correction changes a shared face exactly once.
private def balance (g : Grid) (input : Array Int) (limit : Nat) : Option (Array Int) := do
  if g.clean input then return input
  let mut parent := Array.replicate g.size 7
  let mut order := Array.emptyWithCapacity g.size
  for root in [:g.size] do
    if parent[root]! != 7 then continue
    let start := order.size
    parent := parent.set! root 6
    order := order.push root
    for t in [start:g.size] do
      if t == order.size then break
      let i := order[t]!
      for d in [:6] do
        let j := g.atDir i d
        if j != g.size && parent[j]! == 7 then
          parent := parent.set! j (d ^^^ 1)
          order := order.push j
  let mut f := input
  for t in [:g.size] do
    let i := order[g.size-1-t]!
    let d := parent[i]!
    let div := g.divAt f i
    if d == 6 then
      guard (div == 0)
    else
      guard (div.natAbs ≤ limit)
      let k := index i (g.atDir i d) d
      let v := f[k]! - sign d div
      f := f.set! k v
  return f

private def project (g : Grid) (s : Settings) (f : Array Int) :=
  g.balance (g.relax f s.sweeps) s.correction

-- Upwind velocity flux on staggered control volumes. Use zero velocity
-- for a missing adjacent face in the viscous stencil.
private def advect (g : Grid) (f : Array Int) (nu : Nat) : Option (Array Int) := do
  let mut result := Array.replicate (3*g.size) (0 : Int)
  for i in [:g.size] do
    for k in [:3] do
      let j := g.atDir i (2*k)
      if j == g.size then continue
      let x := f[3*i+k]!
      let mut loss := 12*nu
      let mut change : Int := 0
      for d in [:6] do
        let m := g.atDir i d
        let y := if m == g.size then 0 else f[3*m+k]!
        let speed := g.flow f i d + g.flow f j d
        loss := loss + speed.toNat
        change := change + 2*(nu : Int)*(y-x) - speed*(if speed ≥ 0 then x else y)
      guard (loss ≤ 2*scale)
      result := result.set! (3*i+k) (x + change.tdiv (2*scale))
  return result

-- Round down each outgoing dye flux. Both neighbors read the same donor.
private def carry (g : Grid) (a : Array Voxel) (f : Array Int) : Option (Array Voxel) := do
  let mut out := pack a f
  for i in [:g.size] do
    let mut loss := 0
    let mut send := 0
    let mut receive := 0
    for d in [:6] do
      let v := g.flow f i d
      if v > 0 then
        loss := loss + v.toNat
        send := send + v.toNat*a[i]!.dye/scale
      if v < 0 then receive := receive + v.natAbs*a[g.atDir i d]!.dye/scale
    guard (loss ≤ scale)
    let c := out[i]!
    out := out.set! i {c with dye := c.dye-send+receive}
  return out

end Grid

/-- Test impermeable faces and zero divergence in every voxel. -/
def closed (s : Settings) (a : Array Voxel) : Bool :=
  (grid? s a).any fun g => g.clean (Grid.faces a)

/-- Clamp walls, relax pressure and cancel the residual on a spanning forest.
Fail if a correction exceeds the configured limit. -/
def project? (s : Settings) (a : Array Voxel) : Option (Array Voxel) := do
  let g ← grid? s a
  let f ← g.project s (Grid.faces a)
  guard (g.clean f)
  return Grid.pack a f

private def evolve (s : Settings) (a : Array Voxel) : Option (Array Voxel) := do
  let g ← grid? s a
  let start ← g.project s (Grid.faces a)
  let moved ← g.advect start s.viscosity
  let projected ← g.project s moved
  g.carry a projected

/-- Check the walls, zero divergence and total dye after one tick. -/
def valid (s : Settings) (a b : Array Voxel) :=
  closed s b && a.map (·.solid) == b.map (·.solid) && total a == total b

/-- Advance one tick. Reject malformed volumes, dye inside solids, excessive
pressure corrections and unstable transport steps. Work per sweep and storage
are linear in voxel count. Small dye fluxes below one quantum stay in place. -/
def step? (s : Settings) (a : Array Voxel) :=
  (evolve s a).filter (valid s a)

theorem step?_spec {s : Settings} {a b : Array Voxel} (hit : step? s a = some b) :
    valid s a b := by
  unfold step? at hit
  cases eq : evolve s a with
  | none => simp [eq] at hit
  | some result =>
    simp [eq,Option.filter] at hit
    exact hit.2 ▸ hit.1

end Gamelib.FluidVolume
