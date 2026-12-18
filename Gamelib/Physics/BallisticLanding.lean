import Gamelib.Core.Radical

/-! Order descending crossings of linearly moving one-way surfaces without rounding. -/

namespace Gamelib.Motion

/-- The real time `base + √square`. Structural equality compares representations. -/
structure LandingTime where
  base : Rat
  square : Rat
  nonneg : 0 ≤ square := by decide
  deriving Repr, DecidableEq

namespace LandingTime

/-- Decide `x + v * time < 0` by checking signs before comparing squares. -/
def negative (t : LandingTime) (x v : Rat) : Bool :=
  let a := x + v*t.base
  if v < 0 then a < 0 || a*a < v*v*t.square
  else a < 0 && v*v*t.square < a*a

/-- Strict order even when two times use different square roots. -/
def before (t u : LandingTime) : Bool :=
  let d := t.base - u.base
  t.negative (-u.base) 1 ||
    (LandingTime.mk 0 t.square t.nonneg).negative (d*d + t.square - u.square) (2*d)

/-- A closed enclosure with width at most one over the positive precision. -/
def bounds? (t : LandingTime) (precision : Nat) : Option (Rat × Rat) :=
  (Radical.sqrtBounds? t.square precision).map fun b => (t.base+b.1,t.base+b.2)

end LandingTime

/-- A top moving during a closed interval. Positions refer to launch time. -/
structure MovingTop where
  x : Rat
  y : Rat
  halfWidth : Rat
  vx : Rat := 0
  vy : Rat := 0
  start : Rat := 0
  stop : Rat
  deriving Repr

/-- Foot center, launch velocity, downward acceleration and contact half-width. -/
structure Flight where
  x : Rat
  y : Rat
  vx : Rat
  vy : Rat
  gravity : Rat
  halfWidth : Rat
  deriving Repr

namespace Flight

/-- Require a positive time in the segment and descent in world and relative
coordinates. Reject tangencies, nonpositive widths or gravity and edge touches. -/
def crossing? (f : Flight) (p : MovingTop) : Option LandingTime := do
  guard (f.gravity > 0 && f.halfWidth > 0 && p.halfWidth > 0)
  let b := (f.vy-p.vy)/f.gravity
  let s := b*b + 2*(f.y-p.y)/f.gravity
  if h : 0 < s then
    let t : LandingTime := ⟨b,s,Rat.le_of_lt h⟩
    guard (t.negative 0 (-1) && !t.negative (-p.start) 1 && !t.negative p.stop (-1))
    guard (t.negative f.vy (-f.gravity))
    let w := f.halfWidth+p.halfWidth
    guard (t.negative (f.x-p.x-w) (f.vx-p.vx) && t.negative (p.x-f.x-w) (p.vx-f.vx))
    return t
  else none

/-- Choose the earliest landing, breaking ties in input order.
Split a reversing platform into linear segments before calling this function. -/
def first? {K : Type} (f : Flight) (tops : List (K × MovingTop)) : Option (K × LandingTime) :=
  tops.foldl (fun best (k,p) =>
    match f.crossing? p, best with
    | none, _ => best
    | some t, none => some (k,t)
    | some t, some (_,u) => if t.before u then some (k,t) else best) none

end Flight
end Gamelib.Motion
