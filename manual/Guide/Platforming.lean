import VersoManual
import Gamelib.Physics.Flight
import Gamelib.Physics.Impact
import Gamelib.Physics.JointImpact
import Gamelib.Physics.Jump
import Gamelib.Physics.Landing
import Gamelib.Physics.MovingPlatform
import Gamelib.Physics.Ride
import Gamelib.Physics.RideCollision
import Gamelib.Physics.TickMotion

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Platform jumps and moving surfaces" =>
%%%
tag := "platforming"
%%%

Use the same distance unit for both axes and the same tick duration for the jumper, obstacles and platforms.

# Check a platform jump
%%%
tag := "platforming-check-a-platform-jump"
%%%

Use integer offsets from the feet at takeoff. Each tick moves the character by the current velocity, then subtracts gravity from the vertical velocity. Positive height points up.

Import `Gamelib.Physics.Jump`.

```lean
namespace PlatformingExamples.CheckAPlatformJump
open Gamelib Gamelib.Motion

def jump : Jump := { launch := 6, gravity := 2 }
def ledge : Interval Int := ⟨14, 22, by decide⟩

#guard jump.apex 7 == 3
#guard jump.clears 3 16 7
#guard !jump.clears 3 15 7
#guard jump.crossing? 0 7 == some 7
#guard ((jump.speeds? 0 ledge 7).map fun i => (i.first, i.last)) == some (2, 3)
end PlatformingExamples.CheckAPlatformJump
```

The feet reach height 12 at ticks 3 and 4. A character of height 3 touches a ceiling at 15, so strict clearance fails. At tick 7 the feet return to height 0. Speeds 2 and 3 place the feet at offsets 14 and 21. Speed 4 overshoots.

`Jump.crossing_iff` requires a step from strictly above the platform to its height or below by the inclusive deadline. A platform level with the apex therefore gives no landing. `Jump.speeds_iff` tests the foot point at the end of that step against both inclusive edges. Use negative offsets for platforms to the left. The model assumes a single one-way platform and constant horizontal speed. It ignores intervening obstacles and contact between ticks. For a flat ceiling, pass the landing tick to `clears` to check the flight through touchdown.

# Change direction in the air
%%%
tag := "platforming-change-direction-in-the-air"
%%%

Pass a horizontal offset function to `Jump.landings`. With `steer (-2) [(3, 4)]`, the character moves right by 4 units per tick for three ticks, then left by 2 per tick. Each pair gives a duration and a signed speed. A zero duration consumes no ticks.

Import `Gamelib.Physics.Landing`.

```lean
namespace PlatformingExamples.ChangeDirectionInTheAir
open Gamelib.Motion Gamelib.Motion.Jump

def leap : Jump := ⟨6, 2⟩
def floorTile : Platform String := ⟨"floor", 0, ⟨0, 14, by decide⟩⟩
def shelf : Platform String := ⟨"shelf", 8, ⟨5, 6, by decide⟩⟩
def turn := steer (-2) [(3, 4)]

#guard leap.contact? turn 7 floorTile == some 7
private def checkResult1 : Bool :=
  ((leap.landings turn 7 [floorTile, shelf]).map
    fun (p, t) => (p.id, t)) == [("shelf", 6)]
#guard checkResult1
end PlatformingExamples.ChangeDirectionInTheAir
```

At tick 6 the feet move from height 10 to 6 and finish at horizontal offset 6. The shelf catches the character at height 8 before the floor can do so. Use the returned platform height for the resting position. The free-flight height can fall below the surface.

`contact?` checks one platform in isolation. `landings` checks the horizontal offset at each platform’s downward crossing tick. It keeps the highest eligible surface, including all ties in input order. An empty list means no landing through the deadline. The search takes logarithmically many height checks per platform. It ignores walls, solid undersides and horizontal contact between ticks.

# Catch a ledge between ticks
%%%
tag := "platforming-catch-a-ledge-between-ticks"
%%%

Use `sweptContact?` when the feet move far enough to pass a ledge in one step. Here the character moves 4 units left and 3 units down in the first tick. At height −1 the feet lie inside the span `[−2, −1]`. At the end of the tick they lie outside it.

Import `Gamelib.Physics.Landing`.

```lean
namespace PlatformingExamples.CatchALedgeBetweenTicks
open Gamelib.Motion Gamelib.Motion.Jump

def drop : Jump := ⟨-3, 0⟩
def ledge : Platform String := ⟨"ledge", -1, ⟨-2, -1, by decide⟩⟩
def drift := steer (-4) []

#guard drop.contact? drift 1 ledge == none
#guard drop.sweptContact? drift 1 ledge == some 1
#guard drop.crossingTime ledge.height 1 == 1/3
#guard drop.crossingX drift ledge.height 1 == -4/3
end PlatformingExamples.CatchALedgeBetweenTicks
```

For multiple ledges, `sweptLandings` returns the platforms at the earliest contact and the tick ending that step. Pass each returned height and tick to `crossingTime` and `crossingX` for the exact rational time and offset. Both functions assume a valid downward crossing. `sweptLanding_earliest` compares contact times even when two surfaces fall within one step.

The feet follow a straight line between consecutive tick positions. Gravity changes velocity at tick boundaries. The span includes both edges. Walls and platform undersides do not stop the character.

# Check the approach to a ledge
%%%
tag := "platforming-check-the-approach-to-a-ledge"
%%%

Use a `Flight` to give the jumper a box. Its bottom center follows the foot point. Supply stationary solid boxes separately from one-way platforms. A solid platform needs both a top span for landing and a box for its sides and underside. All box dimensions below are half extents.

Import `Gamelib.Physics.Flight`.

```lean
namespace PlatformingExamples.CheckTheApproachToALedge
open Gamelib.Motion Gamelib.Motion.Jump

def flight : Flight := ⟨⟨6, 2⟩, steer 4 [], ⟨1, 1⟩⟩
def ledge : Platform String := ⟨"ledge", 8, ⟨21, 23, by decide⟩⟩
def support : Body := ⟨⟨1, 1⟩, (22, 7)⟩
def wall : Body := ⟨⟨1, 20⟩, (4, 0)⟩

#guard flight.blockers [("wall", wall)] 6 == [("wall", 1/2)]
#guard flight.blockers [("support", support)] 6 == [("support", 11/2)]
#guard (flight.safeLandings [("support", support)] 6 [ledge]).length == 1
#guard (flight.safeLandings [("wall", wall), ("support", support)] 6 [ledge]).isEmpty
end PlatformingExamples.CheckTheApproachToALedge
```

The feet reach the ledge at tick 5½. Continuing the same trajectory would take the box inside the support. `safeLandings` checks only for positive-area overlap before touchdown, so the support allows landing. The wall blocks the approach half a tick after takeoff. A brief touch without penetration leaves the path clear.

`blockers` reports absolute entry times along the uninterrupted flight. It returns all solids tied for first in input order. The scan checks each solid per tick through the first blocked step or the deadline. `mem_safeLandings` characterizes a clear approach for each first landing. After an obstruction the check stops without simulating a slide or bounce.

# Move obstacles during a jump
%%%
tag := "platforming-move-obstacles-during-a-jump"
%%%

Use `Trajectory.linear` for constant velocity and `Trajectory.stationary` for fixed scenery. For a path that changes direction, supply a box and a function from tick to center position. The box keeps its dimensions and moves in a straight line between consecutive centers.

Import `Gamelib.Physics.Flight`.

```lean
namespace PlatformingExamples.MoveObstaclesDuringAJump
open Gamelib.Motion Gamelib.Motion.Jump

def jump : Flight := ⟨⟨6, 2⟩, steer 4 [], ⟨1, 1⟩⟩
def shelf : Platform Nat := ⟨1, 8, ⟨21, 23, by decide⟩⟩
def gate : Body := ⟨⟨1, 20⟩, (10, 0)⟩
def incoming := Trajectory.linear gate (-6, 0)
def retreating : Trajectory := ⟨gate.box, fun n => (10 + 4 * (n : Int), 0)⟩

#guard jump.path.blockers [(0, incoming)] 1 == [(0, 4/5)]
#guard (jump.safeLandingsWith [(0, incoming)] 7 [shelf]).isEmpty
#guard (jump.safeLandingsWith [(0, retreating)] 7 [shelf]).length == 1
end PlatformingExamples.MoveObstaclesDuringAJump
```

The initial gap is 8 units. The jumper and incoming gate close it at 10 units per tick. The retreating gate keeps the gap constant. `safeLandingsWith` checks moving obstructions on the way to a fixed one-way platform. Use `Flight.stationary` to convert an existing list of solid boxes.

For any two paths, `Trajectory.blockers` uses both displacements during each step. It reports entry times for the first positive-area overlaps and keeps simultaneous hits in input order. `blockers_shift` proves that adding the same time-dependent offset to all centers preserves the entire result.

# Land on a moving platform
%%%
tag := "platforming-land-on-a-moving-platform"
%%%

Give each platform a base height, a closed horizontal span and a translation at each tick. The feet must start a step strictly above the surface and finish level with it or below it. This rule lets a rising lift catch a jumper who is still ascending.

Import `Gamelib.Physics.MovingPlatform`.

```lean
namespace PlatformingExamples.LandOnAMovingPlatform
open Gamelib.Motion Gamelib.Motion.Jump

def rider : Flight := ⟨⟨2, 0⟩, steer 4 [], ⟨1, 1⟩⟩
def lift : MovingPlatform Nat :=
  ⟨⟨0, -1, ⟨1, 3, by decide⟩⟩, fun n => (n, 5 * (n : Int))⟩
def support := Trajectory.linear ⟨⟨1, 1⟩, (2, -2)⟩ (1, 5)
def wall := Trajectory.stationary ⟨⟨1, 10⟩, (3, 0)⟩

#guard lift.contact? rider 0 == some (1/3)
private def checkResult1 : Bool :=
  ((rider.movingLandings [lift] 1).map fun (p, t) => (p.id, t)) == [(0, 1/3)]
#guard checkResult1
#guard (rider.safeMovingLandings [lift] [(0, support)] 1).length == 1
#guard (rider.safeMovingLandings [lift] [(0, support), (1, wall)] 1).isEmpty
end PlatformingExamples.LandOnAMovingPlatform
```

The lift closes a vertical gap of 1 at 3 units per tick. At time ⅓ the feet meet its left edge. The wall would block the approach at time ¼. The support begins to overlap only after touchdown.

`contact? rider n` checks the step from tick n to n + 1 and returns an absolute rational time. `movingLandings` scans steps until the first hit or the deadline. It checks the horizontal position at the crossing instant and returns all ties in input order. A missed crossing leaves the same platform eligible on later steps. `safeMovingLandings` removes hits blocked by an earlier solid overlap. Both paths interpolate linearly within a tick. The check ends at touchdown.

Mix fixed surfaces into the list with `MovingPlatform.fixed`. For an entirely fixed scene, `Jump.sweptLandings` uses a logarithmic search per surface.

# Ride and walk after touchdown
%%%
tag := "platforming-ride-and-walk-after-touchdown"
%%%

Use `Flight.rides` to retain the exact contact point on each platform. A lift changes direction at tick 1 in this example. The rider lands at time ⅓ and stays at horizontal coordinate 5/3 in the lift’s frame.

Import `Gamelib.Physics.Ride`.

```lean
namespace PlatformingExamples.RideAndWalkAfterTouchdown
open Gamelib.Motion Gamelib.Motion.Jump

def jumper : Flight := ⟨⟨2, 0⟩, steer 6 [], ⟨1, 1⟩⟩
def lift : MovingPlatform Nat :=
  ⟨⟨0, -1, ⟨1, 3, by decide⟩⟩, fun n => (steer (-1) [(1, 1)] n, steer (-2) [(1, 5)] n)⟩
def solids : List (Nat × Trajectory) := []
def ride := (jumper.rides [lift] solids 2).head?

#guard ride.map (·.anchor) == some (5/3)
#guard (ride.bind fun r => r.position? (1/3)) == some (2, 2/3)
#guard (ride.bind fun r => r.position? (3/2)) == some (13/6, 3)
#guard (ride.bind fun r => r.edgeTime? 2) == some 1
#guard (ride.bind fun r => r.position? 1 2) == some (4, 4)
#guard (ride.bind fun r => r.position? (3/2) 2) == none
end PlatformingExamples.RideAndWalkAfterTouchdown
```

`position?` takes absolute time and an optional constant walking speed relative to the platform. Positive speed moves right. At speed 2 the rider reaches the right edge at tick 1. The edge still supports the rider. Queries before contact or beyond either edge return `none`. At speed zero, `edgeTime?` returns `none` because the platform carries the rider indefinitely.

`Flight.rides_landings` preserves the safe landing list, including ties. The example selects its first entry. `MovingPlatform.board_position` proves that the foot position at touchdown matches the flight path. The deadline limits the search for touchdown. Use the collision check below to test the ride after boarding.

# Check collisions after boarding
%%%
tag := "platforming-check-collisions-after-boarding"
%%%

Pass the rider’s box, walking speed, absolute deadline and solid trajectories to `Ride.blockers`. The check starts at touchdown and ends at the earlier of the deadline and the platform edge. Use the same box as the incoming flight to keep the rider’s dimensions unchanged.

Import `Gamelib.Physics.RideCollision`.

```lean
namespace PlatformingExamples.CheckCollisionsAfterBoarding
open Gamelib.Motion Gamelib.Motion.Jump

def flight : Flight := ⟨⟨2, 0⟩, steer 6 [], ⟨1, 1⟩⟩
def lift : MovingPlatform Nat :=
  ⟨⟨0, -1, ⟨1, 3, by decide⟩⟩, fun n => (n, 5 * (n : Int))⟩
def scene := [(0, Trajectory.stationary ⟨⟨20, 1⟩, (0, 5)⟩)]
def ride := (flight.rides [lift] scene 1).head?

#guard (ride.map fun r => r.blockers flight.box 0 1 scene) == some [(0, 3/5)]
#guard (ride.map fun r => r.blockers flight.box 0 (3/5) scene) == some []
end PlatformingExamples.CheckCollisionsAfterBoarding
```

The rider boards at time ⅓. The ceiling starts at height 4. The rider’s head reaches that height at time ⅗. Ending the check at ⅗ allows the touch because the boxes have yet to overlap. Continuing through tick 1 returns the ceiling and the entry time. The result keeps all obstacles tied for first. Use `Ride.sweep` for the entry and exit times against one obstacle in a particular step.

`Ride.overlap_before` relates the reported time to positive-area overlap along the supported path. The check reports an obstruction without changing the rider’s position or simulating a response.

# Slide or bounce after impact
%%%
tag := "platforming-slide-or-bounce-after-impact"
%%%

Use `Body.impact?` for one tick of motion. The obstacle keeps its velocity. A frictionless collision preserves the rider’s tangential velocity and reverses a fraction of the inward velocity relative to the obstacle. At a corner, both components can reverse.

Import `Gamelib.Physics.Impact`.

```lean
namespace PlatformingExamples.SlideOrBounceAfterImpact
open Gamelib.Motion

def actor : Body := ⟨⟨1, 1⟩, (0, 0)⟩
def wall : Body := ⟨⟨1, 10⟩, (5, 0)⟩
def hit := actor.impact? (6, 3) wall (1, 2)
def half : Restitution := ⟨1/2, by grind⟩

#guard hit.map Impact.time == some (3/5)
#guard (hit.bind fun h => h.outgoing? .slide) == some (1, 3)
#guard (hit.bind fun h => h.outgoing? half) == some (-3/2, 3)
#guard (hit.bind fun h => h.outgoing? .elastic) == some (-4, 3)
end PlatformingExamples.SlideOrBounceAfterImpact
```

The gap closes at 5 units per tick. Sliding sets the actor’s horizontal speed to the wall’s speed of 1. With half restitution the actor rebounds at 5/2 relative to the wall, giving a world speed of −3/2. Use `Restitution.of?` to check a runtime coefficient against the inclusive range `[0, 1]`.

`Trajectory.impact?` takes a step index and reports time relative to that tick. For a jump, use the trajectory from `Flight.path`. `Ride.impact?` uses the same arguments as `Ride.sweep` and returns an absolute time. Its outgoing velocity assumes the rider leaves the platform.

A touch without subsequent overlap inside the step gives no impact. When the boxes already overlap at the start of the checked interval, `Impact.penetrating` is true and `outgoing?` returns `none`. Resolve the overlap first. `Impact.no_reentry` applies to one obstacle while both velocities stay constant. Simultaneous contacts with separate obstacles require a joint response.

# Resolve simultaneous contacts
%%%
tag := "platforming-resolve-simultaneous-contacts"
%%%

Use `Body.respond` for the first impact in one tick. Each scene entry pairs a solid box with its velocity. At the first entry time the solver includes all touching boxes, even a resting wall that another obstacle could push the actor into.

Import `Gamelib.Physics.JointImpact`.

```lean
namespace PlatformingExamples.ResolveSimultaneousContacts
open Gamelib.Motion

def actor : Body := ⟨⟨1, 1⟩, (0, 0)⟩
def wall (x speed : Int) : Body × Point := (⟨⟨1, 10⟩, (x, 0)⟩, (speed, 0))
def floorTile : Body × Point := (⟨⟨10, 1⟩, (0, -4)⟩, (0, 0))
def half : Restitution := ⟨1/2, by grind⟩

#guard actor.respond (6, -4) [wall 5 0, floorTile] half == .resolved (1/2) (-3, 2)
#guard actor.respond (0, 0) [wall (-4) 4, wall 4 (-4)] .slide == .conflict (1/2)
#guard actor.respond (0, 0) [wall 1 0] .slide == .penetrating 0
#guard actor.respond (3, -2) [wall 5 0, floorTile] .slide == .clear
end PlatformingExamples.ResolveSimultaneousContacts
```

The first actor hits the wall and floor halfway through the tick. Both velocity components reverse at half speed. The second actor would need a horizontal speed of at least 4 and at most −4. No velocity meets both limits.

Each contacting face imposes a minimum outward speed relative to its obstacle. A corner constrains both axes. The solver selects the closest permitted velocity on each axis. `Body.respond_perm` proves that scene order cannot change the result. `Impact.joint_no_reentry` guarantees separation from each supplied contact under constant velocities.

- `clear` means no positive-area overlap during the step.
- `penetrating` requires position correction before velocity resolution.
- `conflict` means the face limits disagree at the chosen restitution. A smaller coefficient may allow a solution.
- `resolved` gives the time within the tick and the outgoing world velocity. Check the remaining motion separately for later impacts.

For contacts from another source, pass simultaneous impacts and their common incoming velocity to `Impact.joint?`. It uses each obstacle’s velocity and the separation at contact. The caller groups contacts by time.

# Continue after a bounce
%%%
tag := "platforming-continue-after-a-bounce"
%%%

Use `Body.motion` to start a tick and `TickMotion.run` to follow the remaining path after each response. Obstacles keep their initial velocities throughout the tick. Supply their positions at time zero even when resuming a partial result.

Import `Gamelib.Physics.TickMotion`.

```lean
namespace PlatformingExamples.ContinueAfterABounce
open Gamelib.Motion

def actor : Body := ⟨⟨1, 1⟩, (0, 0)⟩
def wall (x : Int) : Body × Point := (⟨⟨1, 10⟩, (x, 0)⟩, (0, 0))
def scene := [wall (-4), wall 4]
def first := (actor.motion (12, 1)).run scene .elastic 1
def result := first.resume scene .elastic 2

#guard first.status == .limit (1/2)
#guard first.center == (2, 1/6)
#guard first.remaining == 5/6
#guard result.status == .complete
#guard result.impacts == [(1/6, (-12, 1)), (1/2, (12, 1)), (5/6, (-12, 1))]
#guard result.center == (0, 1)
end PlatformingExamples.ContinueAfterABounce
```

The first run resolves one collision at time ⅙. The next contact would occur at ½. The result retains the last resolved state, so ⅚ of the tick remains. Each simultaneous group costs one response. Free motion costs none. The budget bounds the work even if repeated contacts leave little time between them.

- `complete` gives the center and velocity at tick end.
- `limit t` gives the next unresolved time. Resume with more responses and the same scene and restitution. `TickMotion.resume_run` proves equivalence to a single run with the combined budget.
- `penetrating` and `conflict` stop at the problematic contact with the incoming velocity. More budget cannot resolve either condition.

`result.motion.velocity` is the current world velocity. Use `result.center` for the current position. Each segment uses absolute time, so its `origin` is the extrapolated position at time zero. `TickMotion.redirect_position` proves that changing velocity preserves the center at contact. The default coefficient is zero. Each box moves at constant velocity between collisions.

# Apply friction at impact
%%%
tag := "platforming-apply-friction-at-impact"
%%%

Use `TickMotion.respondWith` for one collision or pass a friction coefficient to `run` and `resume`. The coefficient can exceed 1. `Friction.of?` rejects negative values.

Import `Gamelib.Physics.TickMotion`.

```lean
namespace PlatformingExamples.ApplyFrictionAtImpact
open Gamelib.Motion

def actor : Body := ⟨⟨1, 1⟩, (0, 0)⟩
def belt : Body × Point := (⟨⟨30, 1⟩, (0, -4)⟩, (3, 0))
def fall := actor.motion (6, -4)
def grip : Friction := ⟨1/2, by grind⟩

#guard fall.respondWith [belt] .slide grip == .resolved (1/2) (4, 0)
#guard fall.respondWith [belt] .elastic grip == .resolved (1/2) (3, 4)
#guard (fall.run [belt] .slide 1 grip).center == (5, -2)
end PlatformingExamples.ApplyFrictionAtImpact
```

The actor moves right at 6 units per tick and the belt moves right at 3. Sliding changes the vertical speed by 4. With a coefficient of ½, friction can reduce the horizontal slip by at most 2. The actor leaves the impact moving right at 4. An elastic rebound changes the vertical speed by 8, enough to match the belt without overshooting.

The solver first resolves the normal speeds. If only one axis changes, it moves the other component toward the speed of the surface setting the normal limit. Other contacts still constrain that adjustment. When both axes change or equally binding surfaces disagree on tangential speed, the solver keeps the normal solution. `TickMotion.respondWith_no_reentry` covers all touching boxes under constant velocities.

This coefficient controls the impulse at contact. It does not model continuing drag or static friction between impacts. Pass the same coefficient when resuming a limited run.
