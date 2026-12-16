import Gamelib.Presentation.ParticleBudget

namespace GamelibTest.ParticleBudget
open Gamelib Particle

private def request (id start life burst minimum : Nat) : Request Nat :=
  { effect := { id, start, lifetime := life+1, positive := by omega, burst := minimum+burst }
    minimum, valid := by simp }

private def result (rs : List (Request Nat)) (limit : Nat) :=
  match fitBursts id limit rs with
  | .error t => Sum.inl t
  | .ok es => Sum.inr (es.map Emitter.burst)

private def glow := request 2 0 3 5 1
private def fog := request 1 2 2 4 2
private def ring := request 1 4 0 7 0

-- Later mandatory births constrain earlier bursts until their expiration.
#guard result [glow,fog,ring] 9 == .inr [3,3,6]
#guard result [fog,glow,ring] 9 == .inr [6,1,3]
#guard result [glow,fog,ring] 3 == .inl 2
#guard result [glow,fog,ring] 1 == .inl 0
#guard result [glow,ring] 8 == .inr [4,7]
#guard result [] 0 == .inr []
#guard result [request 0 2 1 (10^60) 10] 0 == .inr [10^60+10]
#guard result [request 3 (10^40) (10^30) (10^60) 0] 100 == .inr [33]

private def stream (start : Nat) : Request Nat where
  effect := {id := 1, start, lifetime := 2, duration := 4, count := 3, period := 2, burst := 2}

#guard result [stream 3] 2 == .inl 4
#guard result [stream 3] 4 == .inr [1]
#guard result [stream 3] 5 == .inr [2]

-- A late stream can first exceed the limit after every burst has expired.
private def longTail : Request Nat where
  effect :=
    {id := 1, start := 5, lifetime := 1, duration := 10^30,
     count := 2, period := 10^30, burst := 1}

#guard result [longTail] 0 == .inl (5+10^30/2-1)
#guard result [longTail] 1 == .inr [1]

private def alternatives : List (Request Nat) → List (List (Emitter Nat))
  | [] => [[]]
  | r::rs => (List.range (r.effect.burst-r.minimum+1)).flatMap fun extra =>
      (alternatives rs).map (r.choose extra :: ·)

-- Every test emitter expires before tick 12. Enumerate all legal burst
-- vectors and check the load at each tick before comparing priorities.
private def check (rs : List (Request Nat)) (limit : Nat) :=
  let ticks := List.range 12
  let choices := (alternatives rs).filter fun es =>
    ticks.all fun t => loadAt es id t ≤ limit
  match fitBursts id limit rs with
  | .error t => choices.isEmpty && ticks.find? (fun u => loadAt (baseline rs) id u > limit) == some t
  | .ok es =>
    let sizes := es.map Emitter.burst
    let feasible := choices.map fun xs : List (Emitter Nat) => xs.map Emitter.burst
    feasible.contains sizes && feasible.all (fun v => v ≤ sizes) &&
      ticks.all fun t => loadAt es id t ≤ limit

private def rows := [stream 1,stream 3,request 1 0 4 2 1,request 2 4 1 1 2,request 0 3 0 1 1]

#guard rows.all fun a => rows.all fun b => rows.all fun c =>
  (List.range 13).all (check [a,b,c])

-- Every group of seven overlapping bursts consumes 43 units. Once the
-- first burst expires, its ten units become available again.
private def longScene := (List.range 1000).map fun i =>
  ({ effect := {id := 1, start := 2*i, lifetime := 13, burst := 10}, minimum := 1 } : Request Nat)

#guard match fitBursts id 43 longScene with
  | .error _ => false
  | .ok es => es.length == 1000 && es.zipIdx.all fun (e,i) =>
    e.burst == ([10,10,10,10,1,1,1] : List Nat)[i%7]?.getD 0

end GamelibTest.ParticleBudget
