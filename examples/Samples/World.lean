import Samples.Design
namespace Samples

structure Path (Place : Type) where
  id : String
  origin : Place
  destination : Place
  via : List Place
  travel : Nat
  capacity : Nat
  cost : Nat
  openNow : Bool := true

structure Shipment (Place : Type) where
  origin : Place
  destination : Place
  load : Nat
  deadline : Nat

def Shipment.assign {P : Type} [BEq P] (o : Shipment P) (now : Nat)
    (paths : List (Path P)) : Option (Path P) :=
  let eligible := paths.filter fun r =>
    r.origin == o.origin && r.destination == o.destination && r.openNow &&
      r.capacity ≥ o.load && now + r.travel ≤ o.deadline
  (eligible.mergeSort fun a b =>
    if a.cost != b.cost then a.cost < b.cost
    else if a.travel != b.travel then a.travel < b.travel
    else if a.via.length != b.via.length then a.via.length < b.via.length
    else a.id ≤ b.id).head?

structure Recipe (Resource : Type) where
  consume : List Resource
  produce : List Resource

/-- Each list element counts as one unit. Repeated ingredients require multiple units. -/
def Recipe.apply {R : Type} [BEq R] (r : Recipe R) (stock : List R) : Option (List R) := do
  let mut remaining := stock
  for x in r.consume do
    guard (remaining.contains x)
    remaining := remaining.erase x
  return remaining ++ r.produce

structure Visit where
  lastDay : Option Nat := none
  trust : Nat := 0
  deriving BEq, Repr

def Visit.record (v : Visit) (day : Nat) (success : Bool) : Option Visit := do
  guard (v.lastDay.all (· < day))
  return ⟨some day, v.trust + (if success then 1 else 0)⟩

structure Story (Place Fact : Type) where
  now : Nat
  location : Place
  facts : List Fact
  trust : Int
  deriving Repr

/-- Dialogue, puzzles, quests and travel share these conditions and effects. -/
structure Choice (Place Fact : Type) where
  text : String
  atPlace : Place
  destination : Place
  opens : Nat
  deadline : Nat
  duration : Nat
  requiresFacts : List Fact := []
  excludes : List Fact := []
  adds : List Fact := []
  removes : List Fact := []
  minimumTrust : Int := 0
  trustChange : Int := 0

def Choice.take {P F : Type} [BEq P] [BEq F] (c : Choice P F) (s : Story P F) :
    Option (Story P F) := do
  guard (s.location == c.atPlace && c.opens ≤ s.now && s.now+c.duration ≤ c.deadline &&
    c.requiresFacts.all s.facts.contains && !c.excludes.any s.facts.contains &&
    s.trust ≥ c.minimumTrust)
  return ⟨s.now+c.duration, c.destination,
    (c.adds ++ s.facts.filter (fun f => !c.removes.contains f)).eraseDups,
    s.trust + c.trustChange⟩

structure Appointment (ActorId Place : Type) where
  who : ActorId
  place : Place
  start : Nat
  stop : Nat

def present {I P : Type} [BEq I] [BEq P] (schedule : List (Appointment I P))
    (who : I) (whereAt : P) (now : Nat) : Bool :=
  schedule.any fun a => a.who == who && a.place == whereAt && a.start ≤ now && now < a.stop

structure Policy (State Action : Type) where
  choices : State → List Action
  utility : State → Action → Int

def Policy.choose {S A : Type} (p : Policy S A) (s : S) : Option A :=
  ((p.choices s).mergeSort (fun a b => p.utility s a ≥ p.utility s b)).head?

structure Save (S : Type) where
  version : Nat
  state : S
  tick : Nat

def Save.restore {S : Type} (snapshot : Save S) (version : Nat)
    (valid : S → Bool) : Option S :=
  if snapshot.version == version && valid snapshot.state then some snapshot.state else none

end Samples
