import Gamelib
open Gamelib
namespace Footprints

inductive Weather where
  | dry | rain | cold | mild
  deriving DecidableEq, Repr
inductive Item where
  | water | box | blanket | ball
  deriving DecidableEq, Repr
inductive Distance where
  | far | middle | near
  deriving DecidableEq, Repr
inductive Stage where
  | wary | watch | stay
  deriving DecidableEq, Repr
inductive Result where
  | tooClose | wrongItem | tooFar | trust
  deriving DecidableEq, Repr

def correct : Weather → Item
  | .dry => .water
  | .rain => .box
  | .cold => .blanket
  | .mild => .ball

def target : Stage → Distance
  | .wary => .far
  | .watch => .middle
  | .stay => .near

def rankDistance : Distance → Nat
  | .far => 0
  | .middle => 1
  | .near => 2

structure Placement where
  item : Item
  zone : Distance
  deriving DecidableEq, Repr

structure Attempt where
  weather : Weather
  stage : Stage
  placed : Placement
  deriving Repr

def Attempt.distance (x : Attempt) := rankDistance x.placed.zone
def Attempt.goal (x : Attempt) := rankDistance (target x.stage)
def Attempt.suitable (x : Attempt) := decide (x.placed.item = correct x.weather)

def outcomes : Decision Attempt Result := [
  onValue "RT-RESULT-01" (fun x => x.distance > x.goal) .tooClose,
  onValue "RT-RESULT-02" (fun x => x.distance ≤ x.goal && !x.suitable) .wrongItem,
  onValue "RT-RESULT-03" (fun x => x.distance < x.goal && x.suitable) .tooFar,
  onValue "RT-RESULT-04" (fun x => x.distance == x.goal && x.suitable) .trust]

def attempts : List Attempt :=
  [Weather.dry, .rain, .cold, .mild].flatMap fun w =>
  [Stage.wary, .watch, .stay].flatMap fun s =>
  [Item.water, .box, .blanket, .ball].flatMap fun i =>
  [Distance.far, .middle, .near].map fun z => ⟨w,s,⟨i,z⟩⟩

#guard attempts.length == 144
#guard (outcomes.audit attempts).unique
#guard (outcomes.audit attempts).unused.isEmpty

theorem exactlyOne (x : Attempt) : (outcomes.labels x).length = 1 := by
  obtain ⟨w,s,⟨i,z⟩⟩ := x
  cases s <;> cases z <;> by_cases h : i = correct w <;>
    simp [outcomes,onValue,Decision.labels,Attempt.distance,Attempt.goal,Attempt.suitable,
          rankDistance,target,h]

def judge (w : Weather) (s : Stage) (p : Placement) : Result :=
  outcomes.resolve exactlyOne ⟨w,s,p⟩

theorem judge_eq (w : Weather) (s : Stage) (p : Placement) :
    judge w s p =
      if rankDistance p.zone > rankDistance (target s) then .tooClose
      else if p.item != correct w then .wrongItem
      else if rankDistance p.zone < rankDistance (target s) then .tooFar
      else .trust := by
  rw [judge, Decision.resolve_eq]
  obtain ⟨i,z⟩ := p
  cases s <;> cases z <;> by_cases h : i = correct w <;>
    simp [outcomes,onValue,Decision.run,Decision.explain,List.find?,
          Attempt.distance,Attempt.goal,Attempt.suitable,rankDistance,target,h]

theorem trust_iff (w : Weather) (s : Stage) (p : Placement) :
    judge w s p = .trust ↔ p.item = correct w ∧ p.zone = target s := by
  obtain ⟨i,z⟩ := p
  cases s <;> cases z <;> simp [judge_eq, target, rankDistance] <;> split <;> decide

structure Progress where
  stage : Stage
  marks : Fin 4
  deriving DecidableEq, Repr

def Progress.total (p : Progress) : Nat :=
  4 * rankDistance (target p.stage) + p.marks.val

def award (r : Result) : Nat := if r = .trust then 1 else 0

def advance (p : Progress) (r : Result) : Option Progress :=
  let n := p.marks.val + award r
  if h : n < 4 then some ⟨p.stage, ⟨n,h⟩⟩
  else match p.stage with
    | .wary => some ⟨.watch,0⟩
    | .watch => some ⟨.stay,0⟩
    | .stay => none

def totalAfter (p : Option Progress) := (p.map Progress.total).getD 12

theorem advance_exact (p : Progress) (r : Result) :
    totalAfter (advance p r) = p.total + award r := by
  obtain ⟨s,⟨n,h⟩⟩ := p
  cases s <;> cases r <;> simp [advance, award, totalAfter, Progress.total, target, rankDistance, h]
    <;> split <;> simp [Progress.total, target, rankDistance] <;> omega

theorem failed_unchanged (p : Progress) (r : Result) (h : r ≠ .trust) :
    advance p r = some p := by simp [advance, award, h, p.marks.isLt]

def randomStep (seed : UInt64) : UInt32 × UInt64 :=
  let x := (((seed >>> 18) ^^^ seed) >>> 27).toUInt32
  let rot := (seed >>> 59).toUInt32
  ((x >>> rot) ||| (x <<< ((0 - rot) &&& 31)), seed * 6364136223846793005 + 0xDA3E39CB94B95BDB)

def shuffle (cards : Array Weather) (seed : UInt64) : List Weather × UInt64 := Id.run do
  let mut rng := seed
  let mut deck := cards
  for i in (List.range cards.size).reverse do
    if i > 0 then
      let (x,next) := randomStep rng
      rng := next
      deck := deck.swapIfInBounds i (x.toNat % (i+1))
  return (deck.toList,rng)

structure Deck where
  active : Weather
  rest : List Weather
  seed : UInt64
  deriving Repr

def firstDeck : Deck :=
  let (cards,rng) := shuffle #[.dry,.cold,.mild] 0x853C49E6748FEA9B
  ⟨.rain,cards,rng⟩

def Deck.draw (d : Deck) : Deck :=
  match d.rest with
  | x :: xs => ⟨x,xs,d.seed⟩
  | [] =>
    let (cards,rng) := shuffle #[.dry,.rain,.cold,.mild] d.seed
    match cards with
    | a :: b :: xs => if a == d.active then ⟨b,a::xs,rng⟩ else ⟨a,b::xs,rng⟩
    | _ => d
end Footprints
