import Samples.Art
namespace Samples

structure Stats where
  maxHP : Nat
  power : Nat
  defense : Nat
  deriving Repr

structure Actor where
  character : Character
  stats : Stats
  hp : Nat
  xp : Nat := 0
  coins : Nat := 0
  readyAtMs : Nat := 0

structure Skill where
  name : String
  bonus : Nat
  windupMs : Nat
  cooldownMs : Nat
  deriving Repr

inductive Event where
  | hit | defeat | levelUp | purchased | custom (name : String)
  deriving BEq, Repr

structure Reward where
  xp : Nat
  coins : Nat

structure Growth where
  xpPerLevel : Nat
  positive : xpPerLevel > 0 := by decide

def Growth.level (g : Growth) (a : Actor) := 1 + a.xp / g.xpPerLevel

def Actor.heal (a : Actor) (n : Nat) : Actor :=
  { a with hp := min a.stats.maxHP (a.hp + n) }

theorem heal_bound (a : Actor) (n : Nat) :
    (a.heal n).hp ≤ a.stats.maxHP := by unfold Actor.heal; exact Nat.min_le_left _ _

structure Encounter where
  player : Actor
  enemy : Actor
  reward : Reward
  growth : Growth
  skill : Skill

structure Outcome where
  state : Encounter
  impactMs : Nat
  events : List Event

/-- Resolve one action up to impact. The cooldown starts at impact. -/
def Encounter.act (e : Encounter) (now : Nat) : Option Outcome := do
  let a := e.player
  let b := e.enemy
  guard (a.hp > 0 && b.hp > 0 && now >= a.readyAtMs)
  let impact := now + e.skill.windupMs
  let hp := b.hp - (a.stats.power + e.skill.bonus - b.stats.defense)
  let win := hp == 0
  let next := { a with
    readyAtMs := impact + e.skill.cooldownMs
    xp := a.xp + (if win then e.reward.xp else 0)
    coins := a.coins + (if win then e.reward.coins else 0) }
  let events := [Event.hit] ++ (if win then [.defeat] else []) ++
    (if e.growth.level next > e.growth.level a then [.levelUp] else [])
  return ⟨{ e with player := next, enemy := { b with hp } }, impact, events⟩

theorem no_repeat_reward (e : Encounter) (now : Nat) (h : e.enemy.hp = 0) :
    e.act now = none := by simp [Encounter.act, h, guard]

structure Inventory where
  capacity : Nat
  items : List Item := []

def buy (a : Actor) (bag : Inventory) (item : Item) (price : Nat) :
    Option (Actor × Inventory × Event) := do
  guard (a.coins >= price && bag.items.length < bag.capacity)
  return ({ a with coins := a.coins - price }, { bag with items := item :: bag.items }, .purchased)

end Samples
