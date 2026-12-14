import Samples.Genres
open Samples
namespace Demo

def royalStyle : DressCode where
  role := "왕실 기사"
  slot := .rightHand
  kind := .sword
  required := [⟨.blade, .silver, .metal⟩, ⟨.grip, .black, .leather⟩]

def regalia : Item where
  name := "서리빛"
  kind := .sword
  surfaces := [⟨.blade, ⟨192,192,192⟩, .metal⟩, ⟨.grip, ⟨0,0,0⟩, .leather⟩]

def hero : Character where
  name := "리안"
  role := "왕실 기사"
  appearance := [⟨.body, .silver, .metal⟩]
  gear := [⟨.rightHand, regalia, true⟩]

def duel : Encounter where
  player := { character := hero, stats := ⟨100, 15, 5⟩, hp := 85, xp := 90 }
  enemy := { character := { name := "이끼 정령", role := "정령" },
             stats := ⟨20, 6, 3⟩, hp := 20 }
  reward := ⟨15, 30⟩
  growth := { xpPerLevel := 100 }
  skill := ⟨"서리 파동", 8, 240, 900⟩

def menu : Flow where
  home := "전투"
  screens := [⟨"전투", [⟨.menu, "가방"⟩]⟩,
              ⟨"가방", [⟨.cancel, "전투"⟩, ⟨.confirm, "상세"⟩]⟩,
              ⟨"상세", [⟨.cancel, "가방"⟩]⟩]

def blue : Color := ⟨48,128,255⟩
def feedback : Presentation where
  flow := menu
  budget := ⟨128, 100, 15⟩
  bindings := [
    ⟨.hit, 0, .animation "frost_wave" 640 240⟩,
    ⟨.hit, 0, .ui "명중" blue 450⟩,
    ⟨.hit, 0, .vfx "ice_bloom" blue 96 300⟩,
    ⟨.hit, 10, .sound "ice_chime" (-6) 320⟩,
    ⟨.hit, 0, .shake 90⟩,
    ⟨.hit, 0, .haptic 70⟩,
    ⟨.defeat, 30, .ui "정령 처치" .silver 800⟩,
    ⟨.levelUp, 80, .ui "레벨 상승" blue 1200⟩]

def game : DuelDesign where
  encounter := duel
  dressCodes := [royalStyle]
  presentation := feedback
  textRequired := [.hit, .defeat, .levelUp]
  animatedHit := true

theorem approved : game.Valid := by
  unfold DuelDesign.Valid
  decide

#eval game.errors
#eval (duel.act 0).map fun o =>
  (o.state.enemy.hp, o.state.growth.level o.state.player, o.state.player.coins, o.events)
#eval (duel.act 0).map fun o => feedback.timeline o { muted := true, reduceMotion := true }
end Demo
