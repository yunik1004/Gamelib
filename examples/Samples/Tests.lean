import Samples.Demo
open Samples Demo

def swapped (gear : List Equipment) : DuelDesign :=
  { game with encounter.player.character.gear := gear }

def dark : Item := { regalia with surfaces :=
  [⟨.blade, .black, .metal⟩, ⟨.grip, .black, .leather⟩] }

#guard (swapped [⟨.rightHand, dark, true⟩]).errors == ["리안 장비 외형 규칙 위반"]
#guard (swapped [⟨.leftHand, regalia, true⟩]).errors != []
#guard (swapped [⟨.rightHand, regalia, false⟩]).errors != []
#guard (swapped (hero.gear ++ hero.gear)).errors != []
#guard (swapped []).errors != []

def trapped : DuelDesign := { game with presentation.flow.screens :=
  [⟨"전투", [⟨.menu, "가방"⟩]⟩, ⟨"가방", []⟩] }
#guard trapped.errors == ["화면 이동 경로 또는 입력 오류"]
#guard menu.step "상세" .cancel == some "가방"

def late : DuelDesign := { game with encounter.skill.windupMs := 180 }
#guard late.errors == ["연출 시간 불일치"]
def overloaded : DuelDesign := { game with presentation.budget.maxParticles := 95 }
#guard overloaded.errors == ["연출 리소스 또는 수치 오류"]
def missingText : DuelDesign :=
  { game with presentation.bindings := feedback.bindings.filter (·.event != .levelUp) }
#guard missingText.errors == ["Samples.Event.levelUp 텍스트 누락"]

def waiting : Encounter := { duel with player.readyAtMs := 100 }
#guard (waiting.act 99).isNone
#guard (waiting.act 100).isSome
#guard ((duel.act 0).bind fun o => o.state.act 2000).isNone
#guard (buy duel.player ⟨1, []⟩ regalia 30).isNone
#guard (buy duel.player ⟨0, []⟩ regalia 0).isNone
#guard ((duel.act 0).bind fun o =>
  (buy o.state.player ⟨1, []⟩ regalia 25).map fun (a, bag, _) =>
    (a.coins, bag.items.length)) == some (5, 1)
#guard ((duel.act 0).map fun o =>
  feedback.timeline o { muted := true, reduceMotion := true, vibration := false }) ==
    some [(0, .animation "frost_wave" 640 240), (240, .ui "명중" blue 450),
          (270, .ui "정령 처치" .silver 800), (320, .ui "레벨 상승" blue 1200)]
