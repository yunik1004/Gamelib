import Gamelib
import Samples.Presentation

namespace Samples

structure DuelDesign where
  encounter : Encounter
  dressCodes : List DressCode := []
  presentation : Presentation
  textRequired : List Event := []
  animatedHit : Bool := false

def DuelDesign.errors (g : DuelDesign) : List String :=
  let e := g.encounter
  let cast := [e.player.character, e.enemy.character]
  let p := g.presentation
  let issue := fun (ok : Bool) (msg : String) => if ok then [] else [msg]
  (cast.flatMap fun c => issue c.wellFormed (c.name ++ " 장비 슬롯 또는 부위 중복")) ++
  (g.dressCodes.flatMap fun d =>
    (d.offenders cast).map fun name => name ++ " 장비 외형 규칙 위반") ++
  issue (e.player.hp ≤ e.player.stats.maxHP && e.enemy.hp ≤ e.enemy.stats.maxHP)
    "최대 체력 초과" ++
  issue p.flow.valid "화면 이동 경로 또는 입력 오류" ++
  issue (p.bindings.all fun b => b.cue.valid p.budget) "연출 리소스 또는 수치 오류" ++
  issue (!g.animatedHit || p.bindings.any fun b =>
    b.event == .hit && match b.cue with | .animation .. => true | _ => false)
    "타격 애니메이션 누락" ++
  issue (p.synced e.skill) "연출 시간 불일치" ++
  (g.textRequired.flatMap fun event =>
    issue (p.hasText event) s!"{repr event} 텍스트 누락")

def DuelDesign.Valid (g : DuelDesign) : Prop := g.errors = []

end Samples
