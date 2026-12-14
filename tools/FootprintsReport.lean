import Footprints
open Footprints

def weatherName : Weather → String
  | .dry => "건조함" | .rain => "비" | .cold => "추위" | .mild => "온화함"
def itemName : Item → String
  | .water => "물그릇" | .box => "종이상자" | .blanket => "담요" | .ball => "종이공"
def distanceName : Distance → String
  | .far => "먼 곳" | .middle => "가운데" | .near => "가까운 곳"
def stageName : Stage → String
  | .wary => "경계" | .watch => "살핌" | .stay => "머묾"
def resultName : Result → String
  | .tooClose => "너무 가까움" | .wrongItem => "물건 불일치"
  | .tooFar => "너무 멂" | .trust => "신뢰 +1"

def main : IO Unit := do
  let .ok run := game.monitor controls reference | throw (IO.userError "Replay failed")
  unless finished run.state do throw (IO.userError "Ending missing")
  IO.println "# 다녀간 자리"
  IO.println "\n**고정 화면 관찰 게임 · 캠페인 기획서**　[Lean 명세](../examples/Footprints.lean)"
  IO.println "\n길고양이가 찾아오는 창가에 물건 하나를 놓는다. 다음 날 고양이의 행동과 남은 흔적을 보고, 어떤 물건을 어디에 두면 좋을지 알아낸다."
  IO.println "\n## 1. 첫날과 다음 날"
  IO.println "\n첫 발자국을 누르면 비가 오는 저녁이 시작된다. 선반의 종이상자를 창턱 먼 곳에 놓고 종료한다. 다음 날짜에 다시 열면 고양이가 상자에 들어갔다 나온다. 화면을 클릭하면 고양이가 떠나고 털이 남는다. 털을 확인하면 기록장에 첫 관찰이 추가된다."
  IO.println "\n같은 날 다시 열면 기다림이 계속된다. 여러 날을 건너뛰어도 잠근 밤 한 건만 처리한다. 신뢰 표식은 결과가 확정될 때 한 번 지급하고, 다음 단계는 흔적을 확인한 뒤 연다."
  IO.println "\n## 2. 날씨와 물건"
  IO.println "\n| 밤 조건 | 물건 | 가로 × 세로(px) | 동작 | 동작 길이(ms) | 효과음 ID |\n|---|---|---:|---|---:|---|"
  for w in [Weather.rain,.dry,.cold,.mild] do
    let i := correct w
    let (x,y) := (appearance i).geometry
    let action := match i with
      | .box => "들어가기 → 머물기 → 나오기" | .water => "물 12번 핥기"
      | .ball => "앞발로 2번 건드리기" | .blanket => "앞발로 4번 누른 뒤 웅크리기"
    let some last := (useItem i).frames.getLast? | throw (IO.userError "Missing clip")
    IO.println s!"| {weatherName w} | {itemName i} | {x} × {y} | {action} | {last.atTime} | `{repr (itemSound i)}` |"
  IO.println "\n## 3. 신뢰와 배치"
  IO.println "\n| 단계 | 목표 거리 | 배치 중심(px) | 성공 자세 |\n|---|---|---|---|"
  for s in [Stage.wary,.watch,.stay] do
    let d := target s
    let pose := match s with | .wary => "앉아서 귀 돌리기" | .watch => "그루밍" | .stay => "식빵 자세로 눈 감기"
    IO.println s!"| {stageName s} | {distanceName d} | {anchor d} | {pose} |"
  IO.println "\n각 단계에서 표식 4개를 모은다. 실패해도 이미 얻은 표식은 남는다. 총 12개를 모으면 창이 열리고, 창 안쪽에 방석을 놓을 수 있다."
  IO.println "\n## 4. 밤 결과와 흔적"
  IO.println "\n| 조건 | 흔적 | 날씨와 물건의 관계 공개 | 신뢰 |\n|---|---|---|---|"
  IO.println "| 목표보다 가까움. 물건 종류 무관 | 경계에서 끊긴 발자국 | 아니요 | 유지 |\n| 목표보다 가깝지 않고 물건이 틀림 | 손대지 않은 물건 | 예 | 유지 |\n| 물건은 맞고 목표보다 멂 | 바깥으로 향한 발자국 | 아니요 | 유지 |\n| 물건과 거리 모두 맞음 | 남은 털 | 예 | +1 |"
  IO.println "\n[판정표 원문](../examples/Footprints/Rules.lean) · [상태 전이](../examples/Footprints/Campaign.lean)"
  IO.println "\n## 5. 화면과 연출"
  IO.println "\n- 1920 × 1080 화면에서 창턱을 세 구역으로 나눈다. 기록장 탭과 물그릇 슬롯이 겹치는 곳은 클릭하면 기록장을 열고 드래그하면 물그릇을 집는다. 이 구분은 원본 좌표를 유지하기 위한 구현 선택이다."
  IO.println "- 회갈색 줄무늬 성묘의 왼쪽 귀 끝은 잘려 있고 눈은 호박색이다. 꼬리를 제외한 시각적 몸길이는 320px이다."
  IO.println "- 관찰 중 성공 징글을 쓰지 않는다. 고양이가 물건을 사용했는지, 어떤 자세를 취했는지, 무엇을 남겼는지로 결과를 전달한다."
  IO.println "\n[화면과 입력](../examples/Footprints/Interface.lean) · [에셋](../examples/Footprints/Assets.lean) · [동작과 소리](../examples/Footprints/Presentation.lean)"
  IO.println "\n## 6. 기준 플레이 기록"
  IO.println "\n아래 표는 Lean의 `game.monitor controls reference` 실행 결과다. 날짜는 준비를 시작한 날을 0일로 센다."
  IO.println "\n| 결과일 | 단계 | 날씨 | 배치 물건 | 위치 | 판정 | 누적 표식 |\n|---:|---|---|---|---|---|---:|"
  for n in run.state.journal.reverse, k in [1:run.state.journal.length+1] do
    IO.println s!"| {k} | {stageName n.progress.stage} | {weatherName n.weather} | {itemName n.placement.item} | {distanceName n.placement.zone} | {resultName n.result} | {n.total} |"
  IO.println s!"| {run.state.lastResult.getD 0} | 결말 | — | 방석 | 창 안쪽 | 잠든 고양이 | {run.state.phase.total} |"
  IO.println "\n잠든 고양이를 클릭하면 크레딧이 시작된다. 계속 보기를 선택하면 같은 장면으로 돌아온다."
  IO.println "\n## 7. 검증 범위"
  IO.println s!"\n[검증 정리](../examples/Footprints/Verification.lean)와 [통합 명세](../examples/Footprints.lean)에서 {attempts.length}가지 판정 조합, 신뢰 상한과 보존, 중복 지급 방지, 배치 구역의 유일성, 결말 도달 가능성을 확인한다."
  IO.println "\n이 문서는 핵심 캠페인 범위다. 실제 미술·오디오 파일, 운영체제 날짜 연동, 저장 복구, 전체 메뉴는 포함하지 않는다."
