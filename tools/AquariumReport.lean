import Aquarium
open Aquarium Aquarium.Data

def choiceName (help : Option Bool) := if help == some true then "도움" else "안전"
def endingName : Option Ending → String
  | some .alone => "마지막 관람객"
  | some .together => "함께 나가는 아침"
  | none => "미완료"

def main : IO Unit := do
  IO.println "# 폐관 후의 바다 진행 검사\n"
  IO.println s!"{route.length}단계의 진행 모델에서 {states.length}개 상태를 검사했다. 이 중 추격 실패 상태는 {states.length - checkpoints.length}개다. [모델의 가정과 검증 범위](Aquarium.md)를 함께 참조한다.\n"
  IO.println "## 선택별 결말\n"
  IO.println "오답과 실패가 없는 경로에 이어 모든 퍼즐에서 한 번씩 오답을 내고 모든 추격에서 한 번씩 실패한 경로를 검사한다.\n"
  IO.println "| 극장 | 심해관 | 검역 | 신뢰 | 최종 행동 | 결말 | 일반 / 재시도 전이 수 |"
  IO.println "|---|---|---|---:|---|---|---:|"
  for p in plans do
    let b := p.choices
    let normal := replay p false start route
    let retry := replay p true start route
    unless validPlay p true && validPlay p false do throw (IO.userError "Invalid trace")
    let action := if p.back then "돌아감" else "떠남"
    let result := endingName (retry.getLast?.bind State.ending)
    IO.println s!"| {choiceName b.jelly} | {choiceName b.deep} | {choiceName b.quarantine} | {b.trust} | {action} | {result} | {normal.length} / {retry.length} |"
  IO.println "\n## 진행 순서와 선행 조건\n"
  IO.println "표에는 진행 모델에서 명시한 선행 사실과 복구 앵커를 표시한다. 구역 전환과 추격 경로의 문 조건은 [지도 모듈](../examples/Aquarium/World.lean)에서 추가로 검사한다.\n"
  IO.println "| 순서 | 진행 사건 | 선행 사실 | 체크포인트 |"
  IO.println "|---:|---|---|---|"
  for task in route, i in [1:route.length+1] do
    let cp := (anchors.find? (·.detail == task.fact)).map Point.id
    let needs := String.intercalate ", " task.needs
    IO.println s!"| {i} | `{task.fact}` | {needs} | {cp.getD ""} |"
