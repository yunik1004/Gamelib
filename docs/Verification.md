# 검증 가이드

[README](../README.md) · [모듈 안내](Modules.md)

패키지를 빌드한 뒤 코드 블록 하나를 `Check.lean`에 저장하고 `lake env lean Check.lean`을 실행한다. 각 블록은 독립적으로 실행할 수 있다.

## 1. 판정이 겹치는 입력 찾기

입력 10은 `≤ 10`과 `≥ 10`을 모두 만족한다. [Decision](../Gamelib/Logic/Decision.lean)의 `explain`으로는 먼저 일치한 `low`만 보인다. `audit`으로 두 행이 겹친 지점을 찾고 첫 조건을 `< 10`으로 바꿔 보자.

```lean
import Gamelib.Logic.Decision
open Gamelib

def rules : Decision Nat Bool := [
  onValue "low" (· ≤ 10) false,
  onValue "high" (· ≥ 10) true
]

#guard rules.explain 10 == some ("low", false)
#guard (rules.audit [9, 10, 11]).overlaps == [(10, ["low", "high"])]

def disjoint : Decision Nat Bool := [
  onValue "low" (· < 10) false,
  onValue "high" (· ≥ 10) true
]

#guard (disjoint.audit [9, 10, 11]).unique
```

`unique`가 참이면 검사한 입력마다 한 행만 일치하고 행 이름에 중복이 없다. 여기서 검사한 값은 9, 10, 11뿐이다. 한 번도 선택되지 않은 행은 `unused`에서 확인한다.

## 2. 기록에서 첫 위반 찾기

한 번에 2까지만 늘릴 수 있는 카운터에 1, 2, 3을 차례로 더한다. [System.monitor](../Gamelib/Logic/Contract.lean)로 실행하면 세 번째 입력 직전의 값은 3이고, 위반한 계약 이름은 `step`이다.

```lean
import Gamelib.Logic.Contract
open Gamelib

def counter : Gamelib.System Nat Nat Unit :=
  ⟨0, fun s n => some ⟨s + n, []⟩⟩

def limit : Contract Nat Nat Unit :=
  Contract.increasesByAtMost "step" id 2

#guard (counter.monitor [limit] [1, 2]).isOk
#guard match counter.monitor [limit] [1, 2, 3] with
  | .error f => f.index == 3 && f.before == 3 && f.violations == ["step"]
  | .ok _ => false
```

`Failure.index`는 1부터 센다. 실패 원인은 두 필드로 구분한다.

| 원인 | `outcome` | `violations` |
|---|---|---|
| 전이 거부 | `none` | 빈 목록 |
| 전이 결과가 계약 위반 | `some`에 담긴 전이 결과 | 위반한 계약 이름 목록 |

모든 도달 상태에서 조건이 유지됨을 증명하려면 [System.invariant](../Gamelib/Simulation/Dynamics.lean)를 쓴다. 먼저 초기 상태에서 조건이 성립함을 보인다. 이어서 그 조건을 만족하는 상태에서 출발한 모든 성공 전이가 조건을 보존함을 증명한다.

## 3. 목표로 가는 경로 증명하기

카운터를 2에서 시작해 매번 현재 값을 유지하거나 1씩 줄인다. 목표는 0이다. [Progress](../Gamelib/Verification/Progress.lean)의 순위로 카운터 값 자체를 쓰면 2에서 1로, 1에서 0으로 가는 경로를 증명할 수 있다.

```lean
import Gamelib.Verification.Progress
open Gamelib

def countdown : Progress Nat where
  states := [0, 1, 2]
  next := fun n => [n, n - 1]
  goal := (· == 0)
  rank := id

#guard countdown.faults.isEmpty

theorem canFinish : countdown.SoftlockFree 2 :=
  countdown.safe (countdown.checked (by decide)) (by decide)

def stuck : Progress Nat := { countdown with next := fun n => [n] }
#guard stuck.faults == [1, 2]
```

`Progress.faults_iff`는 검사 결과가 빈 목록일 때, 그리고 그때만 `Progress.valid`가 성립함을 증명한다. `checked`로 이 정리의 한 방향을 사용하고 `safe`에 시작 상태가 목록에 있다는 증명을 전달한다.

`canFinish`는 2에서 도달할 수 있는 어느 상태에서도 0으로 가는 유한 경로가 존재한다는 뜻이다. 2에 계속 머무르는 실행도 가능하다.

`stuck`에서는 값을 유지하는 선택만 남겨 두었다. 2에서 출발하면 1에 도달할 수 없는데도 `faults`에 1과 2가 모두 나온다. 검사 범위가 `states`에 열거한 전체 상태이기 때문이다.

### 실패 원인 좁히기

1. 각 상태의 후속 상태가 모두 `states`에 들어 있는지 확인한다.
2. 목표가 아닌 각 상태에서 순위가 더 작은 후속 상태를 찾는다. 실제 경로가 있어도 순위를 잘못 정하면 이 검사에 실패한다. [progressTo](../Gamelib/Verification/Allocation.lean)를 쓰면 목표에서 경로를 거꾸로 따라가며 순위를 계산할 수 있다.

## 회귀 테스트

저장소 루트에서 `lake test`를 실행한다. [Lake 설정](../lakefile.toml)의 `GamelibTest.+` 패턴으로 하위 폴더의 Lean 파일까지 찾는다. 변경이 없는 모듈은 빌드 캐시를 재사용한다.

경로 탐색 테스트만 검사하려면 모듈 이름을 지정한다.

```sh
lake build GamelibTest.Navigation
```

| 확인하려는 동작 | 테스트 |
|---|---|
| 단위 태그, 음수 반올림, 가중치와 이력 | [Core](../GamelibTest/Core.lean) |
| 판정표의 중복 이름과 우선순위, 명세의 유효성 | [Logic](../GamelibTest/Logic.lean) |
| 중복 비용, 참가자 순서, 일괄 처리 실패와 첫 계약 위반 | [Contracts](../GamelibTest/Contracts.lean) |
| 시간 경계, 위젯 겹침과 비활성 입력 | [Interaction](../GamelibTest/Interaction.lean) |
| 격자 간격, 3차원 상자와 부착점 | [Space](../GamelibTest/Space.lean) |
| 충돌 면적, 경유점과 정지 방향 | [Motion](../GamelibTest/Motion.lean) |
| 부품 공유와 순환, 같은 시각의 연출 순서 | [Presentation](../GamelibTest/Presentation.lean) |
| 이미지·메시 측정값, 뼈대와 키프레임 | [Inspection](../GamelibTest/Inspection.lean) |
| 탐색 한도, 목적지 중복과 최단 거리 | [Navigation](../GamelibTest/Navigation.lean) |
| 진행 순위, 누락된 상태와 배치 제약 | [Progress](../GamelibTest/Progress.lean) |

경로 검사는 자기 자신으로 향하는 간선을 포함해 노드 3개의 방향 그래프 512개를 열거한다. 각 출발점에서 탐색 한도를 0부터 3까지 바꾸며, 방문한 노드를 다시 지날 수 있는 경로를 직접 열거해 최단 거리와 미도달 목록을 대조한다. 목표별로 `progressTo`의 실패 목록도 비교한다. 이 전수 검사의 범위는 노드 3개다.

## 모델의 가정 기록하기

추격 성공을 한 번의 전이로 처리했다면 증명에 “추격에 성공할 수 있다고 가정했다”라고 적는다. 실제로 출구에 닿을 수 있는지 확인하려면 이동 속도와 충돌 조건도 모델에 포함해야 한다.
