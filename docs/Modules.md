# 모듈 안내

[README](../README.md) · [검증 가이드](Verification.md) · [공개 진입점](../Gamelib.lean)

파일 경로에서 `.lean`을 빼고 `/`를 `.`으로 바꾸면 모듈 이름이 된다. 예를 들어 `Gamelib/Time/Schedule.lean`은 `import Gamelib.Time.Schedule`로 불러온다. 이 모듈의 `Gamelib.Window`는 `open Gamelib`을 쓰면 `Window`로 줄여 쓸 수 있다.

## 작업별 API

| 작업 | API |
|---|---|
| 대상의 요구 조건 검사 | `Requirement`, `Specification.Valid` |
| 연결된 대상의 속성 검사 | `Graph`, `Rule.needs`, `violations` |
| 한 입력에 여러 판정이 겹치는 지점 찾기 | `Decision.labels`, `Decision.audit` |
| 입력 기록에서 첫 실패 찾기 | `System.monitor`, `Failure` |
| 모든 도달 상태에서 목표로 가는 경로 증명 | `Progress.faults`, `Progress.safe` |
| 가능한 기록의 존재와 각 기록의 의무 이행 증명 | `Rulebook.Valid` |

## 파일별 API

| 분야 | 모듈 | 제공 기능 |
|---|---|---|
| Core | [Foundation](../Gamelib/Core/Foundation.lean) | `Key`와 `Quantity`의 타입 구분, 속성, 요구 조건과 실행 검사 |
| Core | [Structure](../Gamelib/Core/Structure.lean) | 개체, 구성 요소와 관계의 합성 |
| Core | [Resources](../Gamelib/Core/Resources.lean) | 자원 차감과 잔액 보존, 정수 가중치 분포 |
| Core | [Scale](../Gamelib/Core/Scale.lean) | 단위가 있는 비율, 반올림, 범위 제한, 기대값과 확률 |
| Core | [History](../Gamelib/Core/History.lean) | 최초 값 유지, 복구 후보 선택, 일련번호, 임계값 통과와 백분위 |
| Logic | [Basic](../Gamelib/Logic/Basic.lean) | 등록한 노드의 속성·관계 규칙과 위반 목록 |
| Logic | [Specification](../Gamelib/Logic/Specification.lean) | 정적 요구 조건, 도달 목표, 불변식과 기록별 의무 |
| Logic | [Decision](../Gamelib/Logic/Decision.lean) | 순서가 있는 판정표, 누락·중복·미사용 행 진단 |
| Logic | [Ranking](../Gamelib/Logic/Ranking.lean) | 동률을 순서대로 해소하는 비교 함수 |
| Logic | [Contract](../Gamelib/Logic/Contract.lean) | 전이 전후 상태와 이벤트 검사, 최초 실패 보고 |
| Space | [Basic](../Gamelib/Space/Basic.lean) | 직사각형, 격자, 영역 선택과 정렬 |
| Space | [Space3](../Gamelib/Space/Space3.lean) | 3차원 상자, 교차·접촉·관통, 부착점 배치 |
| Space | [Navigation](../Gamelib/Space/Navigation.lean) | 제한 깊이 경로 탐색, 자극과 기억, 해금 조건, 상태 전이표 |
| Time | [Spacetime](../Gamelib/Time/Spacetime.lean) | 닫힌 시간 구간, 시각이 있는 이벤트, 좌표 변환 |
| Time | [Schedule](../Gamelib/Time/Schedule.lean) | 반열린 구간, 주기, 예약 충돌과 연속 유지 시간 |
| Physics | [Motion](../Gamelib/Physics/Motion.lean) | 정수 좌표의 상자 겹침과 축 방향 경유점 이동 |
| Interaction | [Basic](../Gamelib/Interaction/Basic.lean) | 입력 매핑, 반응과 지정 시간 내 입력 판정 |
| Interaction | [Interface](../Gamelib/Interaction/Interface.lean) | 위젯 가시성, 포커스, 조작 영역 충돌과 최소 크기 |
| Presentation | [Representation](../Gamelib/Presentation/Representation.lean) | 에셋, 색상, 시각·음향·애니메이션, 카메라와 레이아웃 |
| Presentation | [Assembly](../Gamelib/Presentation/Assembly.lean) | 부품 경로와 장착 슬롯, 중복 ID·누락·순환 검사 |
| Presentation | [Sequence](../Gamelib/Presentation/Sequence.lean) | 상대 시간 연출의 전개와 순서 검사 |
| Simulation | [Dynamics](../Gamelib/Simulation/Dynamics.lean) | 상태 전이, 이벤트, 입력 재생과 도달 가능성 |
| Simulation | [Workflow](../Gamelib/Simulation/Workflow.lean) | 경로 선택과 여러 효과의 일괄 적용 |
| Simulation | [Exchange](../Gamelib/Simulation/Exchange.lean) | 중복 비용을 합산한 거래, 참가자별 제출 검사 |
| Verification | [Progress](../Gamelib/Verification/Progress.lean) | 도달 상태에서 목표까지 가는 유한 경로 증명 |
| Verification | [Allocation](../Gamelib/Verification/Allocation.lean) | 중복 점유 없는 배치 열거와 목표에서 역으로 계산한 순위 |
| Verification | [Inspection](../Gamelib/Verification/Inspection.lean) | 이미지·메시의 측정값 기반 검사 |
| Verification | [Rig](../Gamelib/Verification/Rig.lean) | 뼈대, 스킨, 애니메이션 클립과 키프레임 검사 |

## API를 고를 때 확인할 경계

### 단위와 식별자

`Key`, `Quantity`, `Rate`의 타입 인자는 같은 값이라도 용도가 다르면 구별해 준다. 단위를 나타내는 타입에 `DecidableEq`나 `Repr`을 정의할 필요는 없다. `Quantity`의 수치 타입에는 사용하는 연산에 맞는 인스턴스가 필요하다.

```lean
import Gamelib.Core.Scale
open Gamelib

inductive Meter
inductive Second

def speed : Rate Meter Second := ⟨3/2⟩
def elapsed : Quantity Second Rat := ⟨3⟩
def distance : Quantity Meter Rat := speed.apply elapsed

#guard distance == ⟨9/2⟩
```

### 시간, 공간과 입력

| API | 경계에서의 동작 |
|---|---|
| `Interval.contains` | 시작과 끝을 모두 포함한다. |
| `Window.active` | 종료 시점은 제외한다. |
| `Rect.contains` | 왼쪽과 위쪽만 포함한다. |
| `Motion.overlaps` | 두 상자가 양의 면적으로 겹쳐야 한다. 모서리 접촉이나 반폭·반높이가 0인 상자는 제외한다. |
| `Walker.step` (`Gamelib.Motion`) | 실제 위치가 바뀌지 않으면 직전 방향을 유지한다. 이미 도착한 경유점은 목록에서 뺀다. |
| `Box3.touches` / `Box3.penetrates` | 표면만 닿아도 `touches`는 참이다. `penetrates`는 세 축에서 모두 양의 길이로 겹쳐야 참이다. |
| `Panel.binding` | 보이는 위젯 중 가장 위에 있는 위젯이 비활성 상태라면 아래 위젯에도 입력이 전달되지 않는다. |

### 탐색과 전이

- `Network.distance`는 한도와 같은 길이의 경로까지 찾는다. `none`은 그 한도 안에 경로가 없다는 뜻이다. 여러 목적지를 확인하는 `Network.unreachable`은 한 번의 너비 우선 탐색으로 찾지 못한 목적지를 입력 순서대로 돌려준다. 중복 목적지도 유지한다.
- `Transitions.network`에는 선언한 간선이 모두 들어간다. 같은 상태와 행동에 여러 행이 있으면 `Transitions.step`은 첫 행만 실행한다. 그래프로 실행 가능성을 검증하기 전에 `deterministic`을 확인한다.
- `Effect.batch`에서 한 연산이 실패하면 전체 변경과 이벤트를 폐기한다. `Workflow.dispatch`는 선택한 경로의 효과가 실패해도 다음 경로를 시도하지 않는다.

### 에셋 검사

호출하는 프로젝트에서 파일을 읽고 측정값을 `Inspection`에 전달한다. 검사 결과는 전달한 값에만 적용된다.

- `Assembly.issues`는 순환이 있으면 처음 발견한 순환을 보고한다. `1 → 2 → 3 → 2`에서는 순환에 속한 `[2, 3, 2]`만 반환한다.
- `ImageFacts.consistent`는 가시 영역이 이미지 안에 있는지, 가시 픽셀 수가 영역 크기와 맞는지 확인한다. 주색 픽셀 수는 불투명 픽셀 수 이하이고, 불투명 픽셀 수는 가시 픽셀 수 이하여야 한다. `transparentMargin`과 `color`는 모순된 측정값을 거부한다. `dimensions`는 가로와 세로만 비교한다.
- `RigFacts.skin`은 잘못된 가중치, 빈 뼈대, 중복 이름, 없는 부모와 순환 참조를 거부한다. 부모와 자식의 입력 순서는 자유롭다.
- `RigFacts.motion`은 변화가 있는 트랙의 키 시각 목록을 비교한다. 키가 두 개 이상이고 시각이 감소하지 않으며 마지막 시각이 클립 길이 이하여야 한다. 밀리초로 반올림한 키는 같은 시각을 가질 수 있다.
