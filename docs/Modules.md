# 모듈 안내

[README](../README.md) · [검증 가이드](Verification.md) · [공개 진입점](../Gamelib.lean)

모듈 경로는 파일의 위치를 나타낸다. 예를 들어 `import Gamelib.Time.Schedule`을 쓰면 `Gamelib.Window`를 사용할 수 있다. `open Gamelib`을 추가하면 `Window`로 줄여 쓸 수 있다.

## 규칙을 선택하는 기준

| 설계 질문 | 시작할 API |
|---|---|
| 대상이 요구 조건을 모두 만족하는가? | `Requirement`, `Specification.Valid` |
| 관계를 따라가면 필요한 속성을 가진 대상이 있는가? | `Graph`, `Rule.needs`, `violations` |
| 입력 하나에 판정이 두 개 이상 적용되는가? | `Decision.labels`, `Decision.audit` |
| 특정 기록에서 처음 실패한 입력은 무엇인가? | `System.monitor`, `Failure` |
| 모든 도달 상태에서 목표로 가는 경로가 남는가? | `Progress.faults`, `Progress.safe` |
| 여러 결과가 허용될 때 모든 기록이 조건을 지키는가? | `Rulebook.Valid` |

## 파일별 API

각 행의 파일 이름은 해당 분야의 모듈 경로 마지막 부분이다. 예를 들어 Core의 Scale은 `Gamelib.Core.Scale`이다.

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

## 결과를 해석할 때

- `Interval.contains`는 양 끝을 포함한다. `Window.active`는 종료 시점을 제외한다. `Rect.contains`는 왼쪽과 위쪽 경계만 포함한다.
- `Network.distance`가 `none`을 반환하면 주어진 탐색 깊이에서 경로를 찾지 못했다는 뜻이다. 탐색 한도를 늘리면 결과가 달라질 수 있다.
- `Effect.batch`는 하나라도 실패하면 전체 변경과 이벤트를 폐기한다. `Workflow.dispatch`는 선택한 경로의 효과가 실패해도 다음 경로를 시도하지 않는다.
- `Inspection`은 전달받은 측정값을 판정한다. 파일 읽기와 측정은 호출하는 프로젝트가 맡는다.
