# Gamelib 사용 가이드

Lean으로 게임 디자인을 명세하고 증명하기 위한 라이브러리다. 프로젝트에서 정의한 타입을 그대로 사용한다. 캐릭터 한 명의 외형만 기술하는 문서에도 게임 전체의 상태와 입력을 선언할 필요가 없다.

```lean
import Gamelib
open Gamelib

inductive Tick
abbrev Time := Quantity Tick
def window : Interval Time := ⟨⟨10⟩, ⟨15⟩, by decide⟩
#guard during window (· == "확인") [⟨⟨15⟩, "확인"⟩]
#guard !during window (· == "확인") [⟨⟨16⟩, "확인"⟩]
```

## 시작하기

Lean 버전은 [lean-toolchain](../lean-toolchain)에 고정했다. 별도의 외부 패키지는 필요하지 않다.

- `lake build Gamelib`은 표준 라이브러리만 빌드한다.
- `lake build Benchmarks`는 표준 라이브러리의 공개 API로 작성한 [기획 사례와 증명](../examples/Benchmarks.lean)을 검사한다.
- `lake build`는 [기존 장르별 예제](../examples/Samples.lean)까지 함께 검사한다.
- 작업 폴더에 기획서를 작성한 뒤 `lake env lean MyDesign.lean`으로 검사할 수 있다.

## 설계 경계

| 모듈 | 제공하는 개념 | 작품에서 결정할 것 |
|---|---|---|
| [Foundation](../Gamelib/Foundation.lean) | 식별자, 단위, 속성, 조건, 검사 | 수치 단위와 비교 기준 |
| [Structure](../Gamelib/Structure.lean) | 개체, 구성 요소, 서로 다른 타입 사이의 관계와 합성 | 장착 부위, 소유, 소속 |
| [Logic](../Gamelib/Logic.lean) | 유한 그래프 규칙과 위반 목록 | 노드와 관계의 어휘 |
| [Dynamics](../Gamelib/Dynamics.lean) | 조건부 전이, 이벤트, 입력 재생, 도달 가능성 | 행동 순서, 종료, 실패 처리 |
| [Spacetime](../Gamelib/Spacetime.lean) | 닫힌 시간 구간, 시간 기록, 공간 영역, 좌표 변환 | 시간 기준, 공간 차원, 좌표계 |
| [Interaction](../Gamelib/Interaction.lean) | 조작 주체, 입력 할당, 구간 판정, 피드백 | 조작 방식, 판정 폭, 접근성 정책 |
| [Representation](../Gamelib/Representation.lean) | 에셋, 시각 속성, 소리, 애니메이션, 카메라, 레이아웃 | 아트 방향, 리소스 형식, 믹싱 |
| [Resources](../Gamelib/Resources.lean) | 자원 잔고, 소비와 보존, 유한 가중치 분포 | 재화, 교환비, 난수 공급 |
| [Specification](../Gamelib/Specification.lean) | 요구사항, 불변식, 목표, 가능한 기록, 리뷰 질문 | 보장할 명제와 정성 평가 |

공개 모듈은 다른 Gamelib 모듈과 Lean 기본 환경만 참조한다. 장르별 타입, 공식, 파라미터는 Samples나 개별 기획서에서 정의한다. 새 개념을 표준으로 올리기 전에 서로 다른 작품에서 같은 의미로 쓰이는지, 조합으로 표현할 수 있는지, 어떤 성질을 증명할 수 있는지 확인한다.

## 기획서를 검증하는 방법

1. **정적인 디자인**에는 `Specification`을 쓴다. 같은 대상을 가리켜야 하는 속성은 `Requirement.both`로 먼저 묶고 `Relation.requires`를 적용한다. [외형 예제](../examples/Benchmarks.lean)의 `split_rejected`는 양손의 서로 다른 에셋에서 조건을 하나씩 가져오는 오류를 거부한다.
2. **실행 가능한 규칙**에는 `System`을 쓴다. `replay`는 입력 순서대로 진행하고 전이가 거부되면 `none`을 반환한다. `run_reachable`은 성공한 실행의 최종 상태가 도달 가능함을 증명한다. `invariant`는 모든 도달 상태, `objective`는 목표에 도달하는 경로의 존재를 뜻한다.
3. **여러 결과가 가능한 규칙**에는 `Rulebook`을 쓴다. 가능한 기록이 하나 이상 존재하고 모든 가능한 기록이 조건을 만족해야 한다. 연속 시간 함수를 기록 타입으로 사용할 수도 있다. [방문 규칙 증명](../examples/Samples/Coverage.lean)의 `observation_valid`가 예다.
4. **주관적인 판단**은 `review`에 남긴다. 이 항목은 증명 대상에서 제외된다. 실제 이미지, 모델, 오디오와 엔진 구현이 명세에 일치하는지는 외부 검사가 필요하다.

## 자료와 예제

[참고 자료 집계](Inventory.md)는 `python tools/inventory.py`로 갱신한다. 공유 자료 중 다음 규칙을 축소해 [Benchmarks.lean](../examples/Benchmarks.lean)에서 조합을 시험했다. 원문 경로는 각 작업 폴더의 `app/output/gdd` 기준이다.

| 작업 폴더 | 문서 | 확인한 범위 |
|---|---|---|
| 5f72a544a519 | SYSTEM/performance.md | 120 BPM 예시에서 ±0.25박 입력 구간 |
| d0e68867a756 | SYSTEM/MATCH.md | 캐치 입력 후 140ms 구간과 조작 주체 |
| aa91d243de48 | GAME_DESIGN.md | 하루 한 번 기록, 결석 및 실패 시 신뢰 보존 |

[Showcase](../examples/Samples/Showcase.lean)에는 레이싱, 추리, 관찰, 물류, 리듬 기획 예제가 있다. [Demo](../examples/Samples/Demo.lean)는 장비와 연출을 포함한 전투 사례다. 이들은 별도의 예제 계층에 있는 특정 설계 선택을 사용한다. 자료 전체를 형식화하거나 모든 장르에 대한 표현력을 증명한 것은 아니다.

기존 프로젝트의 `import GDL`은 `import Gamelib`으로 바꾼다. 예전 장르별 타입이 필요하면 `import Samples.Genres`와 `open Samples`를 사용한다. 공통 `Change`, `Check`, `Rulebook`은 Gamelib에 있다.

## 《다녀간 자리》 실행 명세

[Footprints.lean](../examples/Footprints.lean)의 `design`과 `verified`가 기획 요구사항과 증명을 연결한다. `lake build Footprints`로 확인한다. 참고 문서는 `aa91d243de48/app/output/gdd/GAME_DESIGN.md`다.

- [Rules](../examples/Footprints/Rules.lean)에서 날씨 덱, 물건과 거리 판정, 표식과 단계 전환을 정의한다.
- [Campaign](../examples/Footprints/Campaign.lean)에서 날짜 잠금과 결과 관찰, 흔적 확인, 기록, 결말을 연결한다.
- [Presentation](../examples/Footprints/Presentation.lean)에서 좌표, 동작, 음향과 흔적 명도 조건을 정의한다.
- [Verification](../examples/Footprints/Verification.lean)에서 날짜 재처리, 표식 보존, 구역 경계와 연출 대응을 증명한다.

`ending`은 실패 없는 13일 경로이고 `reference`는 실패를 네 번 넣어 만든 17일 예시다. 날짜는 시작일을 0으로 둔 정수다. 실시간 OS 연동, 저장 파일 복구, 전체 메뉴, 실제 그림과 소리 출력은 범위에 포함하지 않았다.

## 조건표, 전이 규칙, 시간 연출

다음 예제는 [Benchmarks.lean](../examples/Benchmarks.lean)과 [Footprints.lean](../examples/Footprints.lean)에서 검사한다.

### 판정 근거와 중복 확인

```lean
import Gamelib
open Gamelib

def rating : Decision Nat String := [
  onValue "perfect" (· ≤ 10) "금",
  onValue "good" (· ≤ 30) "은"]

#eval rating.explain 5
#eval rating.audit [5,20,40]
```

[Decision](../Gamelib/Decision.lean)의 기본 정책은 첫 일치다. 5는 금으로 판정되며 두 조건에 해당한다. 40은 빠진 입력이다. 모든 일치 결과가 필요한 경우 `allOutputs`를 쓴다. `audit`은 주어진 표본에서만 누락, 중복 일치, 한 번도 선택되지 않은 행과 중복 이름을 보고한다. `resolve`는 모든 입력에 한 행만 일치한다는 증명을 요구한다. [날씨와 거리 판정](../examples/Footprints/Rules.lean)의 `exactlyOne`과 `judge_eq`에서 완전성과 기존 판정식의 동등성을 확인할 수 있다.

### 상태 변화와 이벤트

[Contract](../Gamelib/Contract.lean)의 `nondecreasing`, `increasesByAtMost`, `preserves`, `emits`로 상태와 이벤트 규칙을 선언한다. `whenAction`으로 적용할 행동을 한정한다. `contract.requirement`는 모든 성공한 전이에 대한 명제를 만든다. `system.monitor rules actions`는 첫 실패의 입력 순번(1부터), 직전 상태, 행동, 결과와 위반한 규칙 이름을 반환한다. 입력이 거부된 경우 결과는 `none`이다.

[Footprints.lean](../examples/Footprints.lean)의 `controls` 한 목록을 증명과 실행 검사에 공통으로 쓴다. `checkedReplay`는 임의의 행동 기록에 대해 두 실행 방식의 성공 결과가 일치함을 증명한다.

### 상대 시간으로 연출 작성

[Sequence](../Gamelib/Sequence.lean)의 각 구간은 값과 지속 시간이다. 마지막 값은 구간이 모두 끝나는 순간에 시작한다. [상자 연출](../examples/Footprints/Presentation.lean)의 진입 1500ms, 대기 6000ms, 퇴장 1500ms는 0, 1500, 7500, 9000ms의 네 키프레임을 만든다. `Timeline.expand`는 여러 이벤트에 붙은 상대 시각을 절대 시각으로 합치고 시각이 같으면 선언 순서를 유지한다.

## 공간, 화면, 에셋, 상태 전이

### 공간과 배치

[Space](../Gamelib/Space.lean)의 좌표는 음수가 없는 2차원 정수다. 사각형의 왼쪽과 위쪽 경계는 포함하고 오른쪽과 아래쪽은 제외한다. `Zones.indexed`는 식별자 목록 순서대로 행과 열을 채운다. 셀의 왼쪽 위를 기준으로 부착 지점을 지정한다.

```lean
import Gamelib
open Gamelib

def cells : Zones String :=
  .indexed ["A","B","C"] { first := ⟨10,20,40,30⟩, columns := 2 } (20,15)

#guard cells.valid ⟨0,0,90,80⟩
#guard cells.hit (50,20) == some "B"
#guard cells.snap (10,50) == some (30,65)
```

`Zones.valid`는 영역의 크기, 식별자 중복, 영역 겹침, 화면 포함과 부착 지점을 검사한다. 검사를 통과하면 `Zones.unique`와 `Zones.within`으로 입력 대상의 유일성과 화면 포함을 증명할 수 있다.

### 화면과 입력

[Interface](../Gamelib/Interface.lean)의 `Panel`은 위젯별 영역과 표시 조건, 활성 조건, 입력 처리 함수를 갖는다. `valid`는 식별자와 경계를 검사한다. `conflicts`는 지정한 상태에서 겹치는 위젯 쌍을 반환한다. 겹침을 허용할 경우 위에 놓인 위젯이 먼저 입력을 받고, 비활성 위젯은 아래로 입력을 전달하지 않는다. 서로 다른 제스처는 `forGesture`로 분리한다.

[창가 화면](../examples/Footprints/Interface.lean)에서 원본의 물그릇 슬롯과 기록장 탭은 x가 120 이상 216 미만, y가 936 이상 1008 미만인 영역을 공유한다. 이 예제는 클릭을 기록장, 드래그를 물건 배치에 할당했다. 기록장 페이지가 열리면 배치를 막는다.

### 에셋 조립

[Assembly](../Gamelib/Assembly.lean)에서 `Part`는 에셋 하나와 부착 슬롯별 자식 참조를 담는다. `issues`는 중복 ID, 같은 슬롯의 중복 사용, 누락된 참조와 최초 순환 경로를 보고한다. 여러 부모가 같은 부품을 참조해도 된다. `resolve`는 첫 번째 참조를 사용하므로 먼저 `issues`를 검사한다. [고양이와 물건](../examples/Footprints/Assets.lean)의 `artDirection`은 머리에서 왼쪽 귀와 눈까지 경로를 따라가며 외형을 검사한다. `motionLinked`는 물건별 동작 참조와 연출 명세의 일치를 증명한다.

### 복합 상태 전이

[Workflow](../Gamelib/Workflow.lean)의 경로는 현재 상태와 행동을 보고 수행할 작업을 고른다. `applicable`은 선택 가능한 경로 이름을 모두 반환한다. `dispatch`는 경로가 없으면 `none`, 첫 경로를 골랐지만 조건이 실패하면 `some (label, none)`을 반환한다. 조건 실패 시 후순위 경로로 넘어가지 않는다. `Effect.batch`에서 뒤의 조건은 앞서 바뀐 상태를 읽는다. 어느 단계든 실패하면 모든 변경과 이벤트를 폐기한다.

[캠페인](../examples/Footprints/Campaign.lean)의 `flow`가 실제 실행 경로다. [전이 검증](../examples/Footprints/Verification.lean)의 `step_spec`은 모든 상태와 행동에서 기존 규칙과 같은 결과를 보장한다. [Benchmarks](../examples/Benchmarks.lean)에 구매 취소, 공유 부품, 잘못된 연결, 겹치는 UI, 격자 간격 검사가 있다.

## 3D 공간과 실제 파일 검사

[Space3](../Gamelib/Space3.lean)는 부호 있는 고정 소수점 좌표와 축 정렬 경계 상자를 제공한다. `Box3.touches`는 접촉을 포함하며 `penetrates`는 세 축에서 모두 양의 길이로 겹쳐야 한다. `Attachment3`는 모델의 로컬 피벗을 월드 소켓에 맞춰 평행 이동한다. 회전과 변형, 삼각형 단위 충돌은 계산하지 않는다.

[Inspection](../Gamelib/Inspection.lean)의 검사 규칙은 순수 Lean이다. 파일을 읽을 때만 `import Gamelib.Measure`와 Python 3을 사용한다. 래스터 이미지에는 Pillow가 필요하다. 저장소 루트에서 다음 명령으로 실행한다.

```sh
lake build
lake env lean --run tools/Inspect.lean samples
python3 -B tools/test_measure.py
```

개별 파일은 `lake env lean --run tools/Inspect.lean PROFILE FILE`로 검사한다. 다른 프로젝트에서 파일 판독기를 쓰려면 `GAMELIB_READER`에 [measure.py](../tools/measure.py)의 절대 경로를 설정한다. 종료 코드 0은 통과, 1은 규격 위반, 2는 읽기 오류 또는 호출 오류다.

| PROFILE | 규칙 |
|---|---|
| image | 단일 프레임의 가시 픽셀 존재 여부 |
| mesh | OBJ에서 면을 가진 구간이 존재하는지 검사 |
| water, box, blanket, ball | [다녀간 자리](../examples/Footprints/Assets.lean)의 표시 크기로 자른 이미지와 가시 픽셀 검사 |
| gold, silver | 96×96, 투명 여백 최소 3px, 불투명 픽셀 주색 및 빈도 |
| map02, map03, map05 | 지도별 바닥 오브젝트, 재질색, 트리거 수, 공간 범위, 정점 및 삼각형 예산 |

[Inspect.lean](../tools/Inspect.lean)의 메달과 지도 기준은 공유 자료에서 관찰한 값을 토대로 설정한 예시다. `samples`는 공유 폴더의 PNG 두 개와 OBJ 세 개를 매번 새로 읽는다. 다른 자료 루트는 `samples PATH_TO_WORKSPACES`로 지정한다. 공유 자료 없이도 단위 검사는 실행된다.

- 이미지의 가시 영역은 알파가 0보다 큰 픽셀의 경계다. 주색은 알파가 255인 픽셀 중 가장 빈번한 RGB다. 색 허용차는 각 채널의 오차 한도이며 빈도는 그 주색 자체의 픽셀 수다.
- OBJ는 XYZ 정점과 면을 읽고 오브젝트, 그룹, 재질 전환별로 면을 묶는다. 좌표는 원본 단위의 1/1000로 변환하고 경계는 바깥쪽으로 반올림한다. 삼각형 수는 n각형당 n−2로 추산한다. MTL의 Kd 채널은 0부터 255로 반올림하며 텍스처, 조명, 렌더링은 반영하지 않는다.
- Lean은 판독기가 반환한 측정값에 규칙을 적용한다. 판독기의 정확성, 이미지의 의미, 실제 게임 엔진의 표시 결과는 별도 검증 대상이다.

## 표준 Lean으로 작성하는 게임 규칙

`import Gamelib`과 `open Gamelib`을 사용한다. 규칙은 일반 Lean 구조체와 함수로 작성하며 같은 정의를 실행, 진단, 증명에 사용한다.

| 작업 | 사용하는 타입과 함수 | 적용 예시 |
|---|---|---|
| 판정 | [Decision](../Gamelib/Decision.lean)에 고정 결과는 `onValue`, 입력에 따라 달라지는 결과는 `Clause.mk`로 넣는다. | 리듬 신호, 고양이 관찰 |
| 조건 검사 | [Inspection](../Gamelib/Inspection.lean)에 이름과 조건을 담은 `Check`를 나열한다. `errors`가 실패한 모든 이름을 반환한다. | 캐치 가능 여부, 배송 마감 |
| 복합 전이 | [Route.batch](../Gamelib/Workflow.lean)에 경로 이름, 선택 조건, 실행할 작업 목록을 만드는 함수를 넘긴다. | 선수 복귀, 점령 시간 |
| 우선순위 | [preferBy](../Gamelib/Ranking.lean)에 `ascending`으로 만든 비교 함수를 순서대로 넘긴다. 동률일 때 다음 키를 비교한다. | 배송 경로 선택 |

```lean
import Gamelib
open Gamelib

structure Offer where
  cost : Nat
  arrival : Nat

def eligible (deadline : Nat) : Inspection Offer := [
  ⟨"deadline", fun r => r.arrival ≤ deadline⟩]

def prefer : Offer → Offer → Bool :=
  preferBy [ascending Offer.cost, ascending Offer.arrival]

#guard (eligible 20).errors ⟨3,21⟩ == ["deadline"]
#guard prefer ⟨3,18⟩ ⟨3,20⟩
```

[Genres.lean](../examples/Genres.lean)은 네 작품에서 다음 규칙을 발췌했다. 각 경로는 공유 자료의 작업 폴더 아래 `app/output/gdd/SYSTEM` 기준이다. `lake build Genres`로 검증한다.

| 작품 | 자료 | 형식화한 규칙과 범위 |
|---|---|---|
| 헛박 극장 | 5f72a544a519/performance.md | 120 BPM 첫 응답 한 번, ±0.25박, 누름과 쉼, 직전 키 해제 |
| 라스트 캐치 | d0e68867a756/MATCH.md | 한 선수와 한 투구, 140ms 유효 구간, 소유권 이전과 대기열 첫 선수의 780ms 복귀 |
| 우당탕 물류 주식회사 | 64e225ea4a5c/LOGISTICS.md | 주어진 후보의 통행·용량·마감과 경로 선택, 후보가 없으면 대기 |
| 잿빛 성채 | 97f9e44308c8/match.md | 한 진영의 깃발 4개 연속 300초 보유, 1500초 결전 개방, 구간 최소 보유량에 따른 초기화 |

## glTF, GLB, FBX 측정

[측정기](../tools/rig.py)는 Assimp의 assjson 내보내기를 사용한다. `assimp`가 PATH에 있으면 사용할 수 있다. 이 작업 환경에서는 Ubuntu 26.04 패키지를 `sh tools/setup_assimp.sh`로 `.lake/assimp`에 풀었다. 이 경로를 우선 사용하며 `lake clean`으로 지운 뒤에는 다시 준비해야 한다. 핵심 Lean 라이브러리 빌드에는 Assimp가 필요 없다.

```sh
lake build
python3 -B tools/test_rig.py
python3 -B tools/rig_fixture.py .lake/rig
lake env lean --run tools/Inspect.lean flag .lake/rig/flag.glb
```

- `model`은 면과 정점을, `rig`는 추가로 스킨과 가중치 합을 검사한다. `flag`는 예제 모델에 맞춰 Base와 Tip 본, 1000ms Wave 클립, 0·500·1000ms 위치 키와 값의 변화를 검사한다.
- [RigFacts](../Gamelib/Rig.lean)는 Assimp 변환 결과를 기준으로 한다. 본 부모는 가장 가까운 스킨 본이고 키프레임 시각은 밀리초로 반올림한다. 본 가중치 합 허용 오차는 0.001이다. 형식 변환에 따라 정점 분리, 키 추가와 이름 변경이 발생할 수 있다.
- [테스트](../tools/test_rig.py)는 직접 생성한 두 본 모델을 glTF와 GLB로 저장하고 GLB에서 두 종류의 FBX를 만든다. 원본 파일의 바이트 일치, 보간된 전체 포즈, 실제 화면 품질은 검사하지 않는다.

## 10개 작품 표현력 평가

[평가 보고서](Expressiveness.md)에서 작품별 원문 위치와 [Lean 예제](../examples/Evaluation.lean)의 선언을 대조할 수 있다. 각 작품에서 동작 5개와 정성적 의도 1개를 골랐다. 작품별 규칙은 예제에 두고 여러 작품이 공유할 연산은 다음 모듈에 두었다.

| 분야 | 모듈과 기능 |
|---|---|
| 단위, 물리, 확률, 밸런스 | [Scale](../Gamelib/Scale.lean)에서 단위가 있는 비율, 목표값 접근, 반올림, 기대값과 수치 범위를 다룬다. |
| 시간, 예약, 이벤트 | [Schedule](../Gamelib/Schedule.lean)에서 시간창, 주기, 점유 충돌, 연속 유지와 처리 순서를 다룬다. |
| 공간, AI, 서사 | [Navigation](../Gamelib/Navigation.lean)에서 경로 거리, 자극 선택, 기억, 해금 조건과 상태 전이를 다룬다. |
| 경제, 멀티플레이 | [Exchange](../Gamelib/Exchange.lean)에서 여러 자원의 일괄 정산과 참가자별 동시 제출을 검사한다. |
| 저장, 이벤트, 측정 | [History](../Gamelib/History.lean)에서 백업 선택, 값 고정, 일련번호 발급, 경계 통과, 누적 점유량과 백분위를 다룬다. |
| UX, 콘텐츠 | [Interface](../Gamelib/Interface.lean)에서 작은 조작 영역을 찾고 [Representation](../Gamelib/Representation.lean)에서 에셋 변형을 만든다. |

```sh
lake build
python3 tools/evaluate.py
```

빌드는 원문 없이 실행할 수 있다. 평가 도구는 기본으로 `/shared/a2z-eval-data/outputs/serve/workspaces`를 읽는다. 다른 위치는 `--root PATH`로 지정한다. [평가 항목](../evaluation/cases.tsv)의 인용 행이 달라지면 검사를 중단한다. 변경된 내용을 검토한 뒤 `--refresh`로 해당 행의 지문을 갱신한다.

전체 문서 구조는 `.lake/source-index.jsonl`에 기록하고 [Lean 입력기](../tools/ReadCorpus.lean)로 다시 읽는다. [문서별 행 수와 해시](../evaluation/files.tsv), [수치 범위](../evaluation/tuning.tsv), 평가 보고서를 실행할 때마다 다시 만든다. 원문에 대응하는 선언이 존재하는지는 자동 검사한다. 규칙의 해석과 분류는 사람이 검토한다.

## 폐관 후의 바다

[게임 설계와 검증 범위](Aquarium.md) · [결말 16가지 조합과 단계별 진행](AquariumRoutes.md) · [원문 색인](AquariumIndex.md)

```lean
import Aquarium

#check Aquarium.game_is_completable
#check Aquarium.no_softlock
#check Aquarium.all_assets_defined
#check Aquarium.all_routes_checked
```

`lake build Aquarium`으로 검사한다. [Gamelib.Progress](../Gamelib/Progress.lean)는 유한 상태 집합과 전이, 목표, 순위를 받아 모든 도달 상태에 목표까지 가는 경로가 있는지 검증한다.
