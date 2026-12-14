# Gamelib

게임 디자인의 조건과 상태 변화, 시간, 공간을 Lean으로 명세하고 검증하는 라이브러리다. Lean 버전은 [lean-toolchain](lean-toolchain)에 고정한다.

## 빌드와 테스트

```sh
lake build
for file in GamelibTest/*.lean; do lake env lean "$file" || exit 1; done
```

기본 빌드 대상은 `Gamelib` 하나다. 이 저장소만으로 빌드와 테스트를 실행할 수 있다.

## 다른 프로젝트에서 사용하기

소비 프로젝트의 `lakefile.toml`에 로컬 의존성을 추가한다. 아래 경로는 이 저장소의 폴더 이름이 `gdl`이고 두 프로젝트가 같은 상위 폴더에 있을 때 적용된다.

```toml
[[require]]
name = "gamelib"
path = "../gdl"
```

소비 프로젝트에서 `lake update`와 `lake build`를 실행한 뒤 Lean 파일에서 `import Gamelib`을 사용한다. 필요한 모듈만 가져오려면 `import Gamelib.Time.Schedule`처럼 경로를 지정한다.

## 모듈 구성

| 모듈 | 범위 |
|---|---|
| [Core](Gamelib/Core/) | 식별자, 단위, 자원, 수치, 이력 |
| [Logic](Gamelib/Logic/) | 조건, 규칙, 우선순위, 명세와 계약 |
| [Space](Gamelib/Space/) | 2D·3D 공간, 탐색과 경로 |
| [Time](Gamelib/Time/) | 시간 구간, 일정과 점유 |
| [Physics](Gamelib/Physics/) | 이동과 충돌 |
| [Interaction](Gamelib/Interaction/) | 입력, 조작과 화면 |
| [Presentation](Gamelib/Presentation/) | 표현, 구성 요소와 연출 |
| [Simulation](Gamelib/Simulation/) | 상태 전이, 실행과 자원 교환 |
| [Verification](Gamelib/Verification/) | 도달 가능성, 배치, 측정값 검증 |
