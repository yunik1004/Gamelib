# Gamelib

Gamelib은 게임 디자인 규칙을 Lean 4로 명세하고 검증하는 라이브러리다. 프로젝트에서 정의한 상태와 입력 타입으로 판정표를 작성하고, 입력 기록을 재생하거나 도달 가능한 상태에 관한 성질을 증명할 수 있다.

[모듈 안내](docs/Modules.md) · [검증 가이드](docs/Verification.md) · [개발 지침](AGENTS.md)

## 설치

패키지 이름은 `gamelib`, Lean에서 불러오는 모듈 이름은 `Gamelib`이다. [lean-toolchain](lean-toolchain)에 지정된 Lean 4.36.0을 사용한다. [Lake 설정](lakefile.toml)에 외부 패키지 의존성은 없다.

다른 Lean 프로젝트의 `lakefile.toml`에 아래 항목을 추가한다. `path`는 해당 설정 파일에서 Gamelib 저장소까지의 상대 경로다. 두 저장소가 같은 상위 폴더에 있고 Gamelib을 `gdl`에 내려받았다면 다음 설정을 사용한다.

```toml
[[require]]
name = "gamelib"
path = "../gdl"
```

해당 프로젝트에서 `lake update gamelib`과 `lake build Gamelib`을 실행한다. 전체 API는 `import Gamelib`으로, 일정 기능만 필요하면 `import Gamelib.Time.Schedule`로 불러온다.

## 첫 검증

연속된 시간 구간이 경계에서 겹치는지 확인해 보자. `Window`는 시작을 포함하고 종료를 제외한다. 아래 코드를 `Check.lean`에 저장하고 `lake env lean Check.lean`을 실행하면 Lean이 세 조건을 확인한다.

```lean
import Gamelib
open Gamelib

def first : Window := ⟨0, 10, by decide⟩
def second : Window := ⟨10, 20, by decide⟩

#guard !first.active 10
#guard second.active 10
#guard !first.overlap second
```

종료 시점까지 입력을 받으려면 양 끝을 포함하는 [Interval](Gamelib/Time/Spacetime.lean)을 사용한다. [검증 가이드](docs/Verification.md)에서는 구체적인 입력 검사에서 모든 도달 상태에 대한 증명까지 다룬다.

## 패키지 빌드와 테스트

저장소 루트에서 실행한다. `lake build`의 기본 대상은 [Gamelib](Gamelib.lean) 하나다. [GamelibTest](GamelibTest/)의 테스트는 별도로 실행한다.

```sh
lake build
for file in GamelibTest/*.lean; do
  lake env lean "$file" || exit 1
done
```

게임별 명세와 제작 도구는 `gamelib-examples`, 원문 대조와 표현력 평가는 `gamelib-benchmarks`에서 관리한다. 두 저장소는 각각 Gamelib을 의존성으로 사용한다. 이 패키지의 빌드와 테스트에는 두 저장소 모두 필요하지 않다.
