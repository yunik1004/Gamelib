# Gamelib

Gamelib은 Lean 4로 게임 규칙을 작성하고 검증하는 라이브러리다. 프로젝트에서 쓰는 상태와 입력 타입으로 판정표의 빈틈을 찾거나, 진행이 막힌 상태가 없는지 증명할 수 있다.

[모듈 안내](docs/Modules.md) · [검증 가이드](docs/Verification.md) · [개발 지침](AGENTS.md)

## 다른 프로젝트에서 불러오기

[Lean 4.36.0](lean-toolchain)을 사용한다. Gamelib 자체에는 [외부 패키지 의존성](lakefile.toml)이 없다.

프로젝트의 `lakefile.toml`에 아래 항목을 추가한다. `path`는 이 파일을 기준으로 Gamelib 저장소까지의 경로다. 두 프로젝트가 같은 상위 폴더에 있고 Gamelib 폴더 이름이 `gdl`이면 `../gdl`을 쓴다.

```toml
[[require]]
name = "gamelib"
path = "../gdl"
```

프로젝트 루트에서 패키지 이름 `gamelib`으로 의존성을 갱신하고 모듈 이름 `Gamelib`으로 빌드한다.

```sh
lake update gamelib
lake build Gamelib
```

## 시간 구간의 경계 검사

`Window`는 시작 시점을 포함하고 종료 시점을 제외한다. 시각 10에는 두 번째 구간만 활성화된다.

아래 코드를 `Check.lean`에 저장하고 `lake env lean Check.lean`을 실행한다.

```lean
import Gamelib
open Gamelib

def first : Window := ⟨0, 10, by decide⟩
def second : Window := ⟨10, 20, by decide⟩

#guard !first.active 10
#guard second.active 10
#guard !first.overlap second
```

일정 기능만 쓴다면 첫 줄을 `import Gamelib.Time.Schedule`로 바꿔도 된다. 종료 시점까지 입력을 받으려면 양 끝을 포함하는 [Interval](Gamelib/Time/Spacetime.lean)을 쓴다.

## 라이브러리 개발

`lake build`는 [Gamelib](Gamelib.lean)만 빌드한다. 빌드와 [회귀 테스트](GamelibTest/)를 함께 실행하려면 저장소 루트에서 아래 명령을 쓴다.

```sh
sh GamelibTest/run.sh
```

경고나 오류가 발생하면 해당 파일에서 중단한다. 개별 검사와 결과 해석은 [검증 가이드](docs/Verification.md)를 참조한다.

게임별 명세와 제작 도구는 `gamelib-examples`에서, 원문 대조와 표현력 평가는 `gamelib-benchmarks`에서 관리한다. 라이브러리 빌드와 테스트에는 이 저장소만 있으면 된다.
