# Gamelib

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

Lean 버전은 [lean-toolchain](lean-toolchain)에 고정했다. 별도의 외부 패키지는 필요하지 않다.

- `lake build Gamelib`은 표준 라이브러리만 빌드한다.
- `lake build Benchmarks`는 표준 라이브러리의 공개 API로 작성한 [기획 사례와 증명](examples/Benchmarks.lean)을 검사한다.
- `lake build`는 [기존 장르별 예제](examples/Samples.lean)까지 함께 검사한다.
- 작업 폴더에 기획서를 작성한 뒤 `lake env lean MyDesign.lean`으로 검사할 수 있다.

## 프로젝트 구성

| 경로 | 내용 |
|---|---|
| [Gamelib/](Gamelib/) | 게임에 공통으로 쓰는 타입, 함수와 정리 |
| [examples/](examples/) | 게임별 규칙, 실행 예제와 검증 |
| [tools/](tools/) | 기획서 생성, 원문 대조와 에셋 검사 |
| [evaluation/](evaluation/) | 평가 항목, 원문 지문과 수치 자료 |
| [docs/](docs/) | 사용법, 생성된 기획서와 평가 보고서 |

## 문서

- [Gamelib 사용 가이드](docs/Guide.md)
- [다녀간 자리](docs/Footprints.md)와 [Lean 명세](examples/Footprints.lean)
- [폐관 후의 바다](docs/Aquarium.md)와 [Lean 명세](examples/Aquarium.lean)
- [10개 작품 표현력 평가](docs/Expressiveness.md)

## 변경 검증

```sh
lake build
python3 -B tools/test_measure.py
python3 -B tools/test_rig.py
```

Lean 빌드는 원문 자료 없이 실행할 수 있다. 파일 검사에는 Pillow와 Assimp가 필요하다. 자세한 설치 방법은 [사용 가이드](docs/Guide.md)에 있다.

[Source.lean](examples/Aquarium/Source.lean)과 [Data.lean](examples/Aquarium/Data.lean)은 빌드에 필요한 생성 파일이라 Git에 포함한다. 공유 자료가 있는 환경에서는 `python3 tools/aquarium.py --check`로 동기화 여부를 확인한다. 빌드 결과, 로컬 도구 설치본과 Python 캐시는 추적하지 않는다.
