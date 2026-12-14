# 검증 가이드

[README](../README.md) · [모듈 안내](Modules.md)

각 코드 블록은 독립된 Lean 파일이다. 패키지를 빌드한 뒤 한 블록을 `Check.lean`에 복사하고 `lake env lean Check.lean`을 실행하면 된다.

## 1. 판정 경계에서 빠지거나 겹치는 조건 찾기

[Decision](../Gamelib/Logic/Decision.lean)은 위에서부터 처음 일치하는 행을 선택한다. 정상적인 결과가 반환되어도 여러 조건이 동시에 참일 수 있다. 아래 판정표에서 입력 10은 두 행에 모두 해당한다.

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

`Audit.unique`는 입력 표본에서 누락과 중첩이 없고 행 이름이 중복되지 않는지 확인한다. 한 번도 선택되지 않은 행은 `unused`로 따로 확인한다. 위 검사는 세 입력만 다룬다.

## 2. 실패한 전이 찾기

[System.monitor](../Gamelib/Logic/Contract.lean)는 초기 상태부터 입력을 순서대로 실행한다. 한 번에 2까지만 증가해야 한다는 계약을 두고 세 번째 입력에서 위반을 재현할 수 있다.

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

실패 위치는 1부터 센다. 전이 자체가 거부된 경우 `outcome`은 `none`이고 위반 목록은 비어 있다. 전이가 실행됐지만 계약을 어긴 경우에는 `outcome`에 결과가 있고 `violations`에 실패한 계약 이름이 들어 있다.

하나의 기록을 넘어 모든 도달 상태에서 조건을 보장하려면 [System.invariant](../Gamelib/Simulation/Dynamics.lean)를 사용한다. 초기 상태가 조건을 만족하고, 조건을 만족하는 상태에서 성공한 모든 전이가 그 조건을 보존함을 증명한다.

## 3. 진행이 막히지 않는다는 증명

[Progress](../Gamelib/Verification/Progress.lean)는 유한한 상태 목록, 후속 상태 함수, 목표 판정과 자연수 순위를 받는다. 목표가 아닌 상태마다 순위가 더 작은 후속 상태가 하나 이상 있고, 모든 후속 상태가 목록 안에 있어야 한다.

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

`canFinish`는 2에서 도달할 수 있는 모든 상태에서 0으로 가는 유한 경로가 존재한다는 뜻이다. 현재 상태에 계속 머무르는 선택도 허용하므로 모든 실행이 종료된다고 결론 내릴 수는 없다.

`faults`에 상태가 나오면 다음을 확인한다.

1. 후속 상태가 `states`에서 빠졌는지 확인한다. 시작점에서 도달하지 못하는 상태도 목록에 넣었다면 검사 대상이다.
2. 목표 판정과 전이 정의를 확인한다. 목표로 가는 길이 있어도 순위를 잘못 정하면 검사에 실패한다.
3. 순위를 직접 정하기 어렵다면 [progressTo](../Gamelib/Verification/Allocation.lean)로 목표에서 거꾸로 경로를 따라 순위를 구성하고 다시 검사한다.

## 증명의 범위 기록하기

어떤 입력과 상태를 모델에 포함했는지, 외부에서 받은 값에 어떤 가정을 두었는지 함께 적는다. 예를 들어 추격 성공을 한 번의 전이로 처리하면 그 이후의 진행은 검증할 수 있다. 실제 이동 속도와 충돌 조건으로 추격을 통과할 수 있는지는 그 조건을 모델에 추가해야 검증할 수 있다.
