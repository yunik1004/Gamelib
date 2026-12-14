# Gamelib 표현력 평가

10개 작품의 Markdown 135개를 색인했다. 내용 행 20,439개 중 133개 행을 참조한 **60개 평가 항목**을 따로 검토했다. 한 항목은 여러 행을 묶거나 행의 일부만 다룬다.
작품별로 규칙 5개와 정성적 의도 1개를 골랐다. 첫 검토에서 빠졌던 동작 10개는 예제를 추가한 뒤 다시 분류했다. 집계는 전체 기획서의 변환율이 아니다. 검토하지 않은 행은 미평가로 남긴다.

| 작품 | 문서 | 표 행 | 수치 검사 | Native | Composed | Custom | Text | Missing |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 다녀간 자리 | 1 | 340 | 0 | 3 | 1 | 1 | 1 | 0 |
| 링크바운드 | 12 | 3058 | 6 | 3 | 2 | 0 | 1 | 0 |
| 네온 에이펙스 | 14 | 1233 | 25 | 1 | 1 | 3 | 1 | 0 |
| 헛박 극장 | 14 | 1019 | 10 | 1 | 3 | 1 | 1 | 0 |
| 잿빛 성채 | 11 | 1010 | 6 | 1 | 4 | 0 | 1 | 0 |
| 우당탕 물류 주식회사 | 22 | 1414 | 5 | 2 | 3 | 0 | 1 | 0 |
| 하루카제 고교 학생회 해결록 | 22 | 4632 | 0 | 2 | 3 | 0 | 1 | 0 |
| 라스트 캐치 | 13 | 1654 | 5 | 1 | 4 | 0 | 1 | 0 |
| 폐관 후의 바다 | 12 | 1386 | 0 | 2 | 3 | 0 | 1 | 0 |
| 슬라임도 세금을 냅니다 | 14 | 2295 | 27 | 3 | 1 | 1 | 1 | 0 |
| 합계 | 135 | 18041 | 84 | 19 | 25 | 6 | 10 | 0 |

## 판정 기준

- Native는 표준 타입, 표준 함수 또는 직접적인 상수 매핑으로 표현한 항목이다.
- Composed는 여러 조건이나 연산을 조합한 항목이다.
- Custom은 작품별 계산이나 전이 절차를 직접 작성한 항목이다.
- Text는 정성적 의도만 기록한 항목이다. Missing은 해당 동작을 구현하지 않은 항목이다.
- 분류는 사람이 수행했다. 도구는 원문 지문과 Lean 선언의 존재를 확인한다. 원문 해석의 정확성까지 자동 판정하지 않는다.

## 문서 구조 검사

[Lean 입력기](../tools/ReadCorpus.lean)가 표 18,035행을 열 이름과 값의 쌍으로 읽었다. 정수·소수 형식 3,827셀은 수치로 읽었고 본문 2,398행은 문자열로 보존했다. 열을 대응시키지 못한 표 6행은 원래 셀 순서대로 남겼다. 이 단계는 셀의 의미나 규칙을 추론하지 않는다.

## 해석 범위

평가는 표에 적은 동작 단위로 한다. 저장은 상태 값의 갱신으로 모델링한다. 파일 입출력과 실제 플레이 영상은 검사하지 않는다. 링크바운드의 백분위 계산 방식은 원문에 없어 최근접 순위법을 택했다. 헛박 극장의 3회 제한은 실패 후 연습에만 적용된다.

## 원문 대조

기본·최소·최대 열이 있는 표에서 수치로 읽힌 84행은 정확한 유리수로 변환해 Lean에서 범위를 확인했다. 이 검사는 행동 명세 평가와 별개다. 머리글과 구분선은 제외하며 본문은 단락 대신 비어 있지 않은 물리적 행을 센다.
원본 경로는 각 작업 폴더의 `app/output/gdd` 아래다. GAME_DESIGN 이외의 파일은 SYSTEM 폴더에 있다. [문서별 색인](../evaluation/files.tsv) · [수치 목록](../evaluation/tuning.tsv) · [평가 근거](../evaluation/cases.tsv) · [실행 예제](../examples/Evaluation.lean)

### 열 대응 예외

| 작품 | 파일 | 행 | 헤더 수 | 셀 수 |
|---|---|---:|---:|---:|
| 링크바운드 | RESOURCE/visual.md | 87 | 0 | 8 |
| 링크바운드 | RESOURCE/visual.md | 88 | 0 | 8 |
| 우당탕 물류 주식회사 | SYSTEM/CAMPAIGN.md | 59 | 6 | 4 |
| 하루카제 고교 학생회 해결록 | RESOURCE/visual.md | 108 | 7 | 8 |
| 하루카제 고교 학생회 해결록 | RESOURCE/visual.md | 109 | 7 | 8 |
| 하루카제 고교 학생회 해결록 | SYSTEM/case.md | 32 | 3 | 4 |

### 다녀간 자리 · `aa91d243de48`

| 원문 | 범위 | 분류 | Lean 선언 |
|---|---|---|---|
| GAME_DESIGN.md L136-139 | 날씨별 정답 물건 | Native | `Footprints.correct` |
| GAME_DESIGN.md L200-203 | 거리와 물건에 따른 판정 유일성 | Composed | `Footprints.exactlyOne` |
| GAME_DESIGN.md L333-337 | 날짜 잠금과 결과 지급 | Custom | `Footprints.launch` |
| GAME_DESIGN.md L862 | 48px 최소 클릭 영역을 준비와 기록장에 적용 | Native | `Evaluation.WindowGame.targetMinimum` |
| GAME_DESIGN.md L21 | 몸과 흔적으로 긴장을 읽는 경험 | Text | `-` |
| GAME_DESIGN.md L338 | 유효한 원본 우선, 백업 복구 또는 실패 반환 | Native | `Evaluation.WindowGame.restore` |

### 링크바운드 · `0320a32e5ddb`

| 원문 | 범위 | 분류 | Lean 선언 |
|---|---|---|---|
| combat.md L11-14 | 최대 HP 비율 피해 올림 | Composed | `Evaluation.Link.amount` |
| combat.md L18 | 파티 4마리 상한 | Native | `Evaluation.Link.roster` |
| combat.md L19 | 상대 3마리 상한 | Native | `Evaluation.Link.roster` |
| combat.md L20-21 | 아이템과 공명 용량 | Native | `Evaluation.Link.roster` |
| combat.md L5 | 두 행동을 조합하는 긴장감 | Text | `-` |
| combat.md L31 | 24명 × 30회 시간 판정, 90백분위는 최근접 순위법 | Composed | `Evaluation.Link.acceptRound` |

### 네온 에이펙스 · `3db9119d0fdf`

| 원문 | 범위 | 분류 | Lean 선언 |
|---|---|---|---|
| race.md L13-18 | 가속·감속과 속도 한도 | Composed | `Evaluation.Racing.velocity` |
| race.md L46-49 | 동시 입력 우선순위 및 전후진 전환 | Custom | `Evaluation.Racing.velocity` |
| race.md L24 | 최대 속도 배수 | Native | `Evaluation.Racing.boost` |
| race.md L28-29 | 충돌 직후 속도와 가속 유지 시 복귀 보간 | Custom | `Evaluation.Racing.recovery` |
| race.md L5 | 코너의 위험과 드리프트 선택 | Text | `-` |
| race.md L21,53 | 단위 방향 벡터 입력에서 전후 속도와 바깥 방향 속도 합성 | Custom | `Evaluation.Racing.drift` |

### 헛박 극장 · `5f72a544a519`

| 원문 | 범위 | 분류 | Lean 선언 |
|---|---|---|---|
| performance.md L13 | 기본 반폭 0.25박을 시간으로 변환 | Composed | `Evaluation.Rhythm.halfWindow` |
| performance.md L51-56 | 120 BPM 한 신호의 입력과 쉼 | Composed | `Genres.Rhythm.grading` |
| performance.md L233 | 동시 프레임에서 판정 우선 | Native | `Evaluation.Rhythm.ordered` |
| performance.md L20-22 | 대사 길이별 표시 시간과 상한 | Composed | `Evaluation.Rhythm.captionSeconds` |
| performance.md L5 | 시각 연출이 청각 판단을 방해하는 재미 | Text | `-` |
| performance.md L15,195-199,258 | 실패 후 연습에서 구절별 최대 3회, 다음 구절 또는 기존 결과로 이동 | Custom | `Evaluation.Rhythm.practiceStep` |

### 잿빛 성채 · `97f9e44308c8`

| 원문 | 범위 | 분류 | Lean 선언 |
|---|---|---|---|
| match.md L37 | 구간 최소 점유량으로 연속 시간 계산 | Native | `Genres.Strategy.flags` |
| match.md L17-19 | 결전 개방과 연속 보유 목표의 결합 | Composed | `Genres.Strategy.flags` |
| match.md L54-60 | 승패 판정 우선순위 | Composed | `Evaluation.Strategy.result` |
| match.md L64-65 | 두 모드의 제한시간 동률 해소 | Composed | `Evaluation.Strategy.tiebreak` |
| match.md L3 | 결전 전 위험을 감수하는 경험 | Text | `-` |
| match.md L67 | 중립과 경합을 none으로 받은 구간별 점유초 | Composed | `Evaluation.Strategy.flagSeconds` |

### 우당탕 물류 주식회사 · `64e225ea4a5c`

| 원문 | 범위 | 분류 | Lean 선언 |
|---|---|---|---|
| LOGISTICS.md L13 | 도착 시각과 마감 비교 | Native | `Genres.Freight.eligible` |
| LOGISTICS.md L14 | 최초 병목과 동시 병목 처리 | Composed | `Evaluation.Freight.bottleneck` |
| LOGISTICS.md L146 | 후보 중 비용·도착·경유·ID 순 선택 | Composed | `Genres.Freight.assign` |
| LOGISTICS.md L147 | 전부 늦으면 미배정 상태 반환 | Composed | `Genres.Freight.assign` |
| LOGISTICS.md L3 | 망을 정리하면서 느끼는 통제감 | Text | `-` |
| LOGISTICS.md L11 | 종류별로 나누지 않고 범주별로 일련번호 증가, 삭제와 독립 | Native | `Evaluation.Freight.allocate` |

### 하루카제 고교 학생회 해결록 · `87234e79187b`

| 원문 | 범위 | 분류 | Lean 선언 |
|---|---|---|---|
| time.md L9-14 | 주·장·블록 주기와 경계 | Composed | `Evaluation.School.chapter` |
| time.md L15 | 주간 의무 비용 차감 | Native | `Evaluation.School.freeBlocks` |
| relationship.md L41-44 | 직접 사건별 신뢰 변화 부호 | Native | `Evaluation.School.delta` |
| relationship.md L69 | 같은 축의 상쇄와 최대 한 단계 이동 | Composed | `Evaluation.School.trust` |
| relationship.md L3 | 도움의 방식에 따른 관계의 의미 | Text | `-` |
| relationship.md L70 | 직접 당사자를 제외한 목격자 필터 | Composed | `Evaluation.School.witness` |

### 라스트 캐치 · `d0e68867a756`

| 원문 | 범위 | 분류 | Lean 선언 |
|---|---|---|---|
| MATCH.md L26 | 140ms 입력 경계 | Native | `Evaluation.Sport.catchTime` |
| MATCH.md L95-96 | 단일 투구의 범위와 타이밍 조건 | Composed | `Genres.Sport.catch_iff` |
| MATCH.md L27 | 복귀 대기열 맨 앞 선수의 780ms 만료 시각 | Composed | `Genres.Sport.catchFlow` |
| MATCH.md L124-127 | 동률 순서와 소유권 비교, 중립 소유는 입력에서 해소 | Composed | `Evaluation.Sport.winner` |
| MATCH.md L5 | 한 공의 소유가 만드는 위험 | Text | `-` |
| MATCH.md L16-17,52-53 | 180ms 초과와 1250ms 도달 이벤트 | Composed | `Evaluation.Sport.chargeEvents` |

### 폐관 후의 바다 · `da36f34d785a`

| 원문 | 범위 | 분류 | Lean 선언 |
|---|---|---|---|
| PUZZLE.md L9-12 | 퍼즐 네 상태와 중단 복귀 | Native | `Evaluation.Aquarium.puzzle` |
| PUZZLE.md L12 | 완료 후 재진입 불가 | Composed | `Evaluation.Aquarium.noRepeat` |
| PUZZLE.md L127 | 열쇠고리·두 단서·동쪽 벽 선택 조건 | Native | `Evaluation.Aquarium.lobby` |
| PUZZLE.md L148 | 미충족 시 해결 입력 거부 | Composed | `Evaluation.Aquarium.act` |
| PUZZLE.md L3 | 관찰을 통해 공간의 모순을 깨닫는 경험 | Text | `-` |
| PUZZLE.md L154 | 완료 전이와 앵커 저장 목록 갱신, 디스크 저장은 제외 | Composed | `Evaluation.Aquarium.checkpoint` |

### 슬라임도 세금을 냅니다 · `aa23a1e9e804`

| 원문 | 범위 | 분류 | Lean 선언 |
|---|---|---|---|
| ECONOMY.md L11 | 4500초 징세 간격 | Native | `Evaluation.Slime.cycle` |
| ECONOMY.md L28-36 | 비감면 세액과 9회차 이후 배수 | Custom | `Evaluation.Slime.baseTax` |
| ECONOMY.md L57-59 | 공동 비축 우선 차감과 개인 계정 부족 | Composed | `Evaluation.Slime.pay` |
| ECOLOGY.md L23 | 최단 바닥 경로와 소음원 ID 우선순위 | Native | `Gamelib.perceive` |
| ECONOMY.md L5 | 마나를 지금 쓸지 비축할지의 압박 | Text | `-` |
| ECONOMY.md L60 | 최초 체납 손실 스냅샷 고정 | Native | `Evaluation.Slime.fixedLoss` |
