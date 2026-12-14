"""Count submitted documents and group SYSTEM files by name."""
import sys
from pathlib import Path
from collections import Counter

root = Path(sys.argv[1] if len(sys.argv)>1 else "/shared/a2z-eval-data/outputs/serve/workspaces")
if not root.is_dir():
    raise SystemExit(f"자료 폴더 없음 {root}")
files = sorted(p.relative_to(root) for kind in ("gdd", "cv")
               for p in root.glob(f"*/app/output/{kind}/**/*.md") if p.is_file())
if not files:
    raise SystemExit("문서 없음")
systems = Counter(p.stem.lower() for p in files if p.parts[3:-1] == ("gdd","SYSTEM"))
groups = {
    "캐릭터·장비·수집": "player entity equipment items collection companion monster bond bond_growth upgrades",
    "서사·추리·관계": "narrative case case_event cases cases_events evidence puzzle quest quests relationship relationship_quest relationships incidents trace",
    "공간·이동·물리": "world arena space rooms course traversal movement flight pipe collision physics exploration terrain_event objects",
    "경기·레이싱·리듬": "match race vehicle garage track pit team season score performance",
    "경제·생활·시간": "calendar time time_schedule schedule economy tax_economy logistics life life_progression livelihood school homestead",
    "AI·환경": "ai bot_practice character_ai schedule_ai ecology enemies threat",
    "전투·전략": "battle combat towers planning",
    "진행·세션": "campaign development journey mission opening play progression run run_state session",
    "UI·연출": "presentation screen ui",
}
used=set()
rows=[]
for group, names in groups.items():
    keys=sorted(set(names.split()) & systems.keys())
    used.update(keys)
    rows.append((group,keys))
rows.append(("기타",sorted(systems.keys()-used)))
count = lambda name: sum(p.name == name for p in files)
out = ["# 공유 자료 문서 집계", "",
       f"제출 폴더 {len(set(p.parts[0] for p in files))}개에서 Markdown {len(files)}개를 찾았다. GAME_DESIGN.md는 {count('GAME_DESIGN.md')}개다.",
       f"gdd/SYSTEM 바로 아래 문서 {sum(systems.values())}개의 파일명을 소문자로 통일하면 {len(systems)}종이다.",
       "같은 작품의 버전과 복사본을 포함한다. 파일명 분류는 내용 검토나 규칙 구현을 뜻하지 않는다.", "",
       "| 분야 | 파일명과 개수 |","|---|---|"]
for group, keys in rows:
    out.append(f"| {group} | " + ", ".join(f"{k} ({systems[k]})" for k in keys)+" |")
out += ["","## 제출 폴더별 색인","","경로 기준은 workspaces 아래 각 폴더의 app/output이다.","",
        "| 폴더 | gdd 문서 | cv 문서 | GAME_DESIGN.md |","|---|---:|---:|---|"]
for key in sorted({p.parts[0] for p in files}):
    subset=[p for p in files if p.parts[0]==key]
    counts=Counter(p.parts[3] for p in subset)
    found="있음" if any(p.name=="GAME_DESIGN.md" for p in subset) else ""
    out.append(f"| {key} | {counts['gdd']} | {counts['cv']} | {found} |")
(Path(__file__).resolve().parents[1]/"docs"/"Inventory.md").write_text("\n".join(out)+"\n")
