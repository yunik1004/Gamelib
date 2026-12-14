"""Index all selected sources and validate reviewed Lean references and tuning rows."""
import argparse
import csv
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "evaluation"
GAMES = {
    "WindowGame": ("aa91d243de48","다녀간 자리"),
    "Link": ("0320a32e5ddb","링크바운드"),
    "Racing": ("3db9119d0fdf","네온 에이펙스"),
    "Rhythm": ("5f72a544a519","헛박 극장"),
    "Strategy": ("97f9e44308c8","잿빛 성채"),
    "Freight": ("64e225ea4a5c","우당탕 물류 주식회사"),
    "School": ("87234e79187b","하루카제 고교 학생회 해결록"),
    "Sport": ("d0e68867a756","라스트 캐치"),
    "Aquarium": ("da36f34d785a","폐관 후의 바다"),
    "Slime": ("aa23a1e9e804","슬라임도 세금을 냅니다"),
}
CLASSES = ["Native","Composed","Custom","Text","Missing"]


def cells(line):
    parts = [""]
    for i,chunk in enumerate(line.strip().removeprefix("|").removesuffix("|").split("`")):
        if i % 2:
            parts[-1] += "`" + chunk + "`"
        else:
            fields = re.split(r"(?<!\\)\|",chunk)
            parts[-1] += fields[0]
            parts.extend(fields[1:])
    return [v.strip(" `") for v in parts]


def scalar(cell):
    match = re.fullmatch(r"([+-]?\d+(?:\.\d+|/[1-9]\d*)?)(마리|개|칸|회|초|%|px)?", cell)
    if not match:
        return None
    return Fraction(match[1]), match[2] or ""


def tuning(header, fields):
    if len(header) != len(fields):
        return None
    h = dict(zip(header,fields))
    raw = [h.get("최소",""), h.get("기본",h.get("기본값","")), h.get("최대","")]
    values = [scalar(v) for v in raw]
    if not all(values):
        return None
    suffixes = {unit for _,unit in values if unit}
    if len(suffixes)>1:
        return None
    unit = h.get("단위") or h.get("단위·형") or next(iter(suffixes),"")
    return [fields[0],unit,*(x for x,_ in values)]


def lean_num(x):
    return f"({x.numerator} / {x.denominator} : Rat)"


def collect(root):
    records, parameters, docs = {}, [], []
    for code,(folder,_) in GAMES.items():
        base = root / folder / "app/output/gdd"
        if not (base / "GAME_DESIGN.md").is_file():
            raise FileNotFoundError(base)
        for path in sorted(base.rglob("*.md")):
            rel = str(path.relative_to(base))
            raw = path.read_bytes()
            lines = raw.decode("utf-8-sig").splitlines()
            header = None
            fence = None
            counts = Counter()
            for idx,line in enumerate(lines):
                text = line.strip()
                if fence and text.startswith(fence):
                    fence = None
                    continue
                if not fence and text.startswith(("```","~~~")):
                    fence = text[:3]
                    header = None
                    continue
                if not text or (not fence and text.startswith("#")):
                    continue
                loc = (code,rel,idx+1)
                kind = "body"
                if not fence and text.startswith("|"):
                    cols = cells(text)
                    if all(re.fullmatch(r":?-{2,}:?",c) for c in cols):
                        continue
                    if idx+1 < len(lines) and re.match(r"^\s*\|\s*:?-{2,}",lines[idx+1]):
                        header = cols
                        continue
                    kind = "row"
                    if header:
                        param = tuning(header,cols)
                        if param:
                            parameters.append((*loc,*param))
                            counts["tuning"] += 1
                else:
                    header = None
                counts[kind] += 1
                records[loc] = (kind, text, header or [], cols if kind == "row" else [])
            docs.append([code,rel,counts["body"],counts["row"],counts["tuning"],sha256(raw).hexdigest()])
    return records,parameters,docs


def evaluate(root, refresh):
    records, params, docs = collect(root)
    with (DATA/"cases.tsv").open() as f:
        cases = list(csv.DictReader(f,delimiter="\t"))
    reviewed = set()
    checks = ["import Evaluation","open Gamelib"]
    signatures = {}
    totals = {g:Counter() for g in GAMES}
    for row in cases:
        game,source,span,label,decl,scope = row.values()
        if label not in CLASSES or not scope or (decl=="-") != (label in ("Text","Missing")):
            raise ValueError(row)
        file = ("SYSTEM/" if source!="GAME_DESIGN" else "")+source+".md"
        locs = []
        for segment in span.split(","):
            edges = list(map(int,segment.split("-")))
            locs.extend((game,file,i) for i in range(edges[0],edges[-1]+1))
        if not locs:
            raise ValueError(row)
        excerpt = "\n".join(records[key][1] for key in locs)
        key = f"{game}/{file}:{span}"
        if key in signatures:
            raise ValueError(key)
        signatures[key] = sha256(excerpt.encode()).hexdigest()
        reviewed.update(locs)
        totals[game][label] += 1
        if decl != "-":
            if not re.fullmatch(r"[A-Za-z0-9_.]+",decl):
                raise ValueError(decl)
            checks.append(f"#check {decl}")
    lock = DATA/"sources.json"
    frozen = json.dumps(signatures,indent=2,sort_keys=True)+"\n"
    if not refresh and lock.read_text()!=frozen:
        raise ValueError("Reviewed source changed. Inspect source lines before refreshing.")
    for g,path,line,key,unit,lo,val,hi in params:
        name = json.dumps(f"{g}/{path}:{line}/{key}", ensure_ascii=False)
        measure = json.dumps(unit, ensure_ascii=False)
        checks.append(f"#guard (Tuning.mk {name} {measure} {lean_num(lo)} {lean_num(val)} {lean_num(hi)}).valid")
    subprocess.run(["lake","build","Evaluation"],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)
    src = ROOT/".lake/evaluation-checks.lean"
    src.write_text("\n".join(checks)+"\n")
    result = subprocess.run(["lake","env","lean",str(src)],cwd=ROOT,capture_output=True,text=True)
    if result.returncode:
        raise RuntimeError(result.stdout+result.stderr)
    if refresh:
        lock.write_text(frozen)
    for name,head,rows in [
        ("files",["game","file","body_lines","table_rows","tuning_rows","sha256"],docs),
        ("tuning",["game","file","line","id","unit","low","initial","high"],params)]:
        with (DATA/(name+".tsv")).open("w",newline="") as f:
            csv.writer(f,delimiter="\t",lineterminator="\n").writerows([head]+rows)
    with (ROOT/".lake/source-index.jsonl").open("w") as f:
        for (g,path,line),(kind,body,headers,fields) in records.items():
            f.write(json.dumps(dict(game=g,path=path,line=line,kind=kind,reviewed=(g,path,line) in reviewed,
                                    text=body,headers=headers,cells=fields),ensure_ascii=False)+"\n")
    result = subprocess.run(["lake","env","lean","--run","tools/ReadCorpus.lean"],
                            cwd=ROOT,capture_output=True,text=True)
    if result.returncode:
        raise RuntimeError(result.stdout+result.stderr)
    rows,prose,unaligned,numeric = map(int,result.stdout.split())
    if rows + unaligned != sum(x[3] for x in docs) or prose != sum(x[2] for x in docs):
        raise ValueError("Corpus row counts differ")
    out = ["# Gamelib 표현력 평가","",
           f"10개 작품의 Markdown {len(docs)}개를 색인했다. 내용 행 {len(records):,}개 중 {len(reviewed)}개 행을 참조한 **{len(cases)}개 평가 항목**을 따로 검토했다. 한 항목은 여러 행을 묶거나 행의 일부만 다룬다.",
           "작품별로 규칙 5개와 정성적 의도 1개를 골랐다. 첫 검토에서 빠졌던 동작 10개는 예제를 추가한 뒤 다시 분류했다. 집계는 전체 기획서의 변환율이 아니다. 검토하지 않은 행은 미평가로 남긴다.","",
           "| 작품 | 문서 | 표 행 | 수치 검사 | "+" | ".join(CLASSES)+" |",
           "|---|"+"---:|"*8]
    sums=Counter()
    for code,(folder,title) in GAMES.items():
        selected=[x for x in docs if x[0]==code]
        sums.update(totals[code])
        numbers=[len(selected),sum(x[3] for x in selected),sum(x[4] for x in selected)]+[totals[code][k] for k in CLASSES]
        out.append("| "+title+" | "+" | ".join(map(str,numbers))+" |")
    out += ["| 합계 | "+" | ".join(map(str,[len(docs),sum(x[3] for x in docs),len(params)]+[sums[k] for k in CLASSES]))+" |","",
        "## 판정 기준","",
        "- Native는 표준 타입, 표준 함수 또는 직접적인 상수 매핑으로 표현한 항목이다.",
        "- Composed는 여러 조건이나 연산을 조합한 항목이다.",
        "- Custom은 작품별 계산이나 전이 절차를 직접 작성한 항목이다.",
        "- Text는 정성적 의도만 기록한 항목이다. Missing은 해당 동작을 구현하지 않은 항목이다.",
        "- 분류는 사람이 수행했다. 도구는 원문 지문과 Lean 선언의 존재를 확인한다. 원문 해석의 정확성까지 자동 판정하지 않는다.","",
        "## 문서 구조 검사","",
        f"[Lean 입력기](../tools/ReadCorpus.lean)가 표 {rows:,}행을 열 이름과 값의 쌍으로 읽었다. 정수·소수 형식 {numeric:,}셀은 수치로 읽었고 본문 {prose:,}행은 문자열로 보존했다. 열을 대응시키지 못한 표 {unaligned:,}행은 원래 셀 순서대로 남겼다. 이 단계는 셀의 의미나 규칙을 추론하지 않는다.","",
        "## 해석 범위","",
        "평가는 표에 적은 동작 단위로 한다. 저장은 상태 값의 갱신으로 모델링한다. 파일 입출력과 실제 플레이 영상은 검사하지 않는다. 링크바운드의 백분위 계산 방식은 원문에 없어 최근접 순위법을 택했다. 헛박 극장의 3회 제한은 실패 후 연습에만 적용된다.","",
        "## 원문 대조","",
        f"기본·최소·최대 열이 있는 표에서 수치로 읽힌 {len(params)}행은 정확한 유리수로 변환해 Lean에서 범위를 확인했다. 이 검사는 행동 명세 평가와 별개다. 머리글과 구분선은 제외하며 본문은 단락 대신 비어 있지 않은 물리적 행을 센다.",
        "원본 경로는 각 작업 폴더의 `app/output/gdd` 아래다. GAME_DESIGN 이외의 파일은 SYSTEM 폴더에 있다. [문서별 색인](../evaluation/files.tsv) · [수치 목록](../evaluation/tuning.tsv) · [평가 근거](../evaluation/cases.tsv) · [실행 예제](../examples/Evaluation.lean)"]
    if unaligned:
        out += ["","### 열 대응 예외","","| 작품 | 파일 | 행 | 헤더 수 | 셀 수 |","|---|---|---:|---:|---:|"]
        for (g,path,n),(kind,_,headers,fields) in records.items():
            if kind == "row" and (not headers or len(headers) != len(fields)):
                out.append(f"| {GAMES[g][1]} | {path} | {n} | {len(headers)} | {len(fields)} |")
    for g,(folder,title) in GAMES.items():
        out+=["",f"### {title} · `{folder}`","","| 원문 | 범위 | 분류 | Lean 선언 |","|---|---|---|---|"]
        for item in cases:
            game,file,span,kind,decl,scope=item.values()
            if g==game:
                out.append(f"| {file}.md L{span} | {scope} | {kind} | `{decl}` |")
    (ROOT/"docs/Expressiveness.md").write_text("\n".join(out)+"\n")
    print("\n".join(out[:17]))


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--root",type=Path,default=Path("/shared/a2z-eval-data/outputs/serve/workspaces"))
    parser.add_argument("--refresh",action="store_true",help="Update fingerprints after reviewing source changes.")
    args=parser.parse_args()
    evaluate(args.root,args.refresh)
