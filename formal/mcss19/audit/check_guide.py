#!/usr/bin/env python3
"""Check line, page, declaration and documentation links. This checks locations
and integrity, not the mathematical interpretation of a manuscript passage.
Run after inputs.py and dependencies.py for the corresponding PDF and proof checks.
"""
import argparse
from collections import Counter, defaultdict
import csv
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile

sys.dont_write_bytecode = True
import dependencies
from inputs import HERE, FORMAL, INPUT, authenticate, check, labelled, sources
from revision import compare
from numbered import compare_numbered
from smoothing import check_revisions

REPO = FORMAL.parent
ROOT = HERE.parent
PDF = "../../../input-mcss-19p/manuscript.pdf"
NAMES = {"main": "摘要与第 1 节", "coordinates": "第 2、3 节", "sharp": "第 4、5 节",
         "family": "第 6 节", "four": "附录 A", "affine": "附录 B", "low": "附录 C",
         "reproduction": "补充材料说明", "declarations": "声明", "references": "文献"}
KINDS = {"theorem": "定理", "lemma": "引理", "cor": "推论", "prop": "命题",
         "table": "表", "equation": "式"}
SCOPE = {"lean": "证明或定义", "literature": "文献", "text": "文字",
         "resource": "补充包", "numeric": "数值", "mixed": "解析与数值",
         "conditional": "条件推论"}
WORD = chr(96)
LINK = re.compile(r'\[([^\]]+)\]\(([^ )]+)(?: "([^"]+)")?\)')


def rows(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


@lru_cache(None)
def read(path):
    return path.read_text().splitlines()


def locations(path):
    out = {}
    for row in rows(path):
        name, module = row["declaration"], row["module"]
        start, end = int(row["start"]), int(row["end"])
        check(start <= end and name not in out, "Duplicate or incorrect range " + name)
        if start == 0:
            continue
        if not (FORMAL / module).is_file():
            module = "mcss19/" + module
        check(end <= len(read(FORMAL / module)), "Range past source " + name)
        check(row["role"] != "compiler" or row["kind"] != "theorem", "Compiler theorem")
        out[name] = (module, start, end, row["role"])
    return out


def crosswalk(sources, decls):
    labels = {r["label"]: r for r in rows(HERE / "labels.tsv")}
    check({k: (r["kind"], r["source"], int(r["line"])) for k,r in labels.items()}
          == labelled(sources), "Label mismatch")
    links = set()
    for r in rows(HERE / "crosswalk.tsv"):
        key, n = r["label"], r["declaration"]
        check(all(r[f] == val for f,val in labels[key].items()), "Label row mismatch " + key)
        check((key,n) not in links, f"Duplicate {key} and {n}")
        check(decls[n][:3] == (r["module"], int(r["start"]), int(r["end"])), "Bad location " + n)
        links.add((key,n))
    check({k for k,_ in links} == labels.keys(), "Missing numbered entries")
    old = {(r["label"], r["declaration"]) for r in rows(FORMAL / "audit/crosswalk.tsv")}
    check(len(old) == 76 and old <= links, "Lost old mappings")
    for k, r in labels.items():
        if r["kind"] not in {"table","equation"}:
            check(any(key == k and decls[n][3] == "principal" for key,n in links),
                  "No principal root for " + k)
    print(f"{len(labels)} numbered entries, {len(links)} links including all {len(old)} baseline links.")
    return labels, links


def partition(tex, decls, labels, links):
    mapped = rows(HERE / "passages.tsv")
    names, seen = set(), set()
    subjects = defaultdict(list)
    for i, r in enumerate(mapped):
        check(r["scope"] in SCOPE and r["subject"] and "|" not in r["subject"], f"Bad row {i+2}")
        a, b = int(r["start"]), int(r["end"])
        file = r["source"]
        check(file in tex and 1 <= a <= b <= len(tex[file].splitlines()), f"Bad lines in row {i+2}")
        ns = r["declarations"].split()
        check(ns and len(ns) == len(set(ns)), f"Empty or repeated declaration in row {i+2}")
        if ns == ["-"]:
            check(r["scope"] in {"text","literature","resource"}, f"Missing proof in row {i+2}")
        else:
            for n in ns:
                check(n in decls and decls[n][3] != "compiler", "Unlocated declaration " + n)
            names.update(ns)
        for k, d in labels.items():
            if d["source"] == file and a <= int(d["line"]) <= b:
                check(k not in seen and any((k,n) in links for n in ns), "Unlinked label " + k)
                seen.add(k)
                subjects[i].append(d)
    coverage = [(r["source"], line) for r in mapped
                for line in range(int(r["start"]), int(r["end"])+1)]
    expected = [(s, n) for s, body in tex.items() for n in range(1, len(body.splitlines())+1)]
    check(coverage == expected and seen == labels.keys(), "Overlapping or missing source lines")
    check({n for _,n in links} <= names, "Crosswalk points outside the passage index")
    print(f"{len(tex)} files, {len(expected)} source lines, {len(mapped)} disjoint passages, "
          f"{len(names)} different located Lean declarations.")
    print("Passage categories", dict(Counter(r["scope"] for r in mapped)))
    return mapped, subjects


def render(mapped, subjects, decls):
    def cite(n):
        if n == "-":
            return "—"
        m, start, _, _ = decls[n]
        text = WORD + n.removeprefix("Switching.") + WORD
        return f"[{text}](../../{m}#L{start})"

    def label(r):
        s = KINDS[r["kind"]] + " " + r["number"]
        p = r["pdf_page"]
        return f"[{s}，第 {p} 页]({PDF}#page={p})"

    lines = [
        "# 19 页稿逐段索引", "",
        "行号对应[作者定稿源码包](../../../input-mcss-19p/manuscript-source.zip)中的原文件。"
        "每个编号链接到正文首次出现的位置。声明链接省略共同的命名空间 " + WORD + "Switching." + WORD + "。"
        "量词和证明差异见[逐条对照](PAPER.md)，全部编号关联见[交叉表](crosswalk.tsv)。", "",
        "“证明或定义”列出相关的 Lean 入口。一行可包括解释性文字，"
        "部分推导采用等价的直接证明。“文献”中的链接仅指本地独立处理的部分。"
        "“条件推论”保留外稿的前提。“补充包”“数值”“解析与数值”按[算例核对](SAMPLES.md)区分。"
        "“文字”含版式、声明等。", "",
    ]
    last = None
    for i, r in enumerate(mapped):
        file = r["source"]
        if file != last:
            lines.extend(["## " + NAMES[Path(file).stem] + "　" + WORD + file + WORD, "",
                          "| 源码行 | 范围 | 本段内容 | Lean 位置 |", "|---|---|---|---|"])
            last = file
        where = r["start"]
        if r["end"] != where:
            where += "–" + r["end"]
        where += "".join("<br>" + label(d) for d in subjects[i])
        refs = "<br>".join(cite(n) for n in r["declarations"].split())
        lines.append(f'| {where} | {SCOPE[r["scope"]]} | {r["subject"]} | {refs} |')
        if i+1 == len(mapped) or mapped[i+1]["source"] != file:
            lines.append("")
    return "\n".join(lines).encode()


def markdown(file, decls, records=HERE):
    n = lean = statements = 0
    columns = 0
    fenced = False
    for i, line in enumerate(read(file), 1):
        if line.startswith(WORD*3):
            fenced = not fenced
            continue
        if fenced:
            continue
        # Shell variables in inline commands have a single dollar sign.
        prose = re.sub(WORD + "[^" + WORD + "]*" + WORD, "", line)
        check(line.count(WORD) % 2 == prose.count("$") % 2 == 0,
              f"Unbalanced inline expression in {file.name}:{i}")
        if line.startswith("|"):
            check(line.endswith("|") and columns in {0, line.count("|")},
                  f"Unequal cell count in {file.name}:{i}")
            columns = line.count("|")
        else:
            columns = 0
    check(not fenced, "Unclosed code fence in " + file.name)
    for text, url, title in LINK.findall(file.read_text()):
        if url.startswith("https://"):
            continue
        target, _, anchor = url.partition("#")
        path = (file.parent / target).resolve()
        # A fresh run writes its logs outside the archive. Validate those links
        # against the new evidence as soon as the corresponding logs exist.
        if path.parent == HERE and path.suffix == ".log" and (records / path.name).is_file():
            path = (records / path.name).resolve()
        check(path.is_relative_to(REPO) and path.is_file(), f"Broken link {url} in {file.name}")
        n += 1
        if not anchor:
            continue
        if path.suffix == ".pdf":
            check(path.name == "manuscript.pdf" and re.fullmatch(r"page=(?:[1-9]|1[0-9])", anchor),
                  f"Bad PDF page {url}")
            continue
        check(re.fullmatch(r"L[1-9]\d*", anchor), "Unexpected anchor " + url)
        line = int(anchor[1:])
        check(line <= len(read(path)), "Bad line " + url)
        if path.suffix == ".lean" and path.parent in {ROOT, FORMAL}:
            name = title or "Switching." + text.strip(WORD)
            check(decls[name][:2] == (str(path.relative_to(FORMAL)), line), "Mismatched name " + url)
            lean += 1
        if path.name == "Statements.lean":
            check(read(path)[line-1].startswith(("#guard_expr ", "#check ")),
                  "Expected a statement check at " + url)
            statements += 1
    print(f"{file.name}: {n} verified relative links including {lean} checked declaration "
          f"locations and {statements} statement checks.")


def samples():
    # Reuse the baseline decoder for the exact decimal and physical-bound rows.
    # Supply it with the current ESM table and the new explanatory document.
    spec = spec_from_file_location("old_guide", FORMAL / "audit/check_guide.py")
    baseline = module_from_spec(spec)
    spec.loader.exec_module(baseline)
    with ZipFile(INPUT / "ESM_1.zip") as z:
        latest = z.read("ESM_1/verification/affine-samples.txt").decode().splitlines()
        for old, new in [("lean.txt","resource-build.log"), ("replay.txt","resource-replay.log")]:
            check(z.read("ESM_1/verification/"+old) == (HERE/new).read_bytes(),
                  "Different packaged record " + old)
    package_rows = REPO / "verification/affine-samples.txt"
    def read_current(path):
        if path == package_rows:
            return latest
        if path == baseline.here / "SAMPLES.md":
            return read(HERE / "SAMPLES.md")
        return read(path)
    baseline.read = read_current
    baseline.sample_numbers()
    log = read(HERE / "columns.log")
    vals = [s.split() for s in log if s.startswith(("aff ", "quad "))]
    check(len(vals) == 26 and Counter(t[0] for t in vals) == {"aff":12, "quad":14},
          "Different sample counts")
    check(sum(t[5].startswith("optimal_ref=-") for t in vals) == 13, "Wrong reference signs")
    print("Both archived resource logs and all 26 signed-column rows checked.")


def mathlib(decls, path):
    refs = rows(HERE / "mathlib.tsv")
    check([(r["owner"].removeprefix("Switching."), r["library"]) for r in refs]
          == list(dependencies.MATHLIB_REFERENCES), "Different library references")
    pin = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
    check(f'rev = "{pin}"' in read(FORMAL / "lakefile.toml"), "Mathlib pin mismatch")
    for r in refs:
        leaf = r["library"].split(".")[-1]
        check(r["owner"] in decls and re.fullmatch(r"Mathlib/[A-Za-z0-9_/]+\.lean",r["file"]),
              f"Bad Mathlib location {r}")
        if path:
            pos = int(r["line"])
            line = read(path / r["file"])[pos-1]
            check(re.search(r"\b(?:theorem|lemma|def) (?:[\w.]+\.)?" + re.escape(leaf) + r"(?=\s|$)",
                            line), f"Missing {r['library']} in {line}")
    print(f"{len(refs)} pinned direct library links" + (" with local source lines." if path else "."))


def roots(decls):
    table = rows(HERE / "roots.tsv")
    ns = json.loads((ROOT / "nanoda.json").read_text())
    names = {r["theorem"] for r in table}
    check(len(ns["pp_declars"]) == len(names) == len(table) and names == set(ns["pp_declars"])
          == {n for n in decls if decls[n][3]=="principal"}, "Different proof root list")
    specs = set(dependencies.base.requirements()) | set(dependencies.cases())
    check(specs == {r["theorem"] for r in table if r["dependency_test"] == "passed"},
          "Different dependency test table")
    print(f"{len(names)} principal roots in all indices, {len(specs)} dependency cases.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, help="Also read the pinned Mathlib sources")
    p.add_argument("--records", type=Path, default=HERE, help="Fresh audit log directory")
    p.add_argument("--save-index", type=Path, help="Only regenerate the index to a new path")
    args = p.parse_args()
    authenticate()
    tex = sources()
    check(compare() == (HERE / "changes.tsv").read_bytes(), "Manuscript changes differ")
    check(compare_numbered(tex) == (HERE / "numbered.tsv").read_bytes(), "Changed numbered.tsv")
    check_revisions()
    decls = locations(HERE / "declarations.tsv")
    labels, links = crosswalk(tex, decls)
    mapped, subjects = partition(tex, decls, labels, links)
    mathlib(decls, args.mathlib)
    roots(decls)
    index = render(mapped, subjects, decls)
    if args.save_index:
        with args.save_index.open("xb") as f:
            f.write(index)
        return
    check(index == (HERE / "INDEX.md").read_bytes(), "Different index")
    for file in [ROOT / "README.md", *(HERE / n for n in
                   ["PAPER.md", "INDEX.md", "SAMPLES.md", "VERIFY.md"])]:
        markdown(file, decls, args.records.resolve())
    samples()
    print("Index matches passages.tsv, labels.tsv and declarations.tsv.")


if __name__ == "__main__":
    main()
