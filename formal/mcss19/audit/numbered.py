#!/usr/bin/env python3
"""Compare every labeled environment, with the old unlabeled array as a special case.
The line comparison in revision.py also checks the surrounding definitions and proofs.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from pathlib import Path
import re

from inputs import FORMAL, HERE, authenticate, check, digests, sha, sources


def labels(path):
    result = {}
    with path.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            tag = row["label"]
            spec = tuple(row[k] for k in ("kind", "number", "pdf_page", "source", "line"))
            check(result.setdefault(tag, spec) == spec, "Inconsistent label " + tag)
    return result


def region(text, kind, line, tag):
    lines = text.splitlines(keepends=True)
    start = line-1
    check(r"\label{" + tag + "}" in lines[start], "Wrong starting line " + tag)
    begin, end = r"\begin{" + kind + "}", r"\end{" + kind + "}"
    while start >= 0 and begin not in lines[start]:
        start -= 1
    check(start >= 0 and (start == line-1 or kind == "table"), "Missing start " + tag)
    stop = next(i+1 for i in range(line-1, len(lines)) if end in lines[i])
    return start+1, stop, "".join(lines[start:stop])


def table(text, current):
    # The two numerical rows have changed columns and line breaks. Keep p, m, j,
    # gamma and the two constants, including the signs, radicals and exponents.
    tail = text.split(r"\hline", 2)[-1] if current else text.split(r"\hline", 1)[1]
    tail = tail.split(r"\end{", 1)[0].split(r"\hline", 1)[0]
    tail = "".join(tail.split()).replace("$", "")
    rows = [r.split("&") for r in tail.split("\\\\") if r]
    check(len(rows) == 2, "Expected two rows in the constants table")
    if current:
        check([r[0] for r in rows] == [r"\bang", r"\pc"], "Changed class order")
        rows = [r[1:] for r in rows]
    else:
        check(rows[1][0] == "{[0,1]}", "Changed interval coding")
        rows[1][0] = "[0,1]"
    check([r[0] for r in rows] == [r"\{0,1\}", "[0,1]"] and all(len(r) == 6 for r in rows),
          "Unexpected alphabets or columns")
    return rows


def parameters(text, current):
    data = []
    for label in ("eq:aff", "eq:pair"):
        row, = [s.strip() for s in text.splitlines() if r"\eqref{" + label + "}" in s]
        if current:
            data.append(row.split("&")[0].strip("()").split(r",\,"))
        else:
            data.append(row.rstrip("\\. ").split("&")[1:])
    check(all(len(values) == 5 for values in data), "Expected two sets of five parameters")
    return data


def compare_numbered(tex):
    repo = FORMAL.parent
    before = labels(FORMAL / "audit/crosswalk.tsv")
    after = labels(HERE / "labels.tsv")
    check(len(before) == 30 and after.keys() - before.keys() == {"prop:plane", "tab:constants"}
          and before.keys() <= after.keys(), "Unexpected added or missing labels")
    old = {}
    pinned = digests((repo / "SHA256SUMS").read_text())
    for _,_,_,name,_ in before.values():
        if name not in old:
            raw = (repo / name).read_bytes()
            check(sha(raw) == pinned[name], "Changed old source " + name)
            old[name] = raw.decode()
    def macros(s):
        return [line for line in s.splitlines() if line.startswith(r"\newcommand")]
    check(len(macros(old["main.tex"])) == 13 and macros(old["main.tex"]) == macros(tex["main.tex"]),
          "Changed mathematical macros")
    out = ["label\tkind\tnumber\tsource\told_page\told_start\told_end\tnew_page\tnew_start"
           "\tnew_end\tcomparison\told_sha256\tnew_sha256"]
    counts = Counter()
    for tag,(kind,num,page,file,line) in after.items():
        a,b,y = region(tex[file], kind, int(line), tag)
        if tag == "prop:plane":
            p = i = j = "-"
            x = ""
            result = "new"
        elif tag == "tab:constants":
            p = before["thm:sharp"][2]
            lines = old[file].splitlines(keepends=True)
            i, = [n for n,s in enumerate(lines,1) if s.startswith(r"\begin{array}")]
            j, = [n for n,s in enumerate(lines,1) if s.startswith(r"\end{array}")]
            x = "".join(lines[i-1:j])
            check(table(x, False) == table(y, True), "Different constants or control classes")
            result = "relocated_table"
        else:
            k,n,p,f,l = before[tag]
            check((k,n,f) == (kind,num,file), "Renumbered or moved " + tag)
            i,j,x = region(old[f], k, int(l), tag)
            if tag in {"eq:tent", "eq:mesh", "eq:attain", "eq:node"}:
                check("L" in x and x.replace("L", "L_0") == y, "Changed beyond L_0 at " + tag)
                result = "reference_length"
            elif tag == "eq:data":
                check(parameters(x, False) == parameters(y, True), "Changed normal parameters")
                result = "same_parameters"
            elif tag == "thm:orders":
                expected = x.replace("Each pair is STLC.", "Each pair is STLC using just its two fields.")
                expected = expected.replace(r"a ball of radius $c_0T^9$.", r"$B(0,c_0T^9)$ for some $c_0>0$.")
                check(expected == y, "Unexpected text in Theorem 1.1")
                result = "clarified"
            elif tag == "thm:sharp":
                prefix = r"For each pair and each class, $N_*(T)\sim\Cstar T^{-\gamma}$"
                anchor = r"If $N=N(T)$"
                check(prefix in x and prefix in y and anchor in x and anchor in y and
                      x[x.index(anchor):] == y[y.index(anchor):] and
                      r"$T\downarrow0$" in y and r"\ref{tab:constants}" in y,
                      "Unexpected asymptotic, parameter or axis conclusion")
                result = "explicit_limit"
            else:
                check(x == y, "Changed labeled environment " + tag)
                result = "identical"
        counts[result] += 1
        out.append("\t".join(map(str, (tag,kind,num,file,p,i,j,page,a,b,result,
                                      sha(x.encode()) if x else "-",sha(y.encode())))))
    check(len(out) == 33 and counts["identical"] == 23, "Unexpected comparison totals")
    print("All 32 environments compared. 23 unchanged, four L to L_0, two theorem edits, "
          "one reformatted parameter list, one relocated table, one new proposition.")
    print("All 13 macros, both rows of Table 1 and ten normal parameters agree.")
    return ("\n".join(out)+"\n").encode()


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, help="Write to a new file")
    args = parser.parse_args()
    authenticate()
    result = compare_numbered(sources())
    if args.save:
        with args.save.open("xb") as f:
            f.write(result)
    else:
        check(result == (HERE / "numbered.tsv").read_bytes(), "Changed numbered.tsv")
        print("numbered.tsv matches both versions.")
