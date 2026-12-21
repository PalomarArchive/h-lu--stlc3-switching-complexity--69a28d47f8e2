#!/usr/bin/env python3
"""Locate every mapped declaration in the authenticated Lean 4.36 proof export.

All file positions are one-based line numbers. The two expression identifiers
are zero-based and refer to shared nodes, not continuous ranges of proof text.
Integrity and location checks do not replace either kernel replay.
"""
import argparse
from array import array
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from inputs import HERE, check
from check_guide import locations, rows
from evidence import DIGEST, printed_names


def targets(log):
    spans, labels = defaultdict(list), defaultdict(list)
    for row in rows(HERE / "passages.tsv"):
        loc = f"{row['source']}:{row['start']}-{row['end']}"
        for n in row["declarations"].split():
            if n != "-":
                spans[n].append(loc)
    for row in rows(HERE / "crosswalk.tsv"):
        n = row["declaration"]
        check(n in spans and row["label"] not in labels[n], "Incorrect crosswalk entry " + n)
        labels[n].append(row["label"])
    decls = locations(HERE / "declarations.tsv")
    kinds = {r["declaration"]: r["kind"] for r in rows(HERE / "declarations.tsv")}
    roots = {r["theorem"]: i for i, r in enumerate(rows(HERE / "roots.tsv"), 2)}
    statements = {}
    for i, s in enumerate(log.read_text().splitlines(), 1):
        if s.startswith("theorem "):
            name, = printed_names(s, "theorem")
            check(name not in statements, "Repeated theorem in Nanoda output " + name)
            statements[name] = i
    check(statements.keys() == roots.keys(), "Mismatched roots and printed statements")
    out = {}
    for n in spans:
        m, a, b, role = decls[n]
        check((role == "principal") == (n in roots), "Inconsistent root for " + n)
        k = {"other": "inductive", "def": "def", "theorem": "thm"}[kinds[n]]
        out[n] = (k, f"{m}:{a}-{b}", " ".join(spans[n]), " ".join(labels[n]) or "-",
                  roots.get(n, "-"), statements.get(n, "-"))
    print(f"{len(spans)} declarations in passages, {sum(map(len, labels.values()))} label links.")
    return out


def scan(stream, wanted):
    digest = sha256()
    names, found = {0: ()}, {}
    expr = array("I")
    pattern = re.compile(rb'"ie":([0-9]+)(?=[,}])')

    def add(i, kind, item):
        n = ".".join(names[item["name"]])
        if n not in wanted:
            return
        check(n not in found and wanted[n][0] == kind, f"Bad declaration {n} at line {i}")
        ty = item["type"]
        check(0 <= ty < len(expr) and expr[ty] < i, "Bad type reference " + n)
        value, line = "-", "-"
        if kind != "inductive":
            value = item["value"]
            check(0 <= value < len(expr) and expr[value] < i, "Bad body reference " + n)
            line = expr[value]
        found[n] = (i, ty, expr[ty], value, line)

    for i, raw in enumerate(stream, 1):
        digest.update(raw)
        # Read node IDs and offsets without retaining or duplicating the full export.
        if b'"ie":' in raw:
            m = pattern.search(raw)
            check(m is not None and int(m[1]) == len(expr), "Nonsequential expression ID")
            expr.append(i)
        elif raw.startswith(b'{"in":'):
            obj = json.loads(raw)
            x = obj.get("str", obj.get("num"))
            names[obj["in"]] = (*names[x["pre"]], x.get("str", str(x.get("i"))))
        elif raw.startswith((b'{"thm":', b'{"def":', b'{"inductive":')):
            (kind, group), = json.loads(raw).items()
            if kind == "inductive":
                for entry in group["types"]:
                    add(i, kind, entry)
            else:
                add(i, kind, group)
    check(digest.hexdigest() == DIGEST, "Wrong uncompressed proof")
    check(wanted.keys() == found.keys(), "Missing mapped declarations " + str(wanted.keys()-found.keys()))
    print(f"Export SHA-256 {DIGEST}")
    print(f"{len(expr)} consecutive expression IDs. All mapped types and bodies point backwards.")
    return found


def render(wanted, entries):
    header = ("declaration", "kind", "export_line", "type_id", "type_line", "value_id",
              "value_line", "roots_line", "nanoda_line", "lean", "tex", "labels")
    data = ["\t".join(header)]
    for n, (kind, loc, spans, labels, root, printed) in wanted.items():
        data.append("\t".join(map(str, (n, kind, *entries[n], root, printed, loc, spans, labels))))
    counts = Counter(meta[0] for meta in wanted.values())
    print(f"Located {counts['thm']} theorem proofs, {counts['def']} definitions and "
          f"{counts['inductive']} inductive types.")
    print(f"{sum(meta[-1] != '-' for meta in wanted.values())} mapped statements have both "
          "a roots.tsv record and a printed Nanoda header.")
    return ("\n".join(data) + "\n").encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--proof", type=Path, help="Plain export, defaults to the compressed archive")
    p.add_argument("--nanoda", type=Path, default=HERE / "nanoda.log")
    p.add_argument("--save", type=Path, help="Write the table to a new file instead of comparing")
    args = p.parse_args()
    wanted = targets(args.nanoda)
    if args.proof:
        with args.proof.open("rb") as inp:
            found = scan(inp, wanted)
    else:
        with subprocess.Popen(["zstd", "-dc", HERE / "all.ndjson.zst"], stdout=subprocess.PIPE) as proc:
            found = scan(proc.stdout, wanted)
            check(proc.wait() == 0, "Could not read archive")
    result = render(wanted, found)
    if args.save:
        with args.save.open("xb") as f:
            f.write(result)
        return
    check(result == (HERE / "terms.tsv").read_bytes(), "Different terms.tsv")
    print("The rebuilt table matches terms.tsv byte for byte.")
    text = (HERE / "VERIFY.md").read_text()
    links = re.findall(r"\[`([^`]+)`\]\(nanoda\.log#L(\d+)\)", text)
    check(len(set(links)) == len(links) == 31, "Changed theorem navigation table")
    for key, line in links:
        check(wanted["Switching." + key][-1] == int(line), "Wrong Nanoda header for " + key)
    print(f"{len(links)} direct theorem links point to the matching Nanoda headers.")


if __name__ == "__main__":
    main()
