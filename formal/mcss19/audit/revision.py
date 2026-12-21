#!/usr/bin/env python3
"""Deterministic old-to-new line inventory, with links to the annotated passage map."""
import argparse
import csv
from difflib import SequenceMatcher
from pathlib import Path

from inputs import HERE, FORMAL, authenticate, check, digests, sha, sources


def compare():
    repo = FORMAL.parent
    pinned = digests((repo / "SHA256SUMS").read_text())
    with (HERE / "passages.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    result = [
        "source\toperation\told_first\told_length\tnew_first\tnew_length"
        "\tpassage_starts\told_block_sha256\tnew_block_sha256"
    ]
    count = old_count = new_count = 0
    for file, new in sources().items():
        old = b""
        if file not in {"low.tex", "declarations.tex"}:
            old = (repo / file).read_bytes()
            check(sha(old) == pinned[file], "Baseline source changed " + file)
        left = old.splitlines(keepends=True)
        right = new.encode().splitlines(keepends=True)
        matched = []
        same = changed = 0
        for op, i, j, a, b in SequenceMatcher(None, left, right, autojunk=False).get_opcodes():
            if op == "equal":
                check(left[i:j] == right[a:b], "Mismatch in equal block")
                matched.extend(left[i:j])
                same += j-i
                continue
            affected = [p["start"] for p in rows if p["source"] == file and
                        int(p["start"]) <= max(a+1, b) and a+1 <= int(p["end"])]
            check(affected, f"Unmapped change at {file}:{a+1}")
            result.append("\t".join((file, op, str(i+1), str(j-i), str(a+1), str(b-a),
                                     ",".join(affected), sha(b"".join(left[i:j])),
                                     sha(b"".join(right[a:b])))))
            changed += 1
            matched.extend(right[a:b])
        check(matched == right, "Reconstruction failed for " + file)
        print(f"{file:<18} {len(left):>3} -> {len(right):>3} lines, "
              f"{same:>3} identical, {changed:>2} changed blocks")
        count += same
        old_count += len(left)
        new_count += len(right)
    check(len(result) > 1, "Missing changes")
    print(f"Total {old_count} -> {new_count} lines, {count} equal lines, "
          f"{len(result)-1} changed blocks. All changes have passage references.")
    return ("\n".join(result)+"\n").encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, help="Write changes to a new file")
    cli = parser.parse_args()
    authenticate()
    table = compare()
    if cli.save:
        with cli.save.open("xb") as f:
            f.write(table)
    else:
        check(table == (HERE / "changes.tsv").read_bytes(), "Different changes.tsv")
        print("changes.tsv matches both sources.")
