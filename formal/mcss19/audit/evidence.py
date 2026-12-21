#!/usr/bin/env python3
"""Reconcile saved evidence with the current source tree. No prover is invoked.
For an actual independent proof check use replay.sh.
"""
from argparse import ArgumentParser
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
import io
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from inputs import HERE, FORMAL, check
from snapshot import ROOT, snapshot, ALLOW
from check_guide import rows

DIGEST = "d7ca141197a5ea36296503e56b7e44e2fbbf7682592f9a18c8bed22b231fd016"
ORDINAL = "Checked 65687 declarations with no errors"
CHECKED = "Both checkers accepted all 65687 declarations."
TOOLS = FORMAL.parent / "verification/tools.txt"


def hashes(text):
    names = re.findall(r"^([a-f0-9]{64})  (.+)$", text, re.M)
    found = {f:d for d,f in names}
    check(len(found) == len(names), "Repeated hash in log")
    return found


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def clean(text):
    check(not re.search(r"\b(?:warning|error)(?:\(|:)", text), "Unexpected diagnostic")


def source(build):
    parent = FORMAL / ".build"
    parent.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=parent) as tmp, io.StringIO() as data:
        with redirect_stdout(data):
            snapshot(Path(tmp))
        check(build.count(data.getvalue()) == 1, "Source list or order differs from snapshot")
        order = (Path(tmp) / "modules").read_text().splitlines()
    check(len(order) == 612, "Unexpected module count")
    for key in ("Elaborating", "replaying"):
        check(re.findall(rf"^{key} (\S+)$", build, re.M) == order, "Bad module order: " + key)
    inv = rows(HERE / "declarations.tsv")
    compiler = [r for r in inv if r["role"] == "compiler"]
    check(len(inv) == 13306 and len(compiler) == 55 and
          len({r["declaration"] for r in inv}) == len(inv), "Bad local inventory")
    check(all(r["start"] == r["end"] == "0" and r["kind"] == "def" for r in compiler) and
          Counter(r["declaration"].split(".")[-1] for r in compiler) ==
          {"_unsafe_rec":52,"_impl":3}, "Unexpected compiler-only declarations")
    check(sum(r["kind"] == "theorem" for r in inv) == 9398, "Bad theorem count")
    for phrase in [
        "Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (clean tracked files)",
        "Distinct local constants 13306, theorem declarations 9398, local axioms 0",
        "Export 13251, principal 1777, compiler-only 55",
        "Strict elaboration and per-module kernel replay passed for 612 modules.",
        "The 11661 original local declarations from MCSS19 reproduce the baseline export byte for byte.",
        "12636777 675612107",
        "Fresh inventory and proof export agree byte for byte with the archive.",
    ]:
        check(phrase in build.splitlines(), "Missing build record " + phrase)
    check(len(re.findall(r"^Switching\..+ passed \(\d+ local constants in the dependency graph\)$",
                         build, re.M)) == 113, "Missing dependency test")
    print("612 source digests and module replays, 13306 local names, 9398 theorem declarations, "
          "55 compiler-only helpers and 113 dependency tests matched.")


def statements(text):
    clean(text)
    digest_table = hashes(text)
    counts = {"../audit/Statements.lean": (47, 45), "audit/Statements.lean": (92, 111)}
    for path in [*counts, "audit/Library.lean", "audit/mathlib.tsv"]:
        check(digest_table[path] == digest(ROOT / path), "Changed independent check " + path)
        if path in counts:
            code = (ROOT / path).read_text().splitlines()
            a = sum(s.startswith("#guard_expr ") for s in code)
            b = sum(s.startswith("#check ") for s in code)
            check((a,b) == counts[path], "Unexpected statement suite size " + path)
            check(f"Checked {a} definitional comparisons and {b} statement queries in {path}." in text,
                  "Bad statement count " + path)
    check(text.count("Distinguished: ") == 24 and
          "24 changed formulas rejected by definitional equality checks." in text,
          "Negative controls failed")
    check("Mathlib module paths and declaration lines agree for all 24 direct references." in text,
          "Missing library index check")
    print("Both statement files, 24 formula perturbations and 24 Mathlib locations matched.")


def printed_names(log, kind):
    # A printed universe list can straddle several tokens, for example
    # Low.analytic_eval.{u_1 u_2 u_3}. The list is not part of the Lean name.
    names = []
    for line in log.splitlines():
        if not line.startswith(kind + " "):
            continue
        parsed = re.match(r'(?:«([^»]+)»|([^\s{}«»]+?))(?:\.\{\w+(?: \w+)*\})?(?=\s|$)',
                          line[len(kind)+1:])
        check(parsed is not None, "Malformed Nanoda header " + line[:120])
        names.append(parsed[1] or parsed[2])
    return names


def nanoda(folder):
    cfg = json.loads((ROOT / "nanoda.json").read_text())
    log = (folder / "nanoda.log").read_text()
    ns = printed_names(log, "theorem")
    expected = [r["theorem"] for r in rows(HERE / "roots.tsv")]
    check(ns == cfg["pp_declars"] and len(ns) == 1777 and sorted(ns) == expected,
          "Unexpected list of Nanoda statements")
    ax = printed_names(log, "axiom")
    check(sorted(ax) == sorted(cfg["permitted_axioms"]) == sorted(ALLOW)
          and cfg["unpermitted_axiom_hard_error"] is True, "Bad axiom list")
    check(log.splitlines()[-1] == ORDINAL, "Nanoda failed")
    print("All 1777 Nanoda headers and exactly the three permitted axioms matched.")


def logs(folder):
    build, replay, isolated = [(folder / (n + ".log")).read_text() for n in
                               ("build", "replay", "isolated")]
    source(build)
    statements((folder / "statements.log").read_text())
    nanoda(folder)
    tools = hashes(TOOLS.read_text())
    check(len(tools) == 4, "Incomplete tool list")
    for n,text in enumerate((build,replay,isolated)):
        clean(text)
        included = hashes(text)
        for tool, h in tools.items():
            if n == 0 or tool in ("leanchecker", "nanoda_bin"):
                check(included.get(tool) == h, "Unexpected binary digest " + tool)
        for item in [
            "Export SHA-256 "+DIGEST,
            "Export format 3.1.0 Lean 4.36.0",
            "Exported declarations 65687",
            "Axioms Classical.choice, Quot.sound, propext",
            "All 13251 safe local declarations included, 9398 local theorems with proof terms.",
            "proof.ndjson: OK", "Lean default kernel accepts the solution",
            "Lean kernel accepted the complete export.", "Rechecking the export with Nanoda",
            ORDINAL, CHECKED,
        ]:
            check(text.splitlines().count(item) == 1, "Incomplete or repeated result " + item)
    check(build.splitlines()[-1] == CHECKED and replay.endswith("Standalone replay passed.\n") and
          isolated.endswith("Isolated eight-file replay passed.\n"), "Incomplete runs")
    check(re.sub(r"Replay directory \S+", "Replay directory", replay.strip()) in
          re.sub(r"Replay directory \S+", "Replay directory", isolated), "Different isolated replay")
    meta = hashes(isolated)
    for name in ("replay.sh", "audit/replay.sha256"):
        check(meta.get(name) == digest(ROOT / name), "Changed isolated replay input " + name)
    matched = hashes((folder / "agreement.log").read_text())
    check(matched == {"proof.ndjson":DIGEST, "nanoda.log":digest(folder / "nanoda.log"),
                      "coverage.log":digest(folder / "coverage.log"),
                      "export.sha256":digest(HERE / "export.sha256")}, "Fresh comparison differs")
    check(meta["nanoda.log"] == matched["nanoda.log"], "Isolated Nanoda output differs")
    check((HERE / "export.sha256").read_text() == DIGEST + "  proof.ndjson\n", "Changed digest")
    subprocess.run(["sha256sum", "--quiet", "-c", "audit/replay.sha256"], cwd=ROOT, check=True)
    check((folder / "dependencies.log").read_text().endswith(
        "The rebuilt table matches roots.tsv byte for byte.\n"), "Incomplete proof graph report")
    print("Clean build, independent replay and isolated replay match. Identical Nanoda output.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path, nargs="?", default=HERE)
    logs(parser.parse_args().records.resolve())
