#!/usr/bin/env python3
"""Check archived build evidence and source digests without calling a prover."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import re

audit = Path(__file__).resolve().parent
formal = audit.parent
repo = formal.parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def hashes(path):
    pairs = re.findall(r"^([0-9a-f]{64})  (.+)$", path.read_text(), re.MULTILINE)
    result = {name: digest for digest, name in pairs}
    require(len(result) == len(pairs), f"Duplicate digest in {path.name}")
    return result


def compare(base, table, count):
    require(len(table) == count, f"Expected {count} hashes, got {len(table)}")
    for name, expected in table.items():
        target = (base / name).resolve()
        require(target.is_relative_to(base), f"Bad path {name}")
        actual = sha256()
        with target.open("rb") as f:
            for block in iter(lambda: f.read(1024*1024), b""):
                actual.update(block)
        require(actual.hexdigest() == expected, f"Different SHA-256 for {name}")


def reports():
    compare(repo, hashes(repo / "SHA256SUMS"), 46)
    compare(formal, hashes(audit / "replay.sha256"), 4)
    compare(formal, hashes(audit / "regenerate.log"), 14)
    compare(formal, hashes(audit / "generate.log"), 20)
    compare(repo / "verification", hashes(audit / "supplement.log"), 5)
    print("Matched 46 frozen files, 4 replay inputs, 34 generated sources and 5 Python reports.")


def nanoda_report():
    path = audit / "nanoda.log"
    config = json.loads((formal / "nanoda-full.json").read_text())
    report = path.read_bytes()
    require(sha256(report).hexdigest() ==
            "6889aee84a736f7ca97f2c694a472d845789b35dadc30e324a79774516071eee",
            "Different saved Nanoda output")
    output = report.decode()
    roots = re.findall(r"^#print axioms (\S+)$", (formal / "Full.lean").read_text(), re.MULTILINE)
    require(len(roots) == len(set(roots)) == 943, "Expected 943 distinct theorem names")
    require(roots == config["pp_declars"], "Nanoda and Lean root lists differ")
    pp = re.findall(r"^theorem (\S+)", output, re.MULTILINE)
    # Nanoda quotes the name containing ω_expansion in guillemets.
    pp = [s[1:-1] if s.startswith("«") and s.endswith("»") else s for s in pp]
    require(roots == pp, "Different theorem order or missing Nanoda output")
    rows = (audit / "roots.tsv").read_text().splitlines()[1:]
    require([row.split("\t")[0] for row in rows] == sorted(roots), "Wrong root table")
    ax = [s.split(".{")[0] for s in re.findall(r"^axiom (\S+)", output, re.MULTILINE)]
    require(sorted(ax) == sorted(config["permitted_axioms"]) ==
            ["Classical.choice", "Quot.sound", "propext"], "Different printed Nanoda axioms")
    require(config["unpermitted_axiom_hard_error"] is True, "Invalid Nanoda axiom policy")
    require(output.splitlines()[-1] == "Checked 60613 declarations with no errors",
            "Missing Nanoda result")
    print("Matched 943 Nanoda theorem headers, the Lean root list and all three printed axioms.")


def check_build(path, completed):
    records = hashes(path)
    expected_tools = hashes(repo / "verification" / "tools.txt")
    require(len(expected_tools) == 4, "Expected four pinned tools")
    for name, value in expected_tools.items():
        require(records.pop(name, None) == value, f"Different recorded tool {name}")
    modules = {p.name for p in formal.glob("*.lean")}
    require(records.keys() == modules | {"audit/Inspect.lean"}, "Build source list mismatch")
    compare(formal, records, 482)
    print("Matched the 481 local module hashes, Lean inspection source and four tool digests.")
    if not completed:
        return
    nanoda_report()
    lines = path.read_text().splitlines()
    ordered = [s.removeprefix("Elaborating ") for s in lines if s.startswith("Elaborating ")]
    replayed = [s.removeprefix("replaying ") for s in lines if s.startswith("replaying ")]
    require(len(ordered) == len(modules) and {x + ".lean" for x in ordered} == modules,
            "Elaboration list does not match source tree")
    require(ordered == replayed, "Mismatch between source checking and module replay")
    require("Fresh inventory and proof export agree byte for byte with the archive." in lines,
            "Missing archive comparison")
    replay = (audit / "replay.log").read_text().splitlines()
    minimal = (audit / "minimal-replay.log").read_text().splitlines()
    for log in (lines, replay, minimal):
        require("Lean default kernel accepts the solution" in log, "Missing kernel acceptance")
        require("Exported declarations 60613" in log, "Wrong export size")
        require("Axioms Classical.choice, Quot.sound, propext" in log, "Unexpected axiom inventory")
        require(not any(re.search(r"\b(?:warning|error)(?:\(|:)", line) for line in log),
                "Diagnostic in the saved log")
    for log in (lines, replay):
        require("Checked 60613 declarations with no errors" in log, "Missing Nanoda acceptance")
    require(minimal[-1] == "Standalone Lean kernel replay passed. Nanoda skipped by request.",
            "Missing kernel-only run")
    summary = [s for s in lines if s.startswith(("Export SHA-256 ", "Export format ",
                                                  "All 11661 safe local declarations"))]
    require(len(summary) == 3 and all(s in replay and s in minimal for s in summary),
            "Different replay summary")
    require(lines[-1] == "Both checkers accepted the complete export.", "Incomplete build")
    require(replay[-1] == "Standalone Lean kernel and Nanoda replay passed.", "Incomplete replay")
    print("Matched module elaboration and replay lists, proof digests and checker summaries.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-log", type=Path, default=audit / "build.log")
    parser.add_argument("--digests-only", action="store_true", help="Only check file and tool hashes")
    args = parser.parse_args()
    reports()
    check_build(args.build_log, not args.digests_only)
