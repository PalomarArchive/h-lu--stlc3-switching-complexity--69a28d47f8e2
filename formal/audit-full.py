#!/usr/bin/env python3
"""Snapshot local dependencies, diagnostics and principal-root configuration."""
import hashlib
import json
import re
import sys
from pathlib import Path

out = Path(sys.argv[1])
src = out / "src"
src.mkdir()
modules = []
visiting = set()
prohibited = re.compile(r"\b(sorry|admit|axiom|sorryAx|native_decide|ofReduceBool|ofReduceNat|unsafe|extern|run_tac)\b")


def visit(name):
    if name in modules:
        return
    if name in visiting:
        raise ValueError(f"Circular imports at {name}")
    visiting.add(name)
    path = Path(name + ".lean")
    data = path.read_bytes()
    (src / path.name).write_bytes(data)
    data = data.decode()
    hit = prohibited.search(data)
    if hit:
        raise ValueError(f"Review unexpected token in {path}, {hit[0]}")
    for imported in re.findall(r"^import\s+(\S+)", data, flags=re.MULTILINE):
        if not imported.startswith("Mathlib."):
            visit(imported)
    visiting.remove(name)
    modules.append(name)


visit("Full")
unused = sorted(p.stem for p in Path(".").glob("*.lean") if p.stem not in modules)
if unused:
    raise ValueError(f"Local modules not reachable from Full.lean: {unused}")
roots = re.findall(r"^#print axioms (\S+)$", (src / "Full.lean").read_text(), re.MULTILINE)
(out / "nanoda.json").write_bytes(Path("nanoda-full.json").read_bytes())
config = json.loads((out / "nanoda.json").read_text())
if not (roots and roots == config["pp_declars"] and len(set(roots)) == len(roots)):
    raise ValueError("Proof roots disagree or are repeated")
if config.get("use_stdin") is not True or config.get("print_success_message") is not True:
    raise ValueError("Nanoda must inspect the input export and report success")
if not (set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
        and config["unpermitted_axiom_hard_error"] is True):
    raise ValueError("Unexpected axiom policy")
(out / "modules").write_text("\n".join(modules) + "\n")
(out / "roots").write_text("\n".join(roots) + "\n")
print(f"{len(modules)} local modules, {len(roots)} principal theorems")
for name in modules:
    path = src / (name + ".lean")
    print(hashlib.sha256(path.read_bytes()).hexdigest(), path.name, sep="  ")

check = Path("audit/Inspect.lean")
data = check.read_bytes()
(src / check.name).write_bytes(data)
print(hashlib.sha256(data).hexdigest(), check, sep="  ")
