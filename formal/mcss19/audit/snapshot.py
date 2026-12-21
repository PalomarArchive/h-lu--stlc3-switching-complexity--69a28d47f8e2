#!/usr/bin/env python3
"""Build one flat, acyclic source snapshot. Freeze the baseline by its checked log."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FORMAL = ROOT.parent
PROHIBITED = re.compile(
    r"\b(sorry|admit|axiom|sorryAx|native_decide|ofReduceBool|ofReduceNat|unsafe|"
    r"partial\s+def|extern|run_tac|run_cmd|implemented_by|elab|opaque)\b"
)
ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def ensure(cond, message):
    if not cond:
        raise ValueError(message)


def cases():
    """Names in the audit file omit the common Switching prefix."""
    out = {}
    for row in (HERE / "cases.tsv").read_text().splitlines():
        if not row or row.startswith("#"):
            continue
        root, required, excluded = row.split("\t")
        names = lambda s: ["Switching." + name for name in s.split()]
        a, b = names(required), names(excluded)
        key = "Switching." + root
        ensure(key not in out and a and b and len(a+b) == len(set(a+b)), "Bad case " + root)
        out[key] = set(a), set(b)
    return out


def inspect_source():
    # Reuse all the established tests, including the compiler-only check.
    source = (FORMAL / "audit/Inspect.lean").read_text()
    mark = "]\n  for (root, required, excluded) in cases do"
    ensure(source.startswith("import Full\n") and source.count(mark) == 1, "Unexpected inspector")
    quote = chr(96) * 2
    seq = lambda a: "#[" + ", ".join(quote + n for n in sorted(a)) + "]"
    extra = "".join(f",\n    ({quote}{root},\n      {seq(a)},\n      {seq(b)})"
                    for root, (a, b) in cases().items())
    return source.replace("import Full\n", "import MCSS19\n", 1).replace(mark, extra + mark)


def snapshot(out):
    src = out / "src"
    src.mkdir()
    all_paths = {}
    for parent in (FORMAL, ROOT):
        for f in parent.glob("*.lean"):
            ensure(f.stem not in all_paths and not f.is_symlink(), f"Module clash at {f}")
            all_paths[f.stem] = f
    baseline = (HERE / "baseline/base-build.log").read_text()
    locked = {name: digest for digest, name in re.findall(
        r"^([a-f0-9]{64})  ([^/\s]+\.lean)$", baseline, re.MULTILINE)}
    ensure(len(locked) == 481, "Incorrect baseline")
    modules = []
    opened = set()

    def visit(name):
        if name in modules:
            return
        ensure(name not in opened, "Circular imports at " + name)
        opened.add(name)
        path = all_paths[name]
        raw = path.read_bytes()
        if path.parent == FORMAL:
            ensure(sha256(raw).hexdigest() == locked.get(path.name), "Changed baseline " + name)
        (src / path.name).write_bytes(raw)
        code = raw.decode()
        hit = PROHIBITED.search(code)
        if hit:
            raise ValueError(f"Unexpected token in {path.name}: {hit[0]}")
        for imported in re.findall(r"^import\s+(\S+)", code, flags=re.MULTILINE):
            if not imported.startswith("Mathlib."):
                visit(imported)
        opened.remove(name)
        modules.append(name)

    visit("Full")
    ensure({n + ".lean" for n in modules} == locked.keys(), "Incorrect baseline module set")
    visit("MCSS19")
    ensure(set(modules) == all_paths.keys(), f"Unreachable modules {all_paths.keys()-set(modules)}")
    roots = []
    for entry in ("Full", "MCSS19"):
        roots.extend(re.findall(r"^#print axioms (\S+)$", (src / (entry + ".lean")).read_text(),
                                re.MULTILINE))
    config = (ROOT / "nanoda.json").read_bytes()
    ns = json.loads(config)
    ensure(roots == ns["pp_declars"] and len(set(roots)) == len(roots) and
           cases().keys() <= set(roots), "Inconsistent proof roots")
    ensure(ns["use_stdin"] is True and ns["print_success_message"] is True and
           set(ns["permitted_axioms"]) == ALLOW and ns["unpermitted_axiom_hard_error"] is True,
           "Unexpected Nanoda configuration")
    (out / "nanoda.json").write_bytes(config)
    (out / "modules").write_text("\n".join(modules) + "\n")
    (out / "roots").write_text("\n".join(roots) + "\n")
    (src / "Inspect.lean").write_text(inspect_source())
    print(f"{len(locked)} baseline modules fixed, {len(modules)-len(locked)} added, "
          f"{len(modules)} local modules in all, {len(roots)} principal theorems")
    print(f"{53+len(cases())} dependency tests")
    for name in modules + ["Inspect"]:
        path = src / (name + ".lean")
        print(sha256(path.read_bytes()).hexdigest(), path.name, sep="  ")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path)
    snapshot(cli.parse_args().out)
