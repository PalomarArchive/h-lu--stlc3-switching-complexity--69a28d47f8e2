#!/usr/bin/env python3
"""Check all local declarations using the proof terms alone, then compare to Lean.

The baseline scanner reads format 3.1.0 without opening project .olean files.
Only the expected SHA-256 digest changes. There is an additional check for
cycles involving theorems or definitions. Inductive types and constructors
can legitimately refer to one another in an inductive declaration group.
"""
import argparse
from collections import Counter
import csv
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from snapshot import cases, ensure as require, HERE, FORMAL

spec = spec_from_file_location("original_dependencies", FORMAL / "audit/dependencies.py")
base = module_from_spec(spec)
spec.loader.exec_module(base)

EXTRA_REFERENCES = (
    ("Low.analytic_inverse", "HasStrictFDerivAt.toOpenPartialHomeomorph"),
    ("Low.LocalODE.Solver.integral", "intervalIntegral.integral_hasDerivAt_right"),
    ("Low.unique_near", "ODE_solution_unique_of_mem_Icc_right"),
    ("Low.balance", "geometric_hahn_banach_point_open"),
    ("Low.Pointed.separate", "geometric_hahn_banach_point_closed"),
    ("Low.at_least_two", "geometric_hahn_banach_point_point"),
    ("Access.patch_interior", "HasStrictFDerivAt.map_nhds_eq_of_surj"),
    ("Access.implicit_fiber", "HasStrictFDerivAt.map_nhds_eq_of_surj"),
    ("Access.Kawski.Input.component", "intervalIntegral.integral_hasDerivAt_right"),
    ("Two.Paper.physical_limsup", "exists_seq_tendsto_limsup"),
    ("Two.Leg.integral_join", "intervalIntegral.integral_comp_sub_right"),
    ("Access.Kawski.Input.representative", "AEMeasurable.ae_eq_mk"),
    ("Access.Kawski.Input.solves", "IntervalIntegrable.ae_hasDerivAt_integral"),
    ("Access.Kawski.Solves.input", "AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero"),
    ("Access.Kawski.primitive_ac", "IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral"),
    ("Low.germ_representatives", "Filter.Germ.coe_eq"),
)
MATHLIB_REFERENCES = base.MATHLIB_REFERENCES + EXTRA_REFERENCES


def components(edges):
    """Strongly connected components of the local graph by two iterative passes."""
    reverse = {n: set() for n in edges}
    for n, children in edges.items():
        for child in children:
            reverse[child].add(n)
    seen, order = set(), []
    for seed in edges:
        todo = [(seed, False)]
        while todo:
            n, finished = todo.pop()
            if finished:
                order.append(n)
            elif n not in seen:
                seen.add(n)
                todo.append((n, True))
                todo.extend((child, False) for child in edges[n] if child not in seen)
    seen.clear()
    for root in reversed(order):
        if root in seen:
            continue
        group, todo = set(), [root]
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                group.add(n)
                todo.extend(reverse[n])
        yield group


def inspect(graph, kinds, index, specs, log):
    def ident(name):
        return index[tuple(name.split("."))]

    inventory = (HERE / "declarations.tsv").read_text().splitlines()
    old = (base.HERE / "declarations.tsv").read_text().splitlines()
    require(len(old) == 11706 and set(old) <= set(inventory), "Baseline inventory changed")
    rows = list(csv.DictReader(inventory, delimiter="\t"))
    local, principal = {}, {}
    for row in rows:
        name = row["declaration"]
        if row["role"] == "compiler":
            require(tuple(name.split(".")) not in index, f"Compiler helper exported {name}")
            continue
        n = ident(name)
        require(n not in local, f"Duplicate inventory entry {name}")
        if row["kind"] == "theorem":
            require(kinds[n] == "thm", f"Missing proof of {name}")
        if row["role"] == "principal":
            require(kinds[n] == "thm", f"Unexpected root kind {name}")
            principal[name] = n
        local[n] = name
    require(specs.keys() <= principal.keys(), "Dependency test is missing a principal theorem")
    local_ids = set(local)
    for n in graph.keys() - local_ids:
        require(graph[n].isdisjoint(local_ids), "Imported declaration depends on local code")
    for source, target in MATHLIB_REFERENCES:
        owner, dependency = ident("Switching." + source), ident(target)
        require(owner in local_ids and dependency not in local_ids,
                f"Unexpected owner or library declaration for {source}")
        require(dependency in graph[owner], f"{source} does not directly reference {target}")
    print(f"Verified {len(MATHLIB_REFERENCES)} direct Mathlib references.")
    closure = base.axiom_sets(graph, kinds, index)
    edges = {n: graph[n] & local_ids for n in local}
    # A path into the affine certificates must have a first edge entering them.
    # Check every possible such edge, including the types of declarations.
    modules = {r["declaration"]: r["module"] for r in rows}
    numeric = {n for n, name in local.items() if
               modules[name].startswith(("Certificate", "Dyadic", "Numeric", "Sample"))}
    boundary = {n for n, name in local.items() if modules[name] == "ReferenceTable.lean"}
    crossing = {n for n in local_ids - numeric if not edges[n].isdisjoint(numeric)}
    require({local[n] for n in crossing} == {"Switching.Two.Smoothing.affine_table_ref",
                                            "Switching.Two.Smoothing.verified_ref"} and
            crossing <= boundary, "Unexpected use of numerical certificates")
    require(all(edges[n].isdisjoint(numeric | boundary)
                for n in local_ids - numeric - boundary),
            "Numerical reference statements used by the general theory")
    numbered = {n for n in numeric if modules[local[n]].startswith("Numeric")}
    require(numbered and all(edges[n].isdisjoint(numbered) for n in local_ids - numbered),
            "Numerical results used outside the Numeric modules")
    print(f"Isolated {len(numeric)} local declarations in "
          f"{len({modules[local[n]] for n in numeric})} affine certificate modules. "
          f"Only the two ReferenceTable bridges enter them. "
          f"No external use of the {len(numbered)} declarations in Numeric modules.")
    components_seen = set()
    cycles = 0
    for group in components(edges):
        require(group and group.isdisjoint(components_seen), "Bad graph component")
        components_seen.update(group)
        node = next(iter(group))
        if len(group) == 1 and node not in edges[node]:
            continue
        cycles += 1
        require(all(kinds[v] in {"types", "ctors", "recs"} for v in group),
                f"Cycle involving a proof or definition: {[local[v] for v in group]}")
    require(components_seen == local_ids, "Missing local graph vertices")
    print(f"No local theorem or definition cycles. {cycles} cyclic groups contain "
          "only inductive types, constructors or recursors.")
    results = ["theorem\tlocal_count_including_root\tdependency_test\taxioms"]
    counts = Counter()
    tests = {}
    for root, n in sorted(principal.items()):
        visited, stack = set(), [n]
        while stack:
            v = stack.pop()
            if v not in visited:
                visited.add(v)
                stack.extend(edges[v])
        if root in specs:
            required, excluded = specs[root]
            for name in required:
                require(ident(name) in visited, f"{root} missing {name}")
            for name in excluded:
                require(ident(name) in local_ids, f"Unknown exclusion {name}")
                require(ident(name) not in visited, f"{root} unexpectedly uses {name}")
            tests[root] = len(visited)
        axes = ",".join(sorted(closure[n])) or "-"
        counts[axes] += 1
        results.append("\t".join((root, str(len(visited)), "passed" if root in specs else "-", axes)))
    print(f"Checked {len(local)} safe local declarations and {len(principal)} principal theorems.")
    old_results = (base.HERE / "roots.tsv").read_text().splitlines()
    require(len(old_results) == 944 and set(old_results) <= set(results), "Baseline closures changed")
    print("All 11705 baseline inventory rows and 943 baseline principal reports are unchanged.")
    print(f"{len(tests)} dependency tests passed, "
          f"{sum(len(a) for a, _ in specs.values())} required and "
          f"{sum(len(b) for _, b in specs.values())} excluded dependencies.")
    for axes, count in sorted(counts.items()):
        print(f"{count} principal proofs with transitive axioms {axes}")
    expected = {}
    text = log.read_text()
    for name, count in re.findall(r"^(\S+) passed \((\d+) local constants in the dependency graph\)$",
                                  text, re.MULTILINE):
        require(name not in expected, f"Repeated inspection {name}")
        expected[name] = int(count)
    if expected != tests:
        diff = [(k, expected.get(k), tests.get(k)) for k in sorted(expected.keys() | tests.keys())
                if expected.get(k) != tests.get(k)]
        raise ValueError(f"Different dependency counts {diff[:10]}")
    print(f"All {len(tests)} tested closure sizes match the Lean environment.")
    printed = {}
    for name, items in re.findall(r"^'(\S+)' depends on axioms: \[([^\]]+)\]$", text, re.MULTILINE):
        if name not in principal:
            continue
        names = set(items.replace(" ", "").split(","))
        require(names == closure[principal[name]], f"Different printed axioms of {name}")
        printed[name] = names
    for name in re.findall(r"^'(\S+)' does not depend on any axioms\s*$", text, re.MULTILINE):
        if name in principal:
            require(not closure[principal[name]], f"Nonempty axiom set for {name}")
            printed[name] = set()
    require(principal.keys() == printed.keys(),
            f"Missing printed principal axiom sets {sorted(principal.keys()-printed.keys())[:5]}")
    print(f"All {len(printed)} principal axiom sets match Lean's #print axioms.")
    return ("\n".join(results) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", type=Path, help="Uncompressed proof, otherwise read the archive")
    parser.add_argument("--build-log", type=Path, default=HERE / "build.log")
    parser.add_argument("--save", type=Path, help="Write the report to a new file")
    args = parser.parse_args()
    specs = base.requirements()
    extra = cases()
    require(specs.keys().isdisjoint(extra.keys()), "Repeated dependency test")
    specs.update(extra)
    checksum, file = (HERE / "export.sha256").read_text().split()
    require(re.fullmatch("[a-f0-9]{64}", checksum) and file == "proof.ndjson", "Bad checksum")
    base.DIGEST = checksum
    if args.proof:
        with args.proof.open("rb") as stream:
            data = base.scan(stream)
    else:
        with subprocess.Popen(["zstd", "-dc", HERE / "all.ndjson.zst"], stdout=subprocess.PIPE) as p:
            try:
                data = base.scan(p.stdout)
            finally:
                p.stdout.close()
            require(p.wait() == 0, "Decompression failed")
    output = inspect(*data, specs, args.build_log)
    if args.save:
        with args.save.open("xb") as f:
            f.write(output)
    else:
        require(output == (HERE / "roots.tsv").read_bytes(), "Different dependency table")
        print("The rebuilt table matches roots.tsv byte for byte.")


if __name__ == "__main__":
    main()
