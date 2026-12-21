#!/usr/bin/env python3
"""Reconstruct theorem dependencies directly from Lean 4 exports in format 3.1.0.

Only the standard Python library and zstd are used. This audit reads no
.olean files. Lean and Nanoda remain responsible for term type-checking.
"""
import argparse
from array import array
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
DIGEST = "cf613b40e00d628506470e3328777a2e9449fa3bafe5b1c0b2670d2d2cbc2fa8"


# These are direct edges from the eight local declarations in FULL.md.
MATHLIB_REFERENCES = (
    ("Two.supply_exists",
     "IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn"),
    ("Physical.Segment.unique",
     "ODE_solution_unique_of_mem_Icc_right"),
    ("Two.Affine.Flow.Tangent.inv",
     "HasStrictFDerivAt.localInverse"),
    ("Two.Paper.Data.reference",
     "ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀"),
    ("Two.Variation.solve",
     "HasStrictFDerivAt.implicitFunctionOfProdDomain"),
    ("Two.compact_curves",
     "BoundedContinuousFunction.arzela_ascoli"),
    ("Certificate.Dyadic.hasSum",
     "NormedSpace.exp_series_hasSum_exp'"),
    ("Certificate.Check.solve",
     "ContractingWith.exists_fixedPoint'"),
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def requirements():
    text = (HERE / "Inspect.lean").read_text()
    start = text.index("let cases : Array")
    end = text.index("for (root, required, excluded)", start)
    items = text[start:end]
    # Parse the existing test triples. Reject any unfamiliar syntax.
    q = chr(96) * 2
    pattern = rf"\({q}([^,\s]+),\s*#\[([^\]]*)\],\s*#\[([^\]]*)\]\)"
    specs = {}
    for m in re.finditer(pattern, items):
        root, positive, negative = m.groups()

        def names(seq):
            out = set()
            for name in seq.split(","):
                name = name.strip()
                if not name:
                    continue
                require(name.startswith(q) and name[len(q):] not in out, f"Bad name {name}")
                out.add(name[len(q):])
            return out

        require(root not in specs, f"Repeated case {root}")
        specs[root] = names(positive), names(negative)
    require(items.count(q) == sum(1 + len(a) + len(b) for a, b in specs.values()),
            "Unrecognized dependency test syntax")
    require(len(specs) == 53, "Expected the 53 dependency tests in Inspect.lean")
    return specs


class Expressions:
    """Three signed slots per node. Negative values encode constant names.

    Positive values are earlier expression indices plus one. Zero denotes
    an empty slot. The generation mark avoids re-traversing a shared part
    of a proof when collecting the references of a single declaration.
    """

    def __init__(self):
        self.nodes = array("i", [0, 0, 0])
        self.mark = array("I", [0])

    def add(self, e):
        index = e["ie"] + 1
        if index != len(self.mark):
            raise ValueError("Expressions are not in sequence")
        x = y = z = 0
        if "app" in e:
            v = e["app"]
            x, y = v["fn"]+1, v["arg"]+1
        elif "const" in e:
            x = -e["const"]["name"]
        elif "lam" in e or "forallE" in e:
            v = e.get("lam") or e["forallE"]
            x, y = v["type"]+1, v["body"]+1
        elif "letE" in e:
            v = e["letE"]
            x, y, z = v["type"]+1, v["value"]+1, v["body"]+1
        elif "proj" in e:
            v = e["proj"]
            x, y = v["struct"]+1, -v["typeName"]
        elif not ("sort" in e or "bvar" in e or "natVal" in e or "strVal" in e):
            raise ValueError(f"Unrecognized expression {e}")
        if x >= index or y >= index or z >= index:
            raise ValueError("Unexpected forward reference")
        self.nodes.extend((x, y, z))
        self.mark.append(0)

    def constants(self, decl, kind):
        # Mirror ConstantInfo.getUsedConstantsAsSet, including projections,
        # constructor sets for inductives and mutual names for recursors.
        ident = decl["name"]
        out = set()
        stack = [decl["type"]+1]
        if "value" in decl:
            stack.append(decl["value"]+1)
        elif kind == "types":
            out.update(decl["ctors"])
        elif kind == "ctors":
            out.add(ident)
        elif kind == "recs":
            out.update(decl["all"])
        marks, nodes = self.mark, self.nodes
        while stack:
            j = stack.pop()
            if j < 0:
                out.add(-j)
            elif j and marks[j] != ident:
                marks[j] = ident
                for i in range(3*j, 3*j+3):
                    if nodes[i]:
                        stack.append(nodes[i])
        return out


def scan(stream):
    names = {0: ()}
    graph, kinds = {}, {}
    digest = sha256()
    expr = Expressions()

    def register(d, kind):
        ident = d["name"]
        require(ident not in graph, "Duplicate declaration")
        require(not d.get("isUnsafe", False) and d.get("safety", "safe") == "safe",
                "Unexpected non-safe declaration")
        if kind in ("def", "opaque", "thm"):
            require("value" in d, "Missing definition or proof")
        kinds[ident] = kind
        graph[ident] = expr.constants(d, kind)

    for raw in stream:
        digest.update(raw)
        record = json.loads(raw)
        if "ie" in record:
            expr.add(record)
        elif "il" in record:
            continue
        elif "in" in record:
            part = record.get("str") or record["num"]
            text = part.get("str", str(part.get("i")))
            names[record["in"]] = (*names[part["pre"]], text)
        elif "meta" in record:
            meta = record["meta"]
            require(meta["format"]["version"] == "3.1.0", "Unexpected export format")
        elif "inductive" in record:
            for group in ("types", "ctors", "recs"):
                for entry in record["inductive"][group]:
                    register(entry, group)
        else:
            [(kind, decl)] = record.items()
            require(kind in ("def", "thm", "axiom", "opaque", "quot"), f"Unknown tag {kind}")
            register(decl, kind)
    require(digest.hexdigest() == DIGEST, "Wrong export checksum")
    print("Export SHA-256", DIGEST)
    print(f"Read {len(expr.mark)-1} expression nodes for {len(graph)} declarations.")
    index = {names[n]: n for n in graph}
    require(len(index) == len(graph), "Repeated name")
    return graph, kinds, index


def axiom_sets(graph, kinds, index):
    parents = defaultdict(set)
    for n, edges in graph.items():
        for edge in edges:
            if edge not in graph:
                raise ValueError(f"Unresolved constant {edge} from {n}")
            parents[edge].add(n)
    actual = {".".join(k): n for k, n in index.items() if kinds[n] == "axiom"}
    require(actual.keys() == AXIOMS, f"Unexpected axiom set {sorted(actual)}")
    closure = defaultdict(set)
    for ax, root in actual.items():
        todo = [root]
        while todo:
            n = todo.pop()
            if ax not in closure[n]:
                closure[n].add(ax)
                todo.extend(parents.get(n, ()))
    return closure


def inspect(graph, kinds, index, specs, log=None):
    def ident(name):
        return index[tuple(name.split("."))]

    with (HERE / "declarations.tsv").open(newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    local, principal = {}, {}
    for row in rows:
        name = row["declaration"]
        if row["role"] == "compiler":
            require(tuple(name.split(".")) not in index, f"Compiler helper exported {name}")
            continue
        n = ident(name)
        if row["kind"] == "theorem":
            require(kinds[n] == "thm", f"Missing proof of {name}")
        if row["role"] == "principal":
            require(kinds[n] == "thm", f"Unexpected root kind {name}")
            principal[name] = n
        local[n] = name
    require(specs.keys() <= principal.keys(), "Dependency test is missing a principal theorem")
    require(len(principal) == 943 and len(local) == 11661, "Inconsistent declaration inventory")
    local_ids = set(local)
    for n in graph.keys() - local_ids:
        require(graph[n].isdisjoint(local_ids), "Imported declaration depends on local code")
    for source, target in MATHLIB_REFERENCES:
        owner, dependency = ident("Switching." + source), ident(target)
        require(owner in local_ids and dependency not in local_ids,
                f"Unexpected owner or library declaration for {source}")
        require(dependency in graph[owner], f"{source} does not directly reference {target}")
    print(f"Verified {len(MATHLIB_REFERENCES)} direct Mathlib references in the export.")
    closure = axiom_sets(graph, kinds, index)
    edges = {n: graph[n] & local_ids for n in local}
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
                require(ident(name) not in visited, f"{root} unexpectedly uses {name}")
            tests[root] = len(visited)
        axioms = ",".join(sorted(closure[n])) or "-"
        counts[axioms] += 1
        results.append("\t".join((root, str(len(visited)), "passed" if root in specs else "-", axioms)))
    print(f"Checked {len(local)} local declarations and {len(principal)} principal theorems.")
    print(f"{len(tests)} dependency tests passed, "
          f"{sum(len(a) for a, _ in specs.values())} required and "
          f"{sum(len(b) for _, b in specs.values())} excluded dependencies.")
    for axes, count in sorted(counts.items()):
        print(f"{count} principal proofs with transitive axioms {axes}")
    if log:
        expected = {}
        for name, count in re.findall(r"^(\S+) passed \((\d+) local constants in the dependency graph\)$",
                                      log.read_text(), re.MULTILINE):
            require(name not in expected, f"Repeated inspection {name}")
            expected[name] = int(count)
        if expected != tests:
            diff = [(k, expected.get(k), tests.get(k)) for k in sorted(expected.keys() | tests.keys())
                    if expected.get(k) != tests.get(k)]
            raise ValueError(f"Different dependency counts {diff[:10]}")
        print("All 53 local closure sizes agree with the Lean environment report.")
        printed = {}
        for name, items in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$",
                                      log.read_text(), re.MULTILINE):
            if name not in principal:
                continue
            names = set(items.replace(" ", "").split(","))
            require(names == closure[principal[name]], f"Different printed axioms of {name}")
            printed[name] = names
        require(principal.keys() == printed.keys(), "Missing printed principal axiom sets")
        print(f"All {len(printed)} axiom sets agree with Lean's #print axioms.")
    return ("\n".join(results) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof", type=Path, help="Uncompressed proof export, otherwise read archive")
    parser.add_argument("--build-log", type=Path, default=HERE / "build.log",
                        help="Compare the static proof graph to the full Lean build output")
    parser.add_argument("--save", type=Path, help="Keep the generated table in a new file")
    args = parser.parse_args()
    specs = requirements()
    if args.proof:
        with args.proof.open("rb") as stream:
            data = scan(stream)
    else:
        with subprocess.Popen(["zstd", "-dc", HERE / "all.ndjson.zst"], stdout=subprocess.PIPE) as p:
            try:
                data = scan(p.stdout)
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
