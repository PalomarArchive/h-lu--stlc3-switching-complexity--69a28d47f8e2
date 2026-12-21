#!/usr/bin/env python3
"""Cross-check the Lean 4 export against the local declaration inventory.
Lean and Nanoda check the proof terms independently of this name audit.
"""
import argparse
import hashlib
import json
from pathlib import Path


def inventory(path):
    local = {}
    header, *lines = path.read_text().splitlines()
    if header != "module\tstart\tend\tdeclaration\tkind\trole":
        raise ValueError("Bad inventory header")
    for line in lines:
        module, start, stop, decl, kind, role = line.split("\t")
        if role == "compiler":
            if kind != "def" or start != "0" or not decl.endswith(("._unsafe_rec", ".ctorIdx._impl")):
                raise ValueError(f"Invalid compiler-only entry {decl!r}")
            continue
        if not module or not decl or role not in ("principal", "other") or decl in local:
            raise ValueError(f"Invalid inventory entry for {decl!r}")
        local[decl] = kind
    if not local:
        raise ValueError("Empty inventory")
    return local


def scan(stream):
    names = {0: ()}
    declarations = {}
    axioms = []
    meta = None
    digest = hashlib.sha256()

    def register(entry, kind):
        parts = names[entry["name"]]
        if parts in declarations:
            raise ValueError(f"Repeated {parts}")
        declarations[parts] = kind
        if kind == "axiom":
            axioms.append(".".join(parts))
        if entry.get("isUnsafe", False) or entry.get("safety", "safe") != "safe":
            raise ValueError(f"Unsafe declaration {parts}")
        if kind == "thm" and "value" not in entry:
            raise ValueError(f"Missing proof for {parts}")

    for raw in stream:
        digest.update(raw)
        if not raw.startswith((b'{"in":', b'{"meta":', b'{"thm":', b'{"def":', b'{"axiom":',
                               b'{"opaque":', b'{"inductive":', b'{"quot":')):
            continue
        obj = json.loads(raw)
        if "in" in obj:
            x = obj.get("str", obj.get("num"))
            component = x.get("str", str(x.get("i")))
            names[obj["in"]] = (*names[x["pre"]], component)
        elif "meta" in obj:
            meta = obj["meta"]
        elif "inductive" in obj:
            for group in ["types", "ctors", "recs"]:
                for entry in obj["inductive"][group]:
                    register(entry, group)
        else:
            [(kind, entry)] = obj.items()
            register(entry, kind)
    return declarations, sorted(axioms), meta, digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("proof", type=Path)
    args = parser.parse_args()
    local = inventory(args.inventory)
    with args.proof.open("rb") as stream:
        decls, axioms, meta, digest = scan(stream)
    print("Export SHA-256", digest)
    print("Export format", meta["format"]["version"], "Lean", meta["lean"]["version"])
    print("Exported declarations", len(decls))
    print("Axioms", ", ".join(axioms))
    if axioms != ["Classical.choice", "Quot.sound", "propext"]:
        raise ValueError("Unexpected exported axiom list")
    missing = [name for name in local if tuple(name.split(".")) not in decls]
    if missing:
        raise ValueError(f"Missing {len(missing)} declarations, including {missing[:12]}")
    for name, kind in local.items():
        if kind == "theorem" and decls[tuple(name.split("."))] != "thm":
            raise ValueError(f"Missing exported proof of {name}")
    print(f"All {len(local)} safe local declarations included, "
          f"{list(local.values()).count('theorem')} local theorems with proof terms.")


if __name__ == "__main__":
    main()
