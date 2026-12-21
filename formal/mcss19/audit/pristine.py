#!/usr/bin/env python3
"""Check every original file, including the old reports, without changing .git."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
from inputs import check, FORMAL, HERE, digests

BASE = "726dafffb2773edb485c3adafa4fbc17cd89dbef"
REPO = FORMAL.parent
FROZEN = HERE / "baseline/files.sha256"


def git(*args, **opts):
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=REPO, **opts)


def pinned_tree():
    files = {}
    for s in git("ls-tree", "-rz", BASE).split(b"\0"):
        if not s:
            continue
        header, name = s.decode().split("\t", 1)
        mode, kind, oid = header.split()
        check(mode == "100644" and kind == "blob", f"Unexpected type at {name}")
        check(name not in files and "\n" not in name, "Duplicate or multiline name")
        files[name] = oid
    check(len(files) == 562, "Different baseline tree")
    # Read each Git object rather than hashing the current working tree to create a pin.
    with subprocess.Popen(["git", "--no-optional-locks", "cat-file", "--batch"],
                          cwd=REPO, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        out = []
        for name, expected in sorted(files.items()):
            proc.stdin.write(expected.encode()+b"\n")
            proc.stdin.flush()
            oid, typ, size = proc.stdout.readline().decode().strip().split()
            check(oid == expected and typ == "blob", "Bad object " + expected)
            data = proc.stdout.read(int(size))
            check(len(data) == int(size) and proc.stdout.read(1) == b"\n", "Truncated " + name)
            out.append(sha256(data).hexdigest() + "  " + name)
        proc.stdin.close()
        check(proc.wait() == 0, "git cat-file failed")
    return ("\n".join(out)+"\n").encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--git", action="store_true", help="also check against the original Git objects")
    p.add_argument("--save", type=Path, help="extract the original digest table to a new path")
    args = p.parse_args()
    if args.save:
        with args.save.open("xb") as f:
            f.write(pinned_tree())
        return
    if args.git:
        check(FROZEN.read_bytes() == pinned_tree(), "Changed baseline manifest")
        print("Original Git objects match the digest table at", BASE)
    rows = digests(FROZEN.read_text())
    check(len(rows) == 562, "Wrong file count")
    for name, digest in rows.items():
        f = REPO / name
        check(not f.is_symlink() and f.resolve().is_relative_to(REPO) and
              sha256(f.read_bytes()).hexdigest() == digest, "Changed original " + name)
    print(f"The {len(rows)} original files, including all proofs and reports, remain byte-identical.")


if __name__ == "__main__":
    main()
