#!/usr/bin/env python3
"""Compare the two freshly produced exports, logs and source snapshots.
Usage: python3 -B audit/compare.py <directory with build.log and replay.log>.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from inputs import check, HERE, FORMAL


def runpath(records, name, pattern):
    log = (records / name).read_text()
    folder, = re.findall(pattern, log, re.M)
    path = FORMAL / ".build" / folder
    check(path.is_dir() and not path.is_symlink(), f"Absent build directory {folder}")
    return path


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("records", type=Path)
    rec = p.parse_args().records.resolve()
    build = runpath(rec, "build.log", r"^Fresh directory (mcss\.[A-Za-z0-9]{8})$")
    replay = runpath(rec, "replay.log", r"^Replay directory (mcss-replay\.[A-Za-z0-9]{8})$")
    check(not any(replay.rglob("*.olean")) and not any(replay.rglob("*.lean")),
          "Replay contains local Lean sources or objects")
    for name in ("proof.ndjson", "nanoda.log", "coverage.log", "export.sha256"):
        subprocess.run(["cmp", build / name, replay / name], check=True)
        with (replay / name).open("rb") as f:
            digest = sha256()
            for block in iter(lambda: f.read(2**20), b""):
                digest.update(block)
        print(digest.hexdigest(), name, sep="  ")
    check((build / "export.sha256").read_bytes() == (HERE / "export.sha256").read_bytes(),
          "Inconsistent hash file")
    for folder in (build, replay):
        subprocess.run(["sha256sum","--quiet","-c","export.sha256"], cwd=folder, check=True)
    check((build / "declarations.tsv").read_bytes() == (HERE / "declarations.tsv").read_bytes(),
          "Different inventory")
    check((build / "nanoda.json").read_bytes() == (HERE.parent / "nanoda.json").read_bytes(),
          "Different Nanoda config")
    check((build / "nanoda.log").read_bytes() == (rec / "nanoda.log").read_bytes(),
          "Mismatched Nanoda report")
    print("Fresh build and standalone replay have identical proof, coverage, digest and Nanoda output.")


if __name__ == "__main__":
    main()
