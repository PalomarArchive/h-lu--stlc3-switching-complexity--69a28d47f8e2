#!/usr/bin/env python3
"""Offline acceptance of the supplied ESM, isolated from the extended proof.
Builds and replay run in a disposable copy below formal/.build only.
"""
from argparse import ArgumentParser
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

sys.dont_write_bytecode = True
from inputs import authenticate, check, FORMAL, HERE, INPUT


def recorded(name, folder, cmd):
    print("Running", " ".join(cmd[:2]), flush=True)
    run = subprocess.run(cmd, cwd=folder, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode:
        raise RuntimeError(run.stdout[-2000:])
    expected = (HERE / name).read_text()
    def normalize(t):
        if name == "supplement.log":
            t = re.sub(r"\.runs/check\.[a-zA-Z0-9]{8}", ".runs/check.XXXXXXXX", t)
        return t
    check(normalize(run.stdout) == normalize(expected), "Changed output for " + name)
    print(name, "matches (random run directory ignored).", flush=True)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("packages", type=Path, help="prebuilt Lean .lake/packages")
    args = p.parse_args()
    authenticate()
    parent = FORMAL / ".build"
    parent.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=parent) as temp:
        with ZipFile(INPUT / "ESM_1.zip") as z:
            for entry in z.namelist():
                check(entry.startswith("ESM_1/") and ".." not in Path(entry).parts, "Unsafe path")
            z.extractall(temp)
        root = Path(temp) / "ESM_1"
        subprocess.run(["sha256sum", "--quiet", "-c", "SHA256SUMS"], cwd=root, check=True)
        for filename in ["SwitchFlows.lean", "SwitchLower.lean", "SwitchUpper.lean",
                         "Switching.lean", "nanoda.json"]:
            check((root / "formal" / filename).read_bytes() == (FORMAL / filename).read_bytes(),
                  "Changed Online Resource 1 proof file " + filename)
        print("The four Lean sources and Nanoda configuration agree with the baseline.", flush=True)
        recorded("supplement.log", root, ["bash", "check.sh", "--full", "--match"])
        recorded("resource-build.log", root, ["sh", "formal/check.sh", str(args.packages.resolve())])
        recorded("resource-replay.log", root, ["bash", "formal/replay.sh"])
    print("Online Resource 1 passed independently of the MCSS19 proof.")


if __name__ == "__main__":
    main()
