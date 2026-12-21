#!/usr/bin/env python3
"""Run all five Python checks in the frozen supplement and compare stdout exactly."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    sys.exit("The supplement requires Python assertions.")

formal = Path(__file__).resolve().parents[1]
repo = formal.parent
build = formal / ".build"
build.mkdir(exist_ok=True)
checks = (
    ("verify.py", "exact.txt"),
    ("verify_affine.py", "affine.txt"),
    ("verify_family.py", "family.txt"),
    ("simulate.py", "simulation.txt"),
    ("simulate_affine.py", "affine-samples.txt"),
)
out = Path(tempfile.mkdtemp(dir=build, prefix="supplement."))
print("Results directory", out.name, flush=True)
for script, report in checks:
    args = [sys.executable, "-B", "-u", str(repo / script)]
    if script.startswith("simulate"):
        args.append("--full")
    dest = out / report
    with dest.open("wb") as stream:
        subprocess.run(args, cwd=out, stdout=stream, check=True)
    actual = dest.read_bytes()
    if actual != (repo / "verification" / report).read_bytes():
        sys.exit(f"Different output from {script}, inspect {out.name}/{report}")
    print(sha256(actual).hexdigest(), report, sep="  ", flush=True)
print(f"All {len(checks)} supplementary reports agree byte for byte.")
