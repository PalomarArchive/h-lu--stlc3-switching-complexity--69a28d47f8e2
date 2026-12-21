#!/usr/bin/env python3
"""Regenerate all polynomial witnesses away from the source files."""
import hashlib
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import sympy

formal = Path(__file__).resolve().parents[1]
build = formal / ".build"
build.mkdir(exist_ok=True)
generators = ["generate_affine.py", "generate_matrix.py", "generate_chart.py"]
expected = {"TwoGraph", "MatrixB", "MatrixC", "MatrixLevel"}
expected.update("Matrix" + kind + component for kind in ("Terms", "Grade") for component in "XYZJK")

print("SymPy", sympy.__version__, flush=True)
with tempfile.TemporaryDirectory(dir=build) as temp:
    work = Path(temp)
    for script in generators:
        shutil.copyfile(formal / script, work / script)
    for script in ["generate_affine.py", "generate_chart.py"]:
        subprocess.run([sys.executable, "-B", script], cwd=work, check=True)
    generated = {p.stem for p in work.glob("*.lean")}
    if generated != expected:
        sys.exit(f"Unexpected output file set: {generated ^ expected}")
    for name in sorted(expected):
        source = formal / (name + ".lean")
        data = (work / source.name).read_bytes()
        if data != source.read_bytes():
            sys.exit(f"Generated output differs from {source.name}")
        print(hashlib.sha256(data).hexdigest(), source.name, sep="  ")
print(f"All {len(expected)} generated Lean files agree byte for byte.")
