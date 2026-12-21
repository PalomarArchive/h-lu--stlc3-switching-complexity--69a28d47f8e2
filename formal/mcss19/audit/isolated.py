#!/usr/bin/env python3
"""Run replay.sh from a fresh directory with only the eight replay files.
The workspace and external package search paths never enter LEAN_PATH.
"""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FILES = ("replay.sh", "nanoda.json", "audit/replay.sha256", "audit/kernel.sh",
         "audit/all.ndjson.zst", "audit/declarations.tsv", "audit/export.sha256",
         "../audit/coverage.py")


def main():
    env = os.environ.copy()
    for var in ["LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH", "LAKE_HOME"]:
        env.pop(var, None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    parent = ROOT.parent / ".build"
    parent.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=parent) as tmp:
        work = Path(tmp) / "formal" / "mcss19"
        for name in FILES:
            dest = work / name
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT / name, dest)
        entries = [p for p in Path(tmp).rglob("*") if p.is_file()]
        if len(entries) != len(FILES) or any(p.is_symlink() or
                p.suffix in {".lean", ".olean", ".ilean"} for p in entries):
            raise RuntimeError("Unexpected replay input")
        print(f"Staged {len(entries)} files. No Lean sources, .olean files or Mathlib checkout.",
              flush=True)
        subprocess.run(["sha256sum", "replay.sh", "audit/replay.sha256"], cwd=work, check=True)
        subprocess.run(["bash", "replay.sh"], env=env, cwd=work, check=True)
        log, = (work.parent / ".build").glob("mcss-replay.*/nanoda.log")
        print(hashlib.sha256(log.read_bytes()).hexdigest(), " nanoda.log")
    print("Isolated eight-file replay passed.")


if __name__ == "__main__":
    main()
