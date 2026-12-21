#!/usr/bin/env python3
"""Bind the accepted ESM archive to the exact, kernel-checked input data.

The baseline generator is used purely for its deterministic Lean rendering
and integer arithmetic. It never supplies a candidate word or a cube here.
"""
from fractions import Fraction
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

if not __debug__:
    raise RuntimeError("Python assertions must be enabled")
sys.dont_write_bytecode = True
formal = Path(__file__).resolve().parents[2]
resource = formal.parent / "input-mcss-19p/ESM_1.zip"
sys.path.insert(0, str(formal / "audit"))
from generate import GATES, generate, generate_closing, generate_table, generate_tail

def dyadic(pair, bits):
    m, e = pair
    assert type(m) is int and type(e) is int and -bits <= e < 10000
    return m << (bits + e)

def exact(x):
    a, b = map(int, x.as_integer_ratio())
    m, r = divmod(a << 448, b)
    assert r == 0
    return m

def same(module, text):
    raw = text.encode()
    assert raw == (formal / f"{module}.lean").read_bytes(), module
    print(f"{module}.lean {sha256(raw).hexdigest()}", flush=True)

def check_prefix(n, mode, raw, cube):
    # Exactly the same reduction as replay in simulate_affine.py.
    # Only neighboring pure minus pieces are merged.
    net = []
    switches = -1
    last = None
    for a, b in raw:
        assert a >= 0 and b >= 0 and a + b > 0
        assert mode == "pc" or a*b == 0
        weight = Fraction(b, a+b)
        if last != weight:
            switches += 1
        last = weight
        if b == 0 and net and net[-1][1] == 0:
            net[-1] = (net[-1][0] + a, 0)
        else:
            net.append((a,b))
    assert sum(a+b for a,b in net) == sum(a+b for a,b in raw)
    assert switches == n and len(net) == n+1
    data = dict(N=n, end=(mode == "end"), negative=bool(cube), net=net)
    print(f"{mode} N={n}  raw={len(raw)}  reduced={len(net)}  changes={switches}", flush=True)
    same(f"Numeric{n}", generate(data))
    if cube:
        data.update(center=[dyadic(x, 1152) for x in cube["center"]],
                    radius=dyadic(cube["radius"], 1152),
                    inverse=[[dyadic(x, 1152) for x in row] for row in cube["inverse"]])
        same(f"NumericTail{n}", generate_tail(data))

def check(z, folder):
    root = "ESM_1/"
    read = lambda f: z.read(root + f)
    rows = read("verification/affine-samples.txt").decode().splitlines()
    same("NumericTable", generate_table(rows))
    same("NumericClosing", generate_closing(rows))
    # Load the revision's script by absolute path. The imported renderer
    # also has a baseline simulator in its namespace, which is never called.
    script = Path(folder) / "resource_affine.py"
    script.write_bytes(read("simulate_affine.py"))
    spec = spec_from_file_location("resource_affine", script)
    sim = module_from_spec(spec)
    spec.loader.exec_module(sim)
    sim.g.get_context().precision = 384
    sim.fl.ctx.prec = 768
    shown = [(cols[0], int(cols[1])) for line in rows
             if (cols := line.split()) and cols[0] in ("pc", "end")]
    assert len(shown) == len(set(shown)) == 12
    assert set(z.namelist()) >= {root + f"witnesses/{m}-{n}.json" for m,n in shown if n in GATES}
    done = set()
    for mode, j, refs in [("end", 3, ["0.02", "0.01", "0.005"]),
                          ("pc", 5, ["0.0001", "0.000001", "0.00000001"])]:
        for ref in refs:
            for factor in ["0.8", "1.25"]:
                word, _, _ = sim.search(j, sim.R(ref), sim.R(factor))
                raw = [(exact(a), exact(b)) for a,b in word]
                n = len(raw)-1-sum(b == d == 0 for (_,b),(_,d) in zip(raw,raw[1:]))
                assert (mode, n) in shown and n not in done
                done.add(n)
                assert (n in GATES) == (factor == "1.25")
                cube = None
                if n in GATES:
                    cube = json.loads(read(f"witnesses/{mode}-{n}.json"))
                    assert cube["format"] == "affine-return-v1"
                    assert cube["mode"] == mode and cube["budget_before_closing"] == n
                    decoded = [(dyadic(a,448), dyadic(b,448)) for a,b in cube["word"]]
                    assert raw == decoded
                    raw = decoded
                check_prefix(n, mode, raw, cube)
    assert len(done) == 12 and GATES.keys() <= done
    print("12 exact prefixes, 6 JSON words and cubes, and both tables agree with all 20 Lean files.")

if __name__ == "__main__":
    digest = sha256(resource.read_bytes()).hexdigest()
    assert digest == "82adc08aed96c762656e28a02a9e8aa7550ab01e6271e9fc89719cff1aa16ccc"
    print("Verified ESM_1.zip", digest)
    (formal / ".build").mkdir(exist_ok=True)
    with ZipFile(resource) as z, TemporaryDirectory(dir=formal / ".build") as folder:
        check(z, folder)
