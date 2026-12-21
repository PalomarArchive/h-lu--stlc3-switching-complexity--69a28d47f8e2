#!/usr/bin/env python3
"""Independent checks on the meaning and rounding of the two signed columns.

Only the rational arithmetic after a prefix is exact here. In particular the
quadratic prefix and z are *outputs of a floating-point experiment*. They
do not certify any real trajectory. The affine Lean inputs are checked by
samples.py separately.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import CodeType
from zipfile import ZipFile

if not __debug__:
    raise RuntimeError("Python assertions must be enabled")
sys.dont_write_bytecode = True
formal = Path(__file__).resolve().parents[2]
resource = formal.parent / "input-mcss-19p/ESM_1.zip"
# All four C_*^(j-1) are rational, as is gamma*(j-1) = 7-j.
constants = {
    ("aff", 3): F(105815808, 3079914925),
    ("aff", 5): F(1170450000, 295795029397),
    ("quad", 3): F(9216,175)**2 * 35,
    ("quad", 5): F(20,49)**4 * 7**2,
}
plans = {
    ("aff", 3): ["0.02", "0.01", "0.005"],
    ("aff", 5): ["0.0001", "0.000001", "0.00000001"],
    ("quad", 3): ["0.2", "0.1", "0.05"],
    ("quad", 5): ["0.001", "0.00001", "0.0000001", "0.00000001"],
}
half = F(1,2000000)

def rational(x):
    return F(*map(int,x.as_integer_ratio()))

def load(z, folder, which):
    name = "simulate_affine" if which == "aff" else "simulate"
    path = Path(folder) / (name + ".py")
    body = z.read("ESM_1/" + name + ".py")
    assert body.count(b"e0=R('0.0005')") == 1
    assert b"optimal_ref=1-b**(1-j)" in body
    path.write_bytes(body)
    spec = spec_from_file_location(name,path)
    sim = module_from_spec(spec)
    spec.loader.exec_module(sim)
    sim.g.get_context().precision = 384 if which == "aff" else 320
    if which == "aff":
        sim.fl.ctx.prec = 768
    return sim

def quad(sim, j, ref, factor, cells):
    # Observe the executed script without rewriting it. Record all actual
    # durations, the amplitudes and the pre-closing value of z.
    code = sim.experiment.__code__
    move, = [c for c in code.co_consts if isinstance(c,CodeType) and c.co_name == "move"]
    raw = []
    last = {}
    def observe(frame, event, arg):
        if event == "return":
            if frame.f_code is move:
                raw.append((frame.f_locals["p"], frame.f_locals["t"]))
            elif frame.f_code is code:
                last["z"] = frame.f_locals["z"]
    old = sys.getprofile()
    sys.setprofile(observe)
    try:
        n,t,b,d,opt,err = sim.experiment(j,sim.R(ref),sim.R(factor))
    finally:
        sys.setprofile(old)
    assert all(tau > 0 and 0 <= p <= 1 for p,tau in raw)
    assert j != 3 or all(p in (0,1) for p,_ in raw)
    assert n == sum(p != q for (p,_),(q,_) in zip(raw,raw[1:]))
    total = sum(rational(tau) for _,tau in raw)
    assert abs(total-rational(t)) < total*F(1,2**290)
    depth = -rational(last["z"]) / (F(7,9*2**29)*total**9)
    assert abs(depth-F(cells[5])) < half
    assert [f"{float(t):.4g}", f"{float(b):.6f}", f"{float(d):.6f}",
            f"{float(opt):.6f}", f"{float(err):.2e}"] == cells[3:]
    assert F(cells[1]) == F(ref)
    return n,total

def affine(sim, j, ref, factor):
    raw,_,_ = sim.search(j,sim.R(ref),sim.R(factor))
    pairs = [(rational(a),rational(b)) for a,b in raw]
    assert all(a>=0 and b>=0 and a+b>0 for a,b in pairs)
    assert j != 3 or all(a*b==0 for a,b in pairs)
    weights = [b/(a+b) for a,b in pairs]
    n = sum(p != q for p,q in zip(weights,weights[1:]))
    return n,sum(a+b for a,b in pairs)

def check(z, folder, which):
    sim = load(z,folder,which)
    file = "affine-samples.txt" if which == "aff" else "simulation.txt"
    lines = z.read("ESM_1/verification/" + file).decode().splitlines()
    rows = [line.split() for line in lines if line.startswith(("end ","pc "))]
    count = Counter()
    for j in [3,5]:
        for ref in plans[which,j]:
            for factor in ["0.8","1.25"]:
                cells = rows.pop(0)
                assert cells[0] == ("end" if j==3 else "pc")
                if which == "aff":
                    n,total = affine(sim,j,ref,factor)
                else:
                    n,total = quad(sim,j,ref,factor,cells)
                    cells.pop(1)
                assert int(cells[1]) == n
                assert f"{float(total):.4g}" == cells[2]
                power = n**(j-1)*total**(7-j)/constants[which,j]
                signed = 1-1/power
                b,depth,opt = map(F,cells[3:6])
                assert 0 < b-half and (b-half)**(j-1) < power < (b+half)**(j-1)
                assert abs(signed-opt) < half
                assert (power>1) == (factor=="1.25") == (depth>0) == (opt>0)
                assert depth != opt and signed != 0 and depth != 0
                count["above" if power>1 else "below"] += 1
                print(which,cells[0],f"N={n}",f"b={cells[3]}",f"depth={cells[4]}",
                      f"optimal_ref={cells[5]}",f"delta={float(depth-opt):+.6f}",flush=True)
    assert not rows
    assert count["above"] == count["below"] == (6 if which=="aff" else 7)

if __name__ == "__main__":
    digest = sha256(resource.read_bytes()).hexdigest()
    assert digest == "82adc08aed96c762656e28a02a9e8aa7550ab01e6271e9fc89719cff1aa16ccc"
    print("Verified ESM_1.zip",digest)
    print("Before closing. Fixed smoothing 1/2000. Delta uses printed values.")
    (formal / ".build").mkdir(exist_ok=True)
    with ZipFile(resource) as z, TemporaryDirectory(dir=formal / ".build") as folder:
        for which in ["aff","quad"]:
            check(z,folder,which)
    print("12 affine and 14 quadratic prefixes. All b and signed optimal_ref columns agree.")
    print("The 14 quadratic depths are numerical. No limit is inferred from finite samples.")

