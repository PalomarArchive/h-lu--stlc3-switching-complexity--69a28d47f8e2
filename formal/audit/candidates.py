#!/usr/bin/env python3
"""Recover the untrusted dyadic words, centres and inverse matrices."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))
import simulate_affine as sim
from flint import arb

P = 1152
S = 1 << P
Q = 448
F = 1 << Q


def exact_duration(a):
    n, d = map(int, a.as_integer_ratio())
    assert (n * F) % d == 0 and n >= 0
    return n * F // d


def exact_arb(x):
    m, e = map(int, x.man_exp())
    assert e + P >= 0
    return m << (e + P)


def tail(state):
    a = (-state[3, 0] * 20 / 3).root(5).mid()
    center = [a, 2*a, a]
    for _ in range(15):
        value, jac = sim.endpoint(state, center)
        step = jac.inv() * value
        center = [(center[i]-step[i, 0]).mid() for i in range(3)]
        if max(float(abs(step[i, 0])) for i in range(3)) < float(a**7):
            break
    inverse = sim.endpoint(state, center)[1].inv()
    return {
        "center": list(map(exact_arb, center)),
        "radius": exact_arb((a**6).mid()),
        "inverse": [[exact_arb(inverse[i, k].mid()) for k in range(3)]
                    for i in range(3)],
    }


def obtain(j, ref, high):
    f = sim.R("1.25" if high else "0.8")
    raw, _, _ = sim.search(j, sim.R(ref), f)
    v, t, N = sim.replay(raw, j)
    net = []
    for a, b in raw:
        a, b = exact_duration(a), exact_duration(b)
        if not b and net and not net[-1][1]:
            net[-1] = (a + net[-1][0], 0)
        else:
            net.append((a, b))
    assert len(net) == N+1
    assert arb(sum(a+b for a, b in net))/arb(F) == t
    assert all(88*(a+b) <= F for a, b in net)
    assert (v[3, 0] < 0 if high else v[3, 0] > 0)
    result = {"end": j == 3, "negative": high, "N": N, "net": net}
    if high:
        sim.certify(v, t)
        result.update(tail(v))
    print(j, ref, N, round(float(t), 13), float(-v[3,0]/t**9), flush=True)
    return result


def candidates():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    sim.g.get_context().precision = 384
    sim.fl.ctx.prec = 768
    for j, refs in [(5, ["0.0001", "0.000001", "0.00000001"]),
                    (3, ["0.02", "0.01", "0.005"])]:
        for ref in refs:
            for high in (True, False):
                yield obtain(j, ref, high)
